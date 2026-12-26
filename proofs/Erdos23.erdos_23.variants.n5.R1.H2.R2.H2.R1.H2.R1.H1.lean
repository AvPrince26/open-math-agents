import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H2_R1

-- Credit: @AvPrince26

open Finset

namespace Eight

/- The conclusion follows from the cut bound for all saturated
   triangle-free graphs with 97 to 99 edges and maximum degree eight.
   We may change the independent set at the start and transfer the
   resulting cut back to the given set at the end.

   Choose an eight-vertex neighborhood of maximum total degree.
   The vertices besides the center and this neighborhood give sixteen
   rows. The support of a row is its subset of the eight neighbors.
   A bad cut bound would limit the sum of positive gains available
   from moving rows. Use these limits in two ways.

   * Group the rows by degree and support size. Count incidences and
     remove rows of large gain, allowing their neighbors to lose two
     units of gain on removal. This gives a short list of histograms.
   * For subsets of one, two or three columns, the rows meeting a
     majority (with a distinguished column breaking ties) share a
     point pairwise, so no two are adjacent. Add the corresponding
     cut inequalities with integer multipliers. Bound each pair of
     rows from below by minimizing over intersection and adjacency.
     Some certificates also count pairs inside each column.

   The final table supplies multipliers for each remaining histogram.
   Its coverage and every strict inequality are checked by the kernel. -/

open SimpleGraph

-- Adapted from the sibling reduction by the same author.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/375009
lemma sum_flip (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (X Y : Finset (Fin 25)) :
    (∑ x ∈ X, (G.neighborFinset x ∩ Y).card) = ∑ y ∈ Y, (G.neighborFinset y ∩ X).card := by
  simp_rw [inter_comm (G.neighborFinset _), ← filter_mem_eq_inter, card_filter,
    mem_neighborFinset]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun a _ => by simp [adj_comm]

lemma weighted_flip (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (X Y : Finset (Fin 25)) (f : Fin 25 → ℕ) :
    (∑ x ∈ X, ∑ y ∈ G.neighborFinset x ∩ Y, f y) =
      ∑ y ∈ Y, (G.neighborFinset y ∩ X).card * f y := by
  simp_rw [inter_comm (G.neighborFinset _), ← filter_mem_eq_inter, sum_filter,
    card_filter, mem_neighborFinset, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp [adj_comm, ite_mul]

lemma independent_neighbors (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (tf : G.CliqueFree 3) (v) : ∀ x ∈ G.neighborFinset v, ∀ y ∈ G.neighborFinset v, ¬ G.Adj x y := by
  intro x hx y hy xy
  rw [mem_neighborFinset] at hx hy
  exact tf {v,x,y} (is3Clique_triple_iff.mpr ⟨hx,hy,xy⟩)

lemma all_outside (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (B : Finset (Fin 25)) (bi : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) (x) (hx : x ∈ B) :
    G.neighborFinset x ⊆ Bᶜ := by
  intro y hy
  rw [mem_neighborFinset] at hy
  exact mem_compl.mpr fun h => bi x hx y h hy

lemma transfer_cut (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (A S : Finset (Fin 25)) (ind : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (good : G.edgeFinset.card ≤ 25 + ∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) :
    ∃ T : Finset (Fin 25), Disjoint A T ∧ 2 * T.card ≤ 25 - A.card ∧
      G.edgeFinset.card + 2 * (∑ x ∈ T, (G.neighborFinset x ∩ A).card) +
        (∑ x ∈ T, (G.neighborFinset x ∩ T).card) ≤
      25 + (∑ x ∈ A, G.degree x) + (∑ x ∈ T, G.degree x) +
        (∑ a ∈ A, (2 * (G.neighborFinset a ∩ T).card - G.degree a)) := by
  obtain ⟨P, small, win⟩ : ∃ P : Finset (Fin 25), 2 * (P \ A).card ≤ 25 - A.card ∧
      G.edgeFinset.card ≤ 25 + ∑ x ∈ P, (G.neighborFinset x ∩ Pᶜ).card := by
    by_cases h : 2 * (S \ A).card ≤ 25 - A.card
    · exact ⟨S, h, good⟩
    refine ⟨Sᶜ, ?_, ?_⟩
    · have h₁ : Aᶜ ∩ S = S \ A := by ext x; simp [and_comm]
      have h₂ : Aᶜ \ S = Sᶜ \ A := by ext x; simp [and_comm]
      have hs := card_sdiff_add_card_inter Aᶜ S
      rw [h₁, h₂, Finset.card_compl, Fintype.card_fin] at hs
      omega
    · rw [compl_compl, sum_flip G Sᶜ S]
      exact good
  let T := P \ A
  have dis : Disjoint A T := disjoint_left.mpr fun _ h hT => (mem_sdiff.mp hT).2 h
  refine ⟨T, dis, small, ?_⟩
  apply (OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H2_R1.cut_score G A T dis).mp
  have parts (U V : Finset (Fin 25)) (f : Fin 25 → ℕ) :
      (∑ x ∈ U \ V, f x) + (∑ x ∈ U ∩ V, f x) = ∑ x ∈ U, f x := by
    rw [← sum_union (disjoint_sdiff_inter U V), sdiff_union_inter]
  have outside : (∑ x ∈ T, (G.neighborFinset x ∩ Pᶜ).card) =
      (∑ x ∈ T, (G.neighborFinset x \ (A ∪ T)).card) +
      (∑ a ∈ A \ P, (G.neighborFinset a ∩ T).card) := by
    rw [← sum_flip G T (A \ P), ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    have h₁ : (G.neighborFinset x ∩ Pᶜ) \ A = G.neighborFinset x \ (A ∪ T) := by
      ext y
      simp only [T, mem_sdiff, mem_inter, mem_compl, mem_union]
      tauto
    have h₂ : (G.neighborFinset x ∩ Pᶜ) ∩ A = G.neighborFinset x ∩ (A \ P) := by
      ext y
      simp only [mem_sdiff, mem_inter, mem_compl]
      tauto
    rw [← h₁, ← h₂, card_sdiff_add_card_inter]
  let loss := fun a => min (G.neighborFinset a ∩ T).card (G.neighborFinset a \ T).card
  have left : (∑ a ∈ A \ P, (G.neighborFinset a ∩ T).card) +
      (∑ a ∈ A \ P, loss a) ≤ ∑ a ∈ A \ P, G.degree a := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun a _ => ?_
    have h := card_sdiff_add_card_inter (G.neighborFinset a) T
    rw [card_neighborFinset_eq_degree] at h
    dsimp [loss]
    omega
  have right : (∑ a ∈ A ∩ P, (G.neighborFinset a ∩ Pᶜ).card) +
      (∑ a ∈ A ∩ P, loss a) ≤ ∑ a ∈ A ∩ P, G.degree a := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun a ha => ?_
    have eq : G.neighborFinset a ∩ Pᶜ = G.neighborFinset a \ T := by
      ext y
      by_cases hy : y ∈ G.neighborFinset a
      · have hn := fun hA : y ∈ A => ind a (mem_inter.mp ha).1 y hA (by simpa only [mem_neighborFinset] using hy)
        simp only [T, mem_inter, mem_compl, mem_sdiff]
        tauto
      · simp only [mem_inter, mem_sdiff]
        tauto
    rw [eq]
    have h := card_sdiff_add_card_inter (G.neighborFinset a) T
    rw [card_neighborFinset_eq_degree] at h
    dsimp [loss]
    omega
  rw [← parts P A (fun x => (G.neighborFinset x ∩ Pᶜ).card), inter_comm P A, outside] at win
  change G.edgeFinset.card + (∑ a ∈ A, loss a) ≤
    25 + (∑ a ∈ A, G.degree a) + (∑ x ∈ T, (G.neighborFinset x \ (A ∪ T)).card)
  rw [← parts A P loss, ← parts A P (fun x => G.degree x)]
  omega

lemma choose_center (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (lo : 97 ≤ G.edgeFinset.card) (hi : G.edgeFinset.card ≤ 99)
    (deg : ∀ x, G.degree x ≤ 8) :
    ∃ v, G.degree v = 8 ∧
      (∑ a ∈ G.neighborFinset v, (8 - G.degree a)) + G.edgeFinset.card ≤ 99 ∧
      (∀ x, G.degree x = 8 →
        (∑ a ∈ G.neighborFinset v, (8 - G.degree a)) ≤
          ∑ a ∈ G.neighborFinset x, (8 - G.degree a)) ∧
      ((∑ a ∈ G.neighborFinset v, (8 - G.degree a)) = 2 →
        (∃ x, G.degree x ≤ 6) → ∃ a ∈ G.neighborFinset v, G.degree a ≤ 6) := by
  let δ (x : Fin 25) := 8 - G.degree x
  let b (x : Fin 25) := ∑ a ∈ G.neighborFinset x, δ a
  let fee (k : ℕ) (x : Fin 25) := if G.degree x = 8 then 0 else k
  have total : (∑ x, δ x) + 2 * G.edgeFinset.card = 200 := by
    have h : (∑ x, (δ x + G.degree x)) = ∑ _x : Fin 25, 8 :=
      sum_congr rfl fun x _ => Nat.sub_add_cancel (deg x)
    rw [sum_add_distrib, sum_degrees_eq_twice_card_edges, sum_const,
      card_univ, Fintype.card_fin, smul_eq_mul] at h
    exact h
  have mass : (∑ x, δ x) ≤ 6 := by omega
  have balance (k : ℕ) : (∑ x, (b x + fee k x)) =
      ∑ x, (G.degree x * δ x + fee k x) := by
    have h : (∑ x, b x) = ∑ x, G.degree x * δ x := by
      simpa only [inter_univ, card_neighborFinset_eq_degree] using weighted_flip G univ univ δ
    rw [sum_add_distrib, sum_add_distrib, h]
  have price (k : ℕ) (x : Fin 25) : G.degree x * δ x + fee k x ≤ (7 + k) * δ x := by
    by_cases hx : G.degree x = 8
    · simp [fee, δ, hx]
    have hd := deg x
    have h₁ : G.degree x ≤ 7 := by omega
    have h₂ : 1 ≤ δ x := by dsimp [δ]; omega
    rw [add_mul]
    refine Nat.add_le_add (Nat.mul_le_mul_right _ h₁) ?_
    simpa only [fee, if_neg hx, Nat.mul_one] using Nat.mul_le_mul_left k h₂
  obtain ⟨v, _, least⟩ := exists_min_image univ (fun x => b x + fee 3 x) univ_nonempty
  have avg : (∑ _x : Fin 25, (b v + fee 3 v)) ≤ ∑ x, 10 * δ x := by
    calc
      _ ≤ ∑ x, (b x + fee 3 x) := sum_le_sum least
      _ = ∑ x, (G.degree x * δ x + fee 3 x) := balance 3
      _ ≤ _ := sum_le_sum fun x _ => price 3 x
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum] at avg
  have cap : b v + fee 3 v + G.edgeFinset.card ≤ 99 := by omega
  have dv : G.degree v = 8 := by
    by_contra hv
    have h : fee 3 v = 3 := if_neg hv
    omega
  have limit : b v + G.edgeFinset.card ≤ 99 := by omega
  have best (x : Fin 25) (hx : G.degree x = 8) : b v ≤ b x := by
    simpa only [fee, if_pos dv, if_pos hx, Nat.add_zero] using least x (mem_univ x)
  by_cases special : b v = 2 ∧ ∃ x, G.degree x ≤ 6
  · obtain ⟨two, z, dz⟩ := special
    have high : 2 ≤ δ z := by dsimp [δ]; omega
    have low (x : Fin 25) (_ : x ∈ (univ : Finset (Fin 25))) : 2 ≤ b x + fee 2 x := by
      by_cases hx : G.degree x = 8
      · have := best x hx
        omega
      have h : fee 2 x = 2 := if_neg hx
      omega
    have improve (x : Fin 25) :
        G.degree x * δ x + fee 2 x + (if x = z then 4 else 0) ≤ 9 * δ x := by
      by_cases hx : x = z
      · subst x
        have hp := Nat.mul_le_mul_right (δ z) dz
        have hf : fee 2 z = 2 := if_neg (by omega)
        rw [if_pos rfl, hf]
        omega
      rw [if_neg hx, Nat.add_zero]
      exact price 2 x
    have upper : (∑ x, (b x + fee 2 x)) + 4 ≤ 9 * ∑ x, δ x := by
      have bonus : (∑ x : Fin 25, if x = z then 4 else 0) = 4 := by simp
      rw [balance 2, ← bonus, ← sum_add_distrib, mul_sum]
      exact sum_le_sum fun x _ => improve x
    have tight : (∑ _x : Fin 25, 2) = ∑ x, (b x + fee 2 x) := by
      refine le_antisymm (sum_le_sum low) ?_
      rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      omega
    have pos : 0 < (G.neighborFinset z).card := by
      have hz : δ z ≤ 6 :=
        (single_le_sum (f := δ) (fun _ _ => Nat.zero_le _) (mem_univ z)).trans mass
      rw [card_neighborFinset_eq_degree]
      dsimp [δ] at hz
      omega
    obtain ⟨u, hu⟩ := card_pos.mp pos
    have huz : z ∈ G.neighborFinset u := by
      rw [mem_neighborFinset] at hu ⊢
      exact hu.symm
    have lower : δ z ≤ b u := single_le_sum (f := δ) (fun _ _ => Nat.zero_le _) huz
    have exactu : 2 = b u + fee 2 u := (sum_eq_sum_iff_of_le low).mp tight u (mem_univ u)
    have du : G.degree u = 8 := by
      by_contra hn
      have hf : fee 2 u = 2 := if_neg hn
      omega
    have tie : b u = b v := by omega
    refine ⟨u, du, ?_, ?_, fun _ _ => ⟨z, huz, dz⟩⟩
    · exact (congrArg (fun n => n + G.edgeFinset.card) tie).le.trans limit
    · exact fun x hx => tie.le.trans (best x hx)
  · exact ⟨v, dv, limit, best, fun h h' => (special ⟨h, h'⟩).elim⟩

/- Fix an independent side A. Removing U and adjoining T leaves an
   exact accounting of gains, including both ends of internal edges. -/
lemma move_bound (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (A : Finset (Fin 25)) (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (bad : ∀ S : Finset (Fin 25),
      (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ G.edgeFinset.card)
    (U T : Finset (Fin 25)) (ua : U ⊆ A) (at' : Disjoint A T) :
    (∑ x ∈ A, G.degree x) + 26 +
      (∑ x ∈ T, (G.degree x + 2 * (G.neighborFinset x ∩ U).card)) ≤
    G.edgeFinset.card + (∑ a ∈ U, G.degree a) +
      (∑ x ∈ T, (2 * (G.neighborFinset x ∩ A).card +
        (G.neighborFinset x ∩ T).card)) := by
  let B := A \ U
  have bu : Disjoint B U := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 h'
  have bt : Disjoint B T := at'.mono_left sdiff_subset
  have ba : B ⊆ A := sdiff_subset
  have h := bad (B ∪ T)
  rw [sum_union bt] at h
  have old : (∑ x ∈ B, (G.neighborFinset x ∩ (B ∪ T)ᶜ).card) +
      (∑ x ∈ T, (G.neighborFinset x ∩ B).card) = ∑ x ∈ B, G.degree x := by
    rw [sum_flip G T B, ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    have eq : G.neighborFinset x ∩ (B ∪ T)ᶜ = G.neighborFinset x \ T := by
      ext y
      have n : y ∈ G.neighborFinset x → y ∉ B := fun hy hB =>
        ai x (ba hx) y (ba hB) (by simpa only [mem_neighborFinset] using hy)
      simp only [mem_inter, mem_compl, mem_union, mem_sdiff]
      tauto
    rw [eq, card_sdiff_add_card_inter, card_neighborFinset_eq_degree]
  have split : (∑ x ∈ T, (G.neighborFinset x ∩ B).card) +
      (∑ x ∈ T, (G.neighborFinset x ∩ U).card) =
      ∑ x ∈ T, (G.neighborFinset x ∩ A).card := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← card_union_of_disjoint
      (show Disjoint (G.neighborFinset x ∩ B) (G.neighborFinset x ∩ U) from
        bu.mono inter_subset_right inter_subset_right),
      ← inter_union_distrib_left, show B ∪ U = A from sdiff_union_of_subset ua]
  have new : (∑ x ∈ T, (G.neighborFinset x ∩ (B ∪ T)ᶜ).card) +
      ((∑ x ∈ T, (G.neighborFinset x ∩ B).card) +
       (∑ x ∈ T, (G.neighborFinset x ∩ T).card)) = ∑ x ∈ T, G.degree x := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    have eq : G.neighborFinset x ∩ (B ∪ T)ᶜ = G.neighborFinset x \ (B ∪ T) := by
      ext; simp
    rw [← card_union_of_disjoint (bt.mono inter_subset_right inter_subset_right),
      ← inter_union_distrib_left, eq, card_sdiff_add_card_inter, card_neighborFinset_eq_degree]
  have weight : (∑ x ∈ B, G.degree x) + (∑ x ∈ U, G.degree x) =
      ∑ x ∈ A, G.degree x := by
    rw [← sum_union bu,
      show B ∪ U = A from sdiff_union_of_subset ua]
  simp only [sum_add_distrib, ← mul_sum]
  omega

/- Outside the center v and the eight points A of its neighborhood
   there are sixteen rows C. S x is a subset of A, D x a subset of C.
   The degree function d is shared by the points and the rows. -/
abbrev Points := Finset (Fin 25)
def minor (d s : ℕ) := d - 2*s
def star (d s : ℕ) := d + 2 - 2*s

structure Frame where
  A : Points
  C : Points
  S : Fin 25 → Points
  D : Fin 25 → Points
  d : Fin 25 → ℕ
  m : ℕ
  B : ℕ
  na : A.card = 8
  nc : C.card = 16
  lo : 97 ≤ m
  hi : m + B ≤ 99
  limit : ∀ x, d x ≤ 8
  defA : (∑ a ∈ A, (8 - d a)) = B
  defC : (∑ x ∈ C, (8 - d x)) + B + 2*m = 200
  rows : ∀ x ∈ C, S x ⊆ A ∧ D x ⊆ C ∧
    (S x).card + (D x).card = d x ∧ 1 ≤ (S x).card ∧
    ((D x).card = 0 → (S x).card = 8)
  cols : ∀ a ∈ A, (C.filter fun x => a ∈ S x).card + 1 = d a ∧
    (d a = 8 → B ≤ ∑ x ∈ C.filter (fun y => a ∈ S y), (8 - d x))
  ties : B = 2 → (∃ x ∈ C, d x ≤ 6) → ∃ a ∈ A, d a ≤ 6
  edge : ∀ x ∈ C, ∀ y ∈ D x, x ∈ D y ∧
    Disjoint (S x) (S y) ∧ Disjoint (D x) (D y)
  budget : ∀ U T : Points, U ⊆ A → T ⊆ C →
    (∑ x ∈ T, (d x + 2 * (S x ∩ U).card)) ≤
      m - 90 + B + (∑ a ∈ U, d a) +
        (∑ x ∈ T, (2 * (S x).card + (D x ∩ T).card))

abbrev Frame.g (b : Frame) := b.m - 90 + b.B
abbrev Frame.s (b : Frame) (x : Fin 25) := (b.S x).card
abbrev Frame.col (b : Frame) (a : Fin 25) := b.C.filter (fun x => a ∈ b.S x)
abbrev Frame.p (b : Frame) (x : Fin 25) := minor (b.d x) (b.s x)
abbrev Frame.f (b : Frame) (x : Fin 25) := star (b.d x) (b.s x)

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

lemma take_bound (b : Frame) (U T : Points) (ua : U ⊆ b.A) (tc : T ⊆ b.C) :
    (∑ x ∈ T, (b.d x + 2 * (b.S x ∩ U).card - 2 * b.s x)) ≤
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
  change (∑ x ∈ V, f x) ≤ b.g + (∑ a ∈ U, b.d a) +
    ((∑ x ∈ V, 2 * b.s x) + ∑ x ∈ V, (b.D x ∩ V).card) at ok
  change (∑ x ∈ T, (f x - 2 * b.s x)) ≤ _
  omega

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

lemma all_cols (b : Frame) (f : Fin 25 → ℕ) :
    (∑ a ∈ b.A, ∑ x ∈ b.col a, f x) = ∑ x ∈ b.C, b.s x * f x := by
  rw [mix_cols]
  refine sum_congr rfl fun x hx => ?_
  rw [inter_eq_left.mpr (b.rows x hx).1]

lemma col_counts (b : Frame) :
    (∑ x ∈ b.C, b.s x) + b.B = 56 ∧
    (∑ x ∈ b.C, b.s x * b.f x) + b.B ≤ 8*b.g + 64 ∧
    (∑ x ∈ b.C, b.s x * (b.f x / 2)) ≤ ∑ a ∈ b.A, (b.g + b.d a) / 2 ∧
    (b.A.filter fun a => b.d a = 8).card * b.B ≤
      ∑ x ∈ b.C, b.s x * (8 - b.d x) := by
  have sumd : (∑ a ∈ b.A, b.d a) + b.B = 64 := by
    rw [← b.defA, ← sum_add_distrib]
    refine Eq.trans (b := ∑ _a ∈ b.A, 8) ?_ ?_
    · exact sum_congr rfl fun a _ => by have := b.limit a; omega
    · rw [sum_const, b.na, smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have eq : (∑ a ∈ b.A, (∑ _x ∈ b.col a, 1)) + (∑ _a ∈ b.A, 1) =
        ∑ a ∈ b.A, b.d a := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun a ha => ?_
      rw [sum_const, smul_eq_mul, mul_one]
      exact (b.cols a ha).1
    rw [all_cols] at eq
    simp only [sum_const, smul_eq_mul, mul_one, b.na] at eq
    omega
  · have h := sum_le_sum (s := b.A) (fun a ha => star_bound b a ha)
    rw [all_cols, sum_add_distrib, sum_const, b.na, smul_eq_mul] at h
    omega
  · rw [← all_cols]
    refine sum_le_sum fun a ha => ?_
    have h : (∑ x ∈ b.col a, 2 * (b.f x / 2)) ≤ ∑ x ∈ b.col a, b.f x :=
      sum_le_sum fun x _ => by omega
    rw [← mul_sum] at h
    have := star_bound b a ha
    omega
  · rw [← all_cols, ← smul_eq_mul, ← sum_const]
    calc
      _ ≤ ∑ a ∈ b.A.filter (fun a => b.d a = 8), ∑ x ∈ b.col a, (8 - b.d x) :=
        sum_le_sum fun a ha => (b.cols a (mem_filter.mp ha).1).2 (mem_filter.mp ha).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _

lemma make_frame (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (tf : G.CliqueFree 3)
    (sat : ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (lo : 97 ≤ G.edgeFinset.card) (hi : G.edgeFinset.card ≤ 99)
    (deg : ∀ x, G.degree x ≤ 8)
    (bad : ∀ S : Finset (Fin 25),
      (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ G.edgeFinset.card) :
    Nonempty Frame := by
  obtain ⟨v, dv, cap, best, tie⟩ := choose_center G lo hi deg
  let A := G.neighborFinset v
  let C := (Aᶜ).erase v
  let S (x : Fin 25) := G.neighborFinset x ∩ A
  let D (x : Fin 25) := G.neighborFinset x ∩ C
  let B := ∑ a ∈ A, (8 - G.degree a)
  have ai : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := independent_neighbors G tf v
  have vc : v ∈ Aᶜ := mem_compl.mpr (G.notMem_neighborFinset_self v)
  have na : A.card = 8 := (G.card_neighborFinset_eq_degree v).trans dv
  have nc : C.card = 16 := by
    dsimp only [C]
    rw [card_erase_of_mem vc, Finset.card_compl, Fintype.card_fin, na]
  have out (x) (hx : x ∈ C) : x ∉ A := mem_compl.mp (mem_erase.mp hx).2
  have miss (x) (hx : x ∈ C) : ¬ G.Adj x v :=
    fun e => out x hx ((G.mem_neighborFinset v x).mpr e.symm)
  have rest (x) (hx : x ∈ C) : G.neighborFinset x \ A = D x := by
    ext y
    simp only [D, C, mem_sdiff, mem_inter, mem_erase, mem_compl, mem_neighborFinset]
    exact ⟨fun h => ⟨h.1, fun e => miss x hx (e ▸ h.1), h.2⟩,
      fun h => ⟨h.1, h.2.2⟩⟩
  have weight : (∑ a ∈ A, G.degree a) + B = 64 := by
    have h : (∑ a ∈ A, (G.degree a + (8 - G.degree a))) = ∑ _a ∈ A, 8 :=
      sum_congr rfl fun a _ => Nat.add_sub_of_le (deg a)
    rw [sum_add_distrib, sum_const, smul_eq_mul, na] at h
    exact h
  have upper : G.edgeFinset.card + B ≤ 99 := by
    rw [Nat.add_comm]
    exact cap
  refine ⟨{
    A := A
    C := C
    S := S
    D := D
    d := fun x => G.degree x
    m := G.edgeFinset.card
    B := B
    na := na
    nc := nc
    lo := lo
    hi := upper
    limit := deg
    defA := rfl
    defC := ?_
    rows := ?_
    cols := ?_
    ties := ?_
    edge := ?_
    budget := ?_
  }⟩
  · have total : (∑ x, (8 - G.degree x)) + 2 * G.edgeFinset.card = 200 := by
      have h : (∑ x, (8 - G.degree x + G.degree x)) = ∑ _x : Fin 25, 8 :=
        sum_congr rfl fun x _ => Nat.sub_add_cancel (deg x)
      rw [sum_add_distrib, sum_degrees_eq_twice_card_edges, sum_const,
        card_univ, Fintype.card_fin, smul_eq_mul] at h
      exact h
    have hc := sum_erase_add (Aᶜ) (fun x => 8 - G.degree x) vc
    rw [dv, Nat.sub_self, Nat.add_zero] at hc
    rw [← sum_add_sum_compl A, ← hc] at total
    rw [add_comm (∑ x ∈ C, (8 - G.degree x)) B]
    exact total
  · intro x hx
    refine ⟨inter_subset_right, inter_subset_right, ?_, ?_, ?_⟩
    · rw [← rest x hx]
      exact (card_inter_add_card_sdiff (G.neighborFinset x) A).trans
        (G.card_neighborFinset_eq_degree x)
    · obtain ⟨a, hxa, hva⟩ := sat x v (mem_erase.mp hx).1 (miss x hx)
      exact card_pos.mpr ⟨a, mem_inter.mpr
        ⟨(G.mem_neighborFinset x a).mpr hxa, (G.mem_neighborFinset v a).mpr hva⟩⟩
    · intro empty
      have sub : G.neighborFinset x ⊆ A := by
        intro y hy
        by_contra hn
        have h : y ∈ D x := by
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
  · intro a ha
    have vn : v ∈ G.neighborFinset a :=
      (G.mem_neighborFinset a v).mpr ((G.mem_neighborFinset v a).mp ha).symm
    have eq : (C.filter fun x => a ∈ S x) = (G.neighborFinset a).erase v := by
      ext x
      constructor
      · intro h
        obtain ⟨hx, hax⟩ := mem_filter.mp h
        have e := (G.mem_neighborFinset x a).mp (mem_inter.mp hax).1
        exact mem_erase.mpr ⟨(mem_erase.mp hx).1, (G.mem_neighborFinset a x).mpr e.symm⟩
      · intro h
        obtain ⟨ne, hxa⟩ := mem_erase.mp h
        have e := (G.mem_neighborFinset a x).mp hxa
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne, all_outside G A ai a ha hxa⟩,
          mem_inter.mpr ⟨(G.mem_neighborFinset x a).mpr e.symm, ha⟩⟩
    rw [eq]
    refine ⟨(card_erase_add_one vn).trans (G.card_neighborFinset_eq_degree a), ?_⟩
    intro da
    have h := sum_erase_add (G.neighborFinset a) (fun x => 8 - G.degree x) vn
    rw [dv, Nat.sub_self, Nat.add_zero] at h
    rw [h]
    exact best a da
  · rintro hB ⟨x, _, dx⟩
    exact tie hB ⟨x, dx⟩
  · intro x hx y hy
    have hxy := (mem_inter.mp hy).1
    have dis : Disjoint (G.neighborFinset x) (G.neighborFinset y) := by
      refine disjoint_left.mpr fun a hax hay => ?_
      exact independent_neighbors G tf x y hxy a hax ((G.mem_neighborFinset y a).mp hay)
    have hyx := (G.mem_neighborFinset y x).mpr ((G.mem_neighborFinset x y).mp hxy).symm
    exact ⟨mem_inter.mpr ⟨hyx, hx⟩, dis.mono inter_subset_left inter_subset_left,
      dis.mono inter_subset_left inter_subset_left⟩
  · intro U T ua tc
    have dis : Disjoint A T := disjoint_left.mpr fun x ha ht => out x (tc ht) ha
    have h := move_bound G A ai bad U T ua dis
    simp only [S, D, inter_assoc, inter_eq_right.mpr ua, inter_eq_right.mpr tc]
    omega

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

abbrev Frame.i (b : Frame) (U : Points) (x : Fin 25) := (b.S x ∩ U).card

lemma majority_bound (b : Frame) (U : Points) (ua : U ⊆ b.A) (un : 0 < U.card) :
    (∑ x ∈ b.C, majority U.card (b.i U x) (b.d x) (b.s x)) ≤
      2 * (b.g + U.card + ∑ x ∈ b.C, b.i U x) := by
  have eq : (∑ a ∈ U, b.d a) = (∑ x ∈ b.C, b.i U x) + U.card := by
    have e : (∑ a ∈ U, b.d a) = ∑ a ∈ U, ((∑ _x ∈ b.col a, 1) + 1) := by
      refine sum_congr rfl fun a ha => ?_
      rw [sum_const, smul_eq_mul, mul_one]
      exact (b.cols a (ua ha)).1.symm
    rw [e, sum_add_distrib, mix_cols]
    simp only [Frame.i, sum_const, smul_eq_mul, mul_one]
  rw [show b.g + U.card + (∑ x ∈ b.C, b.i U x) = b.g + (∑ a ∈ U, b.d a) by omega]
  have h : (∑ a ∈ U, ∑ x ∈ b.C, if chosen U (b.S x) a then
      b.d x + 2 * b.i U x - 2 * b.s x else 0) ≤ ∑ _a ∈ U, (b.g + ∑ p ∈ U, b.d p) := by
    refine sum_le_sum fun a _ => ?_
    let T := b.C.filter (fun x => chosen U (b.S x) a)
    have ind : ∀ x ∈ T, ∀ y ∈ T, y ∉ b.D x := by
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
    have t := take_bound b U T ua (filter_subset _ _)
    rw [no_internal b _ ind, add_zero] at t
    rw [← sum_filter]
    exact t
  rw [sum_comm, sum_const, smul_eq_mul] at h
  apply Nat.le_of_mul_le_mul_left _ un
  rw [mul_left_comm U.card 2]
  refine le_trans ?_ (Nat.mul_le_mul_left 2 h)
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun x _ => ?_
  unfold majority Frame.i chosen
  split_ifs with h₁ h₂
  · simp only [h₁, true_or, if_true, sum_const, smul_eq_mul]
    rw [mul_left_comm U.card 2]
  · simp only [h₂, lt_self_iff_false, false_or, true_and, integrate, mul_zero, add_zero,
      one_mul, Nat.mul_assoc, le_refl]
  · simp only [h₁, h₂, false_and, or_self, if_false, sum_const_zero, zero_mul, mul_zero, le_refl]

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

set_option maxHeartbeats 1300000 in
lemma drop_coeff (j k i : ℕ) (hj : 1 ≤ j ∧ j ≤ 3) (hk : j < k ∧ k ≤ 8) (hi : i ≤ k) :
    let E := fun f : ℕ → ℕ → ℕ → ℕ =>
      i*f j (k-1) (i-1) + (k-i)*f j (k-1) i = (k-j)*f j k i
    E aOne ∧ E aTwo ∧ E aThree ∧ E aCost ∧ k*aCount j (k-1) = (k-j)*aCount j k := by
  have h : ∀ J : Fin 4, ∀ K I : Fin 9, let j := J.val; let k := K.val; let i := I.val
      1 ≤ j ∧ j ≤ 3 → j < k ∧ k ≤ 8 → i ≤ k →
      let E := fun f : ℕ → ℕ → ℕ → ℕ =>
        i*f j (k-1) (i-1) + (k-i)*f j (k-1) i = (k-j)*f j k i
      E aOne ∧ E aTwo ∧ E aThree ∧ E aCost ∧ k*aCount j (k-1) = (k-j)*aCount j k := by decide
  exact h ⟨j, by omega⟩ ⟨k, by omega⟩ ⟨i, by omega⟩ hj hk hi

lemma drop_subtotal (j k i d s : ℕ) (hj : 1 ≤ j ∧ j ≤ 3)
    (hk : j < k ∧ k ≤ 8) (hi : i ≤ k) :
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
      aCount j K.card * (b.g+j) + ∑ x ∈ b.C, aCost j K.card (b.i K x) := by
  suffices h : ∀ k : ℕ, ∀ U : Points, U ⊆ b.A → U.card = k →
      (∑ x ∈ b.C, subtotal j k (b.i U x) (b.d x) (b.s x)) ≤
      aCount j k * (b.g+j) + ∑ x ∈ b.C, aCost j k (b.i U x) from h _ K ka rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro U ua nu
    have lim : k ≤ 8 := by rw [← nu, ← b.na]; exact card_le_card ua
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
          ∑ a ∈ U, (aCount j (k-1) * (b.g+j) +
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

/- A histogram records the degree d and support size s of each kind
   of row, together with its multiplicity. -/
abbrev Kind := ℕ × ℕ
abbrev Hist := List (Kind × ℕ)
def pop (q : Hist) (f : Kind → ℤ) : ℤ := (q.map fun t => (t.2 : ℤ) * f t.1).sum
def Represents (V : Points) (r : Fin 25 → Kind) (q : Hist) : Prop :=
  ∀ f : Kind → ℤ, (∑ x ∈ V, f (r x)) = pop q f

def subHist : Hist → ℕ → List Hist
  | [], n => if n = 0 then [[]] else []
  | (z,k)::q, n => (List.range (min k n + 1)).flatMap fun a =>
      (subHist q (n-a)).map fun p => if a = 0 then p else (z,a)::p

abbrev Frame.key (b : Frame) (x : Fin 25) : Kind := (b.d x, b.s x)

def twinsum (q : Hist) (f : Kind → Kind → ℤ) : ℤ :=
  pop q (fun k => pop q (f k) - f k k)

lemma rep_pairs (V : Points) (r : Fin 25 → Kind) (q : Hist) (h : Represents V r q)
    (f : Kind → Kind → ℤ) :
    (∑ x ∈ V, ∑ y ∈ V.erase x, f (r x) (r y)) = twinsum q f := by
  unfold twinsum
  rw [← h]
  refine sum_congr rfl fun x hx => ?_
  rw [← h, ← sum_erase_add _ _ hx, add_sub_cancel_right]

lemma ordered (V : Points) (f : Fin 25 → Fin 25 → ℤ) :
    (∑ x ∈ V, ∑ y ∈ V.erase x, f x y) = ∑ x ∈ V, ∑ y ∈ V.erase x, f y x := by
  have eq (g : Fin 25 → Fin 25 → ℤ) :
      (∑ x ∈ V, ∑ y ∈ V.erase x, g x y) + (∑ x ∈ V, g x x) =
        ∑ x ∈ V, ∑ y ∈ V, g x y := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x hx => sum_erase_add _ _ hx
  suffices he : (∑ x ∈ V, ∑ y ∈ V.erase x, f x y) + (∑ x ∈ V, f x x) =
      (∑ x ∈ V, ∑ y ∈ V.erase x, f y x) + (∑ x ∈ V, f x x) from add_right_cancel he
  rw [eq, eq (fun x y => f y x), sum_comm]

def touch (b : Frame) (x y : Fin 25) := (b.S y ∩ b.S x).card
def connected (b : Frame) (x y : Fin 25) := if y ∈ b.D x then 1 else 0

lemma touch_sum (b : Frame) (x : Fin 25) (hx : x ∈ b.C) :
    (∑ y ∈ b.C.erase x, touch b x y) ≤ 6*b.s x ∧
    6*b.s x ≤ (∑ y ∈ b.C.erase x, touch b x y) + b.B := by
  have sub := (b.rows x hx).1
  have eq : (∑ y ∈ b.C, touch b x y) + (∑ a ∈ b.S x, (8 - b.d a)) = 7*b.s x := by
    have swap := mix_cols b (b.S x) (fun _ => 1)
    simp only [sum_const, smul_eq_mul, mul_one] at swap
    unfold touch Frame.s
    rw [← swap, ← sum_add_distrib, mul_comm 7, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun a ha => ?_
    have h : (b.col a).card + 1 = b.d a := (b.cols a (sub ha)).1
    have := b.limit a
    omega
  have h : (∑ a ∈ b.S x, (8 - b.d a)) ≤ b.B := by
    rw [← b.defA]
    exact sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => Nat.zero_le _
  rw [← sum_erase_add _ _ hx, show touch b x x = b.s x by unfold touch; rw [inter_self]] at eq
  omega

lemma adj_sum (b : Frame) (x : Fin 25) (hx : x ∈ b.C) (f : Fin 25 → ℕ) :
    (∑ y ∈ b.C.erase x, connected b x y * f y) = ∑ y ∈ b.D x, f y := by
  have sub : b.D x ⊆ b.C.erase x := by
    intro y hy
    refine mem_erase.mpr ⟨?_,(b.rows x hx).2.1 hy⟩
    intro he
    subst y
    have z := disjoint_self.mp (b.edge x hx x hy).2.2
    rw [z] at hy
    exact notMem_empty _ hy
  simp only [connected, ite_mul, one_mul, zero_mul, ← sum_filter, filter_mem_eq_inter,
    inter_eq_right.mpr sub]

def Frame.two (b : Frame) : ℕ := (b.A.filter fun a => b.d a = 6).card

lemma col_degree (b : Frame) (a : Fin 25) (ha : a ∈ b.A) : 6 ≤ b.d a := by
  have h : 8 - b.d a ≤ b.B :=
    (single_le_sum (f := fun x => 8 - b.d x) (fun _ _ => Nat.zero_le _) ha).trans
      b.defA.le
  have lo := b.lo
  have hi := b.hi
  omega

lemma tier_expansion (b : Frame) {R : Type} [AddCommMonoid R] (f : ℕ → R) :
    (∑ a ∈ b.A, f (b.d a)) =
      (b.A.filter fun a => b.d a = 8).card • f 8 +
      (b.A.filter fun a => b.d a = 7).card • f 7 +
      (b.A.filter fun a => b.d a = 6).card • f 6 := by
  simp only [← sum_const, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun a ha => ?_
  have lo := col_degree b a ha
  have hi := b.limit a
  have h : b.d a = 8 ∨ b.d a = 7 ∨ b.d a = 6 := by omega
  rcases h with h | h | h <;> simp [h]

lemma tier_numbers (b : Frame) :
    (b.A.filter fun a => b.d a = 8).card = 8+b.two-b.B ∧
    (b.A.filter fun a => b.d a = 7).card = b.B-2*b.two ∧
    2*b.two ≤ b.B := by
  have num := tier_expansion b (fun _ => (1 : ℕ))
  have defic := tier_expansion b (fun d => 8 - d)
  rw [b.defA] at defic
  simp only [sum_const, smul_eq_mul, mul_one, b.na] at num
  simp [smul_eq_mul] at defic
  unfold Frame.two
  omega

lemma tier_sum (b : Frame) (f : ℕ → ℤ) :
    (∑ a ∈ b.A, f (b.d a)) =
      ((8+b.two-b.B : ℕ) : ℤ)*f 8 + ((b.B-2*b.two : ℕ) : ℤ)*f 7 +
      (b.two : ℤ)*f 6 := by
  obtain ⟨h8, h7, _⟩ := tier_numbers b
  rw [tier_expansion b f, h8, h7]
  simp only [nsmul_eq_mul, Frame.two]

lemma tier_rule (b : Frame) (h : b.B = 2) (z : b.two = 0) :
    ∀ x ∈ b.C, 7 ≤ b.d x := by
  intro x hx
  by_contra small
  obtain ⟨a, ha, low⟩ := b.ties h ⟨x, hx, by omega⟩
  have high := col_degree b a ha
  have pos : 0 < b.two := by
    unfold Frame.two
    exact card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, by omega⟩⟩
  omega

lemma subhist_exists (V : Points) (r : Fin 25 → Kind) (q : Hist)
    (h : Represents V r q) (W : Points) (sub : W ⊆ V) :
    ∃ t ∈ subHist q W.card, Represents W r t := by
  have cons_eq (z : Kind) (k : ℕ) (u : Hist) (f : Kind → ℤ) :
      pop ((z, k) :: u) f = (k : ℤ) * f z + pop u f := by
    simp [pop]
  have nonneg (u : Hist) (z : Kind) :
      0 ≤ pop u (fun y => if y = z then 1 else 0) := by
    induction u with
    | nil => simp [pop]
    | cons e u ih =>
      obtain ⟨y, a⟩ := e
      rw [cons_eq]
      refine add_nonneg ?_ ih
      by_cases hy : y = z
      · rw [if_pos hy, mul_one]
        omega
      · simp [hy]
  induction q generalizing V W with
  | nil =>
    have hc := h (fun _ => 1)
    rw [sum_const, Int.nsmul_eq_mul, mul_one] at hc
    have hv : (V.card : ℤ) = 0 := by simpa only [pop, List.map_nil, List.sum_nil] using hc
    have hw : W.card = 0 := by
      have := card_le_card sub
      omega
    refine ⟨[], by simp [subHist, hw], ?_⟩
    intro f
    simp [card_eq_zero.mp hw, pop]
  | cons e q ih =>
    obtain ⟨z, k⟩ := e
    have count := h (fun y => if y = z then 1 else 0)
    rw [← sum_filter, sum_const, Int.nsmul_eq_mul, mul_one, cons_eq, if_pos rfl, mul_one] at count
    have enough : k ≤ (V.filter fun x => r x = z).card := by
      have := nonneg q z
      omega
    obtain ⟨Z, hz, size⟩ := exists_subset_card_eq enough
    have zv : Z ⊆ V := fun _ hx => (mem_filter.mp (hz hx)).1
    have uniform (Y : Points) (yz : Y ⊆ Z) (f : Kind → ℤ) :
        (∑ x ∈ Y, f (r x)) = (Y.card : ℤ) * f z := by
      calc
        _ = ∑ _x ∈ Y, f z :=
          sum_congr rfl fun x hx => congrArg f (mem_filter.mp (hz (yz hx))).2
        _ = _ := by rw [sum_const, Int.nsmul_eq_mul]
    have rest : Represents (V \ Z) r q := by
      intro f
      have eq := h f
      rw [← sum_sdiff zv, uniform Z (fun _ hx => hx) f, size, cons_eq] at eq
      exact add_right_cancel (eq.trans (add_comm _ _))
    have under : W \ Z ⊆ V \ Z := fun _ hx =>
      mem_sdiff.mpr ⟨sub (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
    obtain ⟨t, ht, rep⟩ := ih (V := V \ Z) (W := W \ Z) rest under
    let a := (W ∩ Z).card
    have ak : a ≤ k := by
      rw [← size]
      exact card_le_card inter_subset_right
    have aw : a ≤ W.card := card_le_card inter_subset_left
    have diff : (W \ Z).card = W.card - a := by
      have split : (W \ Z).card + a = W.card := card_sdiff_add_card_inter W Z
      omega
    rw [diff] at ht
    refine ⟨if a = 0 then t else (z, a) :: t, ?_, ?_⟩
    · rw [subHist]
      refine List.mem_flatMap.mpr ⟨a, List.mem_range.mpr ?_, List.mem_map.mpr ⟨t, ht, rfl⟩⟩
      exact Nat.lt_succ_of_le (le_min ak aw)
    · intro f
      have split : (∑ x ∈ W \ Z, f (r x)) + (∑ x ∈ W ∩ Z, f (r x)) =
          ∑ x ∈ W, f (r x) := by
        rw [← sum_union (disjoint_sdiff_inter _ _), sdiff_union_inter]
      rw [← split, rep f, uniform (W ∩ Z) inter_subset_right f]
      change pop t f + (a : ℤ) * f z = pop (if a = 0 then t else (z, a) :: t) f
      by_cases ha : a = 0
      · simp [ha]
      · rw [if_neg ha, cons_eq, add_comm]

/- Integer form of the three cut sums. -/
def price (j k i : ℕ) (u : Kind) : ℤ :=
  (subtotal j k i u.1 u.2 : ℤ) - aCost j k i

def quota (j k g : ℕ) : ℤ := aCount j k * (g + j : ℤ)

lemma z_bound (b : Frame) (j : ℕ) (hj : 1 ≤ j ∧ j ≤ 3) (K : Points) (ka : K ⊆ b.A) :
    (∑ x ∈ b.C, price j K.card (b.i K x) (b.key x)) ≤ quota j K.card b.g := by
  have h := bundle_bound b j hj K ka
  simp only [price, quota, sum_sub_distrib, ← Nat.cast_sum]
  have z := (Int.ofNat_le.mpr h)
  simp only [Int.natCast_add, Int.natCast_mul] at z
  exact sub_le_iff_le_add.mpr z

structure Mix where
  one : ℕ
  two : ℕ
  three : ℕ

def combined (w : Mix) (k i : ℕ) (u : Kind) : ℤ :=
  w.one * price 1 k i u + w.two * price 2 k i u + w.three * price 3 k i u

def limitSum (w : Mix) (k g : ℕ) : ℤ :=
  w.one * quota 1 k g + w.two * quota 2 k g + w.three * quota 3 k g

lemma weight_bound (b : Frame) (K : Points) (ka : K ⊆ b.A) (w : Mix) :
    (∑ x ∈ b.C, combined w K.card (b.i K x) (b.key x)) ≤ limitSum w K.card b.g := by
  simp only [combined, limitSum, sum_add_distrib, ← mul_sum]
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (z_bound b 1 (by decide) K ka) (Int.natCast_nonneg _))
    (mul_le_mul_of_nonneg_left (z_bound b 2 (by decide) K ka) (Int.natCast_nonneg _)))
    (mul_le_mul_of_nonneg_left (z_bound b 3 (by decide) K ka) (Int.natCast_nonneg _))

structure Factor where
  degree : ℤ
  inc : ℤ
  gain : ℕ
  inside : Mix
  outside : Mix

def side (w : Factor) (r t : Kind) (i e : ℕ) : ℤ :=
  w.degree * e + w.inc * i + (w.gain : ℤ) * (e * minor t.1 t.2 : ℕ) +
  combined w.inside r.2 i t +
  combined w.outside (8-r.2) (t.2-i) t

def target (g B : ℕ) (w : Factor) (r : Kind) : ℤ :=
  w.degree * (r.1-r.2 : ℕ) + w.inc * (6*r.2 : ℕ) + (-w.inc).toNat * (B : ℤ) +
    w.gain * (g : ℤ) +
    (limitSum w.inside r.2 g - combined w.inside r.2 r.2 r) +
    (limitSum w.outside (8-r.2) g - combined w.outside (8-r.2) 0 r)

lemma inside_sum (b : Frame) (x : Fin 25) (hx : x ∈ b.C) (w : Mix) :
    (∑ y ∈ b.C.erase x, combined w (b.s x) (touch b x y) (b.key y)) ≤
      limitSum w (b.s x) b.g - combined w (b.s x) (b.s x) (b.key x) := by
  have h := weight_bound b (b.S x) (b.rows x hx).1 w
  rw [← sum_erase_add _ _ hx,
    show b.i (b.S x) x = b.s x by unfold Frame.i; rw [inter_self]] at h
  exact le_sub_iff_add_le.mpr h

lemma outside_sum (b : Frame) (x : Fin 25) (hx : x ∈ b.C) (w : Mix) :
    (∑ y ∈ b.C.erase x, combined w (8-b.s x) (b.s y - touch b x y) (b.key y)) ≤
      limitSum w (8-b.s x) b.g - combined w (8-b.s x) 0 (b.key x) := by
  have h := weight_bound b (b.A \ b.S x) sdiff_subset w
  rw [card_sdiff_of_subset (b.rows x hx).1, b.na, ← sum_erase_add _ _ hx,
    show b.i (b.A \ b.S x) x = 0 by
      unfold Frame.i
      apply card_eq_zero.mpr
      exact eq_empty_iff_forall_notMem.mpr fun _ hy =>
        (mem_sdiff.mp (mem_inter.mp hy).2).2 (mem_inter.mp hy).1] at h
  apply le_sub_iff_add_le.mpr
  refine le_trans (le_of_eq (congrArg (· + _) (sum_congr rfl fun y hy => ?_))) h
  have eq : b.S y ∩ (b.A \ b.S x) = b.S y \ b.S x := by
    ext z
    have sub : z ∈ b.S y → z ∈ b.A := fun hz => (b.rows y (mem_erase.mp hy).2).1 hz
    simp only [mem_sdiff, mem_inter]
    tauto
  have id : b.s y - touch b x y = b.i (b.A \ b.S x) y := by
    unfold Frame.i Frame.s touch
    rw [eq]
    have := card_sdiff_add_card_inter (b.S y) (b.S x)
    omega
  rw [id]

lemma side_bound (b : Frame) (x : Fin 25) (hx : x ∈ b.C) (w : Factor) :
    (∑ y ∈ b.C.erase x, side w (b.key x) (b.key y) (touch b x y) (connected b x y)) ≤
      target b.g b.B w (b.key x) := by
  have ed : (∑ y ∈ b.C.erase x, connected b x y) = b.d x - b.s x := by
    have h := adj_sum b x hx (fun _ => 1)
    simp only [sum_const, smul_eq_mul, mul_one] at h
    have sz : b.s x + (b.D x).card = b.d x := (b.rows x hx).2.2.1
    omega
  have adj : (∑ y ∈ b.C.erase x, connected b x y * b.p y) ≤ b.g := by
    rw [adj_sum b x hx]
    exact nbhd_gain b x hx
  have inc : w.inc * ((∑ y ∈ b.C.erase x, touch b x y : ℕ) : ℤ) ≤
      w.inc * (6*b.s x : ℕ) + (-w.inc).toNat * (b.B : ℤ) := by
    obtain ⟨le,ge⟩ := touch_sum b x hx
    by_cases h : 0 ≤ w.inc
    · exact le_add_of_le_of_nonneg
        (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr le) h)
        (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
    · have h' := mul_le_mul_of_nonpos_left (Int.ofNat_le.mpr ge) (le_of_not_ge h)
      rw [Int.natCast_add, mul_add] at h'
      rw [Int.toNat_of_nonneg (by omega : 0 ≤ -w.inc), neg_mul]
      omega
  simp only [side, target, sum_add_distrib, ← mul_sum, ← Nat.cast_sum]
  refine add_le_add (add_le_add (add_le_add ?_ ?_) (inside_sum b x hx w.inside))
    (outside_sum b x hx w.outside)
  · rw [ed, add_assoc (w.degree * _)]
    exact add_le_add le_rfl inc
  · exact mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr adj) (Int.natCast_nonneg _)

/- To account for intersection sizes, charge each pair once in every
   column containing it. The correction at a single point can be checked
   on subhistograms of size equal to the column length. -/
structure Balance where
  L : Kind → Kind → ℤ
  u : Kind → ℤ
  lower : ℕ → ℤ

def neutral : Balance := ⟨fun _ _ => 0, fun _ => 0, fun _ => 0⟩

noncomputable def colValue (b : Frame) (v : Balance) (a : Fin 25) : ℤ :=
  (∑ x ∈ b.col a, ∑ y ∈ (b.col a).erase x, v.L (b.key x) (b.key y)) -
    2 * ∑ x ∈ b.col a, v.u (b.key x)

lemma col_pair (b : Frame) (L : Kind → Kind → ℤ) :
    (∑ x ∈ b.C, ∑ y ∈ b.C.erase x, L (b.key x) (b.key y) * touch b x y) =
      ∑ a ∈ b.A, ∑ x ∈ b.col a, ∑ y ∈ (b.col a).erase x, L (b.key x) (b.key y) := by
  have swap (x : Fin 25) (hx : x ∈ b.C) :
      (∑ y ∈ b.C.erase x, L (b.key x) (b.key y) * touch b x y) =
        ∑ a ∈ b.A, if a ∈ b.S x then ∑ y ∈ (b.col a).erase x, L (b.key x) (b.key y) else 0 := by
    calc
      _ = ∑ y ∈ b.C.erase x, ∑ a ∈ b.A,
          if a ∈ b.S x then (if a ∈ b.S y then L (b.key x) (b.key y) else 0) else 0 := by
        refine sum_congr rfl fun y _ => ?_
        rw [← sum_filter, ← sum_filter]
        have eq : ((b.A.filter fun a => a ∈ b.S x).filter fun a => a ∈ b.S y) =
            b.S y ∩ b.S x := by
          rw [filter_mem_eq_inter, filter_mem_eq_inter, inter_eq_right.mpr (b.rows x hx).1, inter_comm]
        rw [eq, sum_const, nsmul_eq_mul, mul_comm]
        rfl
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun a _ => ?_
        by_cases h : a ∈ b.S x
        · simp only [if_pos h, ← sum_filter]
          have eq : ((b.C.erase x).filter fun y => a ∈ b.S y) = (b.col a).erase x := by
            ext z
            simp only [Frame.col, mem_filter, mem_erase]
            tauto
          rw [eq]
        · simp only [if_neg h, sum_const_zero]
  rw [sum_congr rfl swap, sum_comm]
  exact sum_congr rfl fun a _ => (sum_filter _ _).symm

lemma col_single (b : Frame) (u : Kind → ℤ) :
    (∑ a ∈ b.A, ∑ x ∈ b.col a, u (b.key x)) =
      ∑ x ∈ b.C, b.s x * u (b.key x) := by
  simp only [Frame.col, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (b.rows x hx).1, sum_const, nsmul_eq_mul]

def checkCol (g B : ℕ) (v : Balance) (d : ℕ) (q : Hist) : Bool :=
  if pop q (fun k => star k.1 k.2) ≤ (g : ℤ) + d ∧
      (d = 8 → (B : ℤ) ≤ pop q (fun k => (8-k.1 : ℕ))) then
    decide (v.lower d ≤ twinsum q v.L - 2*pop q v.u)
  else true

def checkGrade (g B : ℕ) (v : Balance) (q : Hist) (d : ℕ) :=
  (subHist q (d-1)).all (checkCol g B v d)

def checkCols (g B t : ℕ) (q : Hist) (v : Option Balance) : Bool :=
  match v with
  | none => true
  | some z => checkGrade g B z q 8 &&
      (t == 0 || checkGrade g B z q 6) &&
      (B == 2*t || checkGrade g B z q 7)

lemma check_cols_sound (b : Frame) (q : Hist) (rep : Represents b.C b.key q) (w : Option Balance)
    (ok : checkCols b.g b.B b.two q w = true) (a : Fin 25) (ha : a ∈ b.A) :
    (w.getD neutral).lower (b.d a) ≤ colValue b (w.getD neutral) a := by
  cases w with
  | none => simp [neutral, colValue]
  | some v =>
    change v.lower (b.d a) ≤ colValue b v a
    have test : checkGrade b.g b.B v q (b.d a) = true := by
      have low := col_degree b a ha
      have high := b.limit a
      simp only [checkCols, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ok
      rcases (show b.d a = 8 ∨ b.d a = 6 ∨ b.d a = 7 by omega) with e | e | e
      · rw [e]; exact ok.1.1
      · have pos : 0 < b.two := card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,e⟩⟩
        rw [e]; exact ok.1.2.resolve_left pos.ne'
      · have pos : 0 < (b.A.filter (fun y => b.d y = 7)).card :=
          card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,e⟩⟩
        rw [(tier_numbers b).2.1] at pos
        rw [e]; exact ok.2.resolve_left (by omega)
    obtain ⟨p,hp,rp⟩ := subhist_exists b.C b.key q rep (b.col a) (filter_subset _ _)
    have sz : (b.col a).card = b.d a - 1 := by
      have h : (b.col a).card + 1 = b.d a := (b.cols a ha).1
      omega
    rw [sz] at hp
    have h := List.all_eq_true.mp test p hp
    have cond : pop p (fun k => star k.1 k.2) ≤ (b.g : ℤ) + b.d a ∧
        (b.d a = 8 → (b.B : ℤ) ≤ pop p (fun k => (8-k.1 : ℕ))) := by
      rw [← rp, ← rp]
      simp only [← Nat.cast_sum]
      constructor
      · simpa only [Int.natCast_add] using Int.ofNat_le.mpr (star_bound b a ha)
      · intro e
        exact Int.ofNat_le.mpr ((b.cols a ha).2 e)
    rw [checkCol, if_pos cond, decide_eq_true_eq] at h
    unfold colValue
    rw [rep_pairs _ _ _ rp, rp]
    exact h

/- The endpoints of an internal edge have disjoint supports. For
   a nonedge all intersections consistent with the two sizes are used. -/
def least : ℕ → (ℕ → ℤ) → ℤ
  | 0, f => f 0
  | n+1, f => min (f (n+1)) (least n f)

lemma least_le (n : ℕ) (f : ℕ → ℤ) (i : ℕ) (hi : i ≤ n) : least n f ≤ f i := by
  induction n with
  | zero => rw [show i = 0 by omega, least]
  | succ n ih =>
    rw [least]
    by_cases h : i = n + 1
    · rw [h]; exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih (by omega))

structure Plan where
  row : Kind → Factor
  col : Option Balance

def cost (w : Plan) (r t : Kind) (i e : ℕ) : ℤ :=
  side (w.row r) r t i e + side (w.row t) t r i e - (w.col.getD neutral).L r t * i

def floorCost (w : Plan) (r t : Kind) : ℤ :=
  let lo := r.2 + t.2 - 8
  let hi := min r.2 t.2
  least (hi-lo) fun k =>
    let i := k+lo
    if i = 0 then min (cost w r t 0 0) (cost w r t 0 1) else cost w r t i 0

def lifted (b : Frame) (w : Plan) (x y : Fin 25) :=
  side (w.row (b.key x)) (b.key x) (b.key y) (touch b x y) (connected b x y)

lemma floor_le (b : Frame) (w : Plan) (x y : Fin 25) (hx : x ∈ b.C) (hy : y ∈ b.C) :
    floorCost w (b.key x) (b.key y) +
      (w.col.getD neutral).L (b.key x) (b.key y) * touch b x y ≤
        lifted b w x y + lifted b w y x := by
  have low : b.s x + b.s y - 8 ≤ touch b x y := by
    have le := card_le_card (union_subset (b.rows y hy).1 (b.rows x hx).1)
    rw [b.na] at le
    have := card_union_add_card_inter (b.S y) (b.S x)
    unfold touch Frame.s
    omega
  have high : touch b x y ≤ min (b.s x) (b.s y) :=
    le_min (card_le_card inter_subset_right) (card_le_card inter_subset_left)
  have th : touch b y x = touch b x y := by unfold touch; rw [inter_comm]
  have adj : connected b y x = connected b x y := by
    have h : x ∈ b.D y ↔ y ∈ b.D x :=
      ⟨fun h => (b.edge y hy x h).1,fun h => (b.edge x hx y h).1⟩
    simp only [connected, h]
  unfold lifted
  rw [th, adj]
  apply le_sub_iff_add_le.mp
  change floorCost w (b.key x) (b.key y) ≤
    cost w (b.key x) (b.key y) (touch b x y) (connected b x y)
  unfold floorCost
  refine le_trans (least_le _ _ (touch b x y - (b.s x + b.s y - 8))
    (Nat.sub_le_sub_right high _)) ?_
  dsimp only [Frame.key]
  rw [Nat.sub_add_cancel low]
  by_cases e : y ∈ b.D x
  · have eq : touch b x y = 0 := by
      exact card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp (b.edge x hx y e).2.1.symm)
    simp only [eq, if_true, connected, if_pos e]
    exact min_le_right _ _
  · rw [show connected b x y = 0 from if_neg e]
    split_ifs with h
    · rw [h]; exact min_le_left _ _
    · exact le_rfl

def income (B t : ℕ) (v : Balance) : ℤ :=
  ((8+t-B : ℕ) : ℤ)*v.lower 8 + ((B-2*t : ℕ) : ℤ)*v.lower 7 + t*v.lower 6

def lowerSum (B t : ℕ) (w : Plan) (q : Hist) : ℤ :=
  twinsum q (floorCost w) + (income B t (w.col.getD neutral) +
    2 * pop q (fun k => k.2 * (w.col.getD neutral).u k))

def upperSum (g B : ℕ) (w : Plan) (q : Hist) : ℤ :=
  2 * pop q (fun k => target g B (w.row k) k)

def verifies (g B t : ℕ) (q : Hist) (w : Plan) : Bool :=
  checkCols g B t q w.col && decide (upperSum g B w q < lowerSum B t w q)

lemma clash (b : Frame) (q : Hist) (rep : Represents b.C b.key q) (w : Plan)
    (ok : verifies b.g b.B b.two q w = true) : False := by
  simp only [verifies, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨col,lt⟩ := ok
  let v := w.col.getD neutral
  have charges : income b.B b.two v + 2 * pop q (fun k => k.2 * v.u k) ≤
      ∑ x ∈ b.C, ∑ y ∈ b.C.erase x, v.L (b.key x) (b.key y) * touch b x y := by
    have hc : (∑ a ∈ b.A, v.lower (b.d a)) ≤ ∑ a ∈ b.A, colValue b v a :=
      sum_le_sum (check_cols_sound b q rep w.col col)
    unfold colValue at hc
    rw [tier_sum b v.lower, sum_sub_distrib, ← mul_sum, col_single] at hc
    rw [col_pair, ← rep]
    exact le_sub_iff_add_le.mp hc
  have edges :
      twinsum q (floorCost w) +
        (∑ x ∈ b.C, ∑ y ∈ b.C.erase x, v.L (b.key x) (b.key y) * touch b x y) ≤
      (∑ x ∈ b.C, ∑ y ∈ b.C.erase x, lifted b w x y) +
        (∑ x ∈ b.C, ∑ y ∈ b.C.erase x, lifted b w y x) := by
    rw [← rep_pairs _ _ _ rep, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun x hx => ?_
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun y hy => floor_le b w x y hx (mem_erase.mp hy).2
  rw [← ordered b.C (lifted b w), ← two_mul] at edges
  apply lt.not_ge
  refine le_trans (add_le_add le_rfl charges) (le_trans edges ?_)
  unfold upperSum
  rw [← rep]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun x hx => side_bound b x hx (w.row (b.key x)))
    (by decide : (0 : ℤ) ≤ 2)

/- Compact representation of the multipliers. Each word records a
   layout (pair constraints only, also triples, or column corrections)
   and the common digit width. Signed digits alternate 0, -1, 1, -2, ...
   These are only proposed weights. Every bound is rechecked below. -/
def position (k : Kind) : Hist → ℕ
  | [] => 0
  | (j,_)::rest => if k.1 == j.1 && k.2 == j.2 then 0 else position k rest + 1

def unzig (u : ℕ) : ℤ :=
  if u % 2 = 0 then (u/2 : ℕ) else -((u/2+1 : ℕ) : ℤ)

def digits (n w p : ℕ) := (n >>> (p*w)) % (2^w)

def readFactor (mode : ℕ) (f : ℕ → ℕ) : Factor :=
  if mode = 0 then
    ⟨unzig (f 0), unzig (f 1), 0, ⟨f 2, f 3, 0⟩, ⟨f 4, f 5, 0⟩⟩
  else if mode = 1 then
    ⟨unzig (f 0), unzig (f 1), f 2, ⟨f 3, f 4, f 5⟩, ⟨f 6, f 7, f 8⟩⟩
  else
    ⟨unzig (f 0), 0, f 2, ⟨0, f 3, f 4⟩, ⟨0, f 5, f 6⟩⟩

def triIndex (i j : ℕ) := max i j * (max i j + 1) / 2 + min i j

def decode (q : Hist) (word : ℕ) : Plan :=
  let mode := word % 4
  let w := word / 4 % 64
  let n := word / 256
  let span := if mode = 0 then 6 else if mode = 1 then 9 else 7
  let read := fun k i => digits n w (span * position k q + i)
  let rest := span * q.length
  let top := n >>> ((rest + q.length * (q.length+1) / 2) * w)
  { row := fun k => readFactor mode (read k)
    col := if mode = 2 then some
      { L := fun r t => unzig (digits n w (rest + triIndex (position r q) (position t q)))
        u := fun r => unzig (read r 1)
        lower := fun d => unzig (digits top (w+7) (8-d)) }
      else none }

def freq (C : Points) (p : Fin 25 → ℕ) (k : ℕ) :=
  (C.filter fun x => p x = k).card

lemma freq_erase (C : Points) (p : Fin 25 → ℕ) (z : Fin 25) (hz : z ∈ C) (k : ℕ) :
    freq (C.erase z) p k = freq C p k - if p z = k then 1 else 0 := by
  simp only [freq, card_filter]
  rw [← sum_erase_add C (fun x => if p x = k then (1 : ℕ) else 0) hz, Nat.add_sub_cancel]

lemma freq_drop (C N : Points) (p : Fin 25 → ℕ) (hn : N ⊆ C) (k : ℕ) (hk : 0 < k) :
    freq C (fun x => p x - if x ∈ N then 2 else 0) k =
      freq C p k - freq N p k + freq N p (k + 2) := by
  let q (x : Fin 25) := p x - if x ∈ N then 2 else 0
  have split (f : Fin 25 → ℕ) : freq C f k = freq (C \ N) f k + freq N f k := by
    simp only [freq, card_filter]
    rw [sum_sdiff hn]
  have outside : freq (C \ N) q k = freq (C \ N) p k := by
    simp only [freq, card_filter]
    refine sum_congr rfl fun x hx => ?_
    simp only [q, if_neg (mem_sdiff.mp hx).2, Nat.sub_zero]
  have inside : freq N q k = freq N p (k + 2) := by
    simp only [freq, card_filter]
    refine sum_congr rfl fun x hx => ?_
    have eq : p x - 2 = k ↔ p x = k + 2 := by omega
    simp only [q, if_pos hx, eq]
  change freq C q k = freq C p k - freq N p k + freq N p (k + 2)
  rw [split q, split p, outside, inside, Nat.add_sub_cancel]

lemma freq_sum (C : Points) (p : Fin 25 → ℕ) (up : ∀ x ∈ C, p x ≤ 6) :
    freq C p 1 + 2 * freq C p 2 + 3 * freq C p 3 + 4 * freq C p 4 +
      5 * freq C p 5 + 6 * freq C p 6 = ∑ x ∈ C, p x := by
  simp only [freq, card_filter, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  have range : p x = 0 ∨ p x = 1 ∨ p x = 2 ∨ p x = 3 ∨ p x = 4 ∨ p x = 5 ∨ p x = 6 := by
    have := up x hx
    omega
  rcases range with h | h | h | h | h | h | h <;> simp [h]

/- The counts of positive gains (from one to six) after a sequence
   of moves. A neighbor of a chosen row loses two units. -/
structure Bag where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  f : ℕ

def census (C : Points) (p : Fin 25 → ℕ) : Bag :=
  ⟨freq C p 1, freq C p 2, freq C p 3, freq C p 4, freq C p 5, freq C p 6⟩

def Bag.big (u : Bag) : ℕ :=
  if u.f ≠ 0 then 6 else if u.e ≠ 0 then 5 else if u.d ≠ 0 then 4
  else if u.c ≠ 0 then 3 else if u.b ≠ 0 then 2 else if u.a ≠ 0 then 1 else 0

def Bag.remove (u : Bag) (k : ℕ) : Bag :=
  ⟨u.a - if k = 1 then 1 else 0, u.b - if k = 2 then 1 else 0,
   u.c - if k = 3 then 1 else 0, u.d - if k = 4 then 1 else 0,
   u.e - if k = 5 then 1 else 0, u.f - if k = 6 then 1 else 0⟩

def Bag.drop (u w : Bag) : Bag :=
  ⟨u.a-w.a+w.c, u.b-w.b+w.d, u.c-w.c+w.e, u.d-w.d+w.f, u.e-w.e, u.f-w.f⟩

def someLE : ℕ → (ℕ → Bool) → Bool
  | 0, p => p 0
  | n+1, p => p (n+1) || someLE n p

lemma someLE_intro {n i : ℕ} (p : ℕ → Bool) (bound : i ≤ n) (ok : p i = true) :
    someLE n p = true := by
  induction n with
  | zero => rw [show i = 0 by omega] at ok; exact ok
  | succ n ih =>
    rw [someLE, Bool.or_eq_true]
    by_cases h : i = n + 1
    · exact Or.inl (h ▸ ok)
    · exact Or.inr (ih (by omega))

def seek (u : Bag) (h : ℕ) (p : Bag → Bool) : Bool :=
  someLE (min u.f (h/6)) fun f =>
  someLE (min u.e ((h-6*f)/5)) fun e =>
  someLE (min u.d ((h-6*f-5*e)/4)) fun d =>
  someLE (min u.c ((h-6*f-5*e-4*d)/3)) fun c =>
  someLE (min u.b ((h-6*f-5*e-4*d-3*c)/2)) fun b =>
  someLE (min u.a (h-6*f-5*e-4*d-3*c-2*b)) fun a =>
  p ⟨a,b,c,d,e,f⟩

lemma seek_intro {C N : Points} (hn : N ⊆ C) (p : Fin 25 → ℕ) (up : ∀ x ∈ N, p x ≤ 6)
    (h : ℕ) (cap : (∑ x ∈ N, p x) ≤ h) (t : Bag → Bool) (yes : t (census N p) = true) :
    seek (census C p) h t = true := by
  rw [← freq_sum N p up] at cap
  have sm (i : ℕ) : freq N p i ≤ freq C p i :=
    card_le_card (filter_subset_filter _ hn)
  unfold seek
  refine someLE_intro (i := freq N p 6) _ (le_min (sm _) (by omega)) ?_
  refine someLE_intro (i := freq N p 5) _ (le_min (sm _) (by omega)) ?_
  refine someLE_intro (i := freq N p 4) _ (le_min (sm _) (by omega)) ?_
  refine someLE_intro (i := freq N p 3) _ (le_min (sm _) (by omega)) ?_
  refine someLE_intro (i := freq N p 2) _ (le_min (sm _) (by omega)) ?_
  exact someLE_intro (i := freq N p 1) _ (le_min (sm _) (by omega)) yes

def possible : ℕ → ℕ → Bag → Bool
  | 0, h, u => decide (u.big ≤ h)
  | n+1, h, u =>
      let k := u.big
      if k = 0 then true else if h < k then false else
      let v := u.remove k
      seek v h fun w => possible n (h-k) (v.drop w)

lemma top_exists (C : Points) (p : Fin 25 → ℕ) (nz : (census C p).big ≠ 0) :
    ∃ z ∈ C, p z = (census C p).big := by
  have pos : freq C p (census C p).big ≠ 0 := by
    unfold Bag.big at nz ⊢
    by_cases h6 : (census C p).f ≠ 0
    · rw [if_pos h6]; exact h6
    rw [if_neg h6] at nz ⊢
    by_cases h5 : (census C p).e ≠ 0
    · rw [if_pos h5]; exact h5
    rw [if_neg h5] at nz ⊢
    by_cases h4 : (census C p).d ≠ 0
    · rw [if_pos h4]; exact h4
    rw [if_neg h4] at nz ⊢
    by_cases h3 : (census C p).c ≠ 0
    · rw [if_pos h3]; exact h3
    rw [if_neg h3] at nz ⊢
    by_cases h2 : (census C p).b ≠ 0
    · rw [if_pos h2]; exact h2
    rw [if_neg h2] at nz ⊢
    by_cases h1 : (census C p).a ≠ 0
    · rw [if_pos h1]; exact h1
    rw [if_neg h1] at nz ⊢
    exact (nz rfl).elim
  obtain ⟨z,hz⟩ := card_pos.mp (Nat.pos_of_ne_zero pos)
  exact ⟨z,(mem_filter.mp hz).1,(mem_filter.mp hz).2⟩

lemma census_drop (C N : Points) (p : Fin 25 → ℕ) (hn : N ⊆ C) (up : ∀ x ∈ N, p x ≤ 6) :
    census C (fun x => p x - if x ∈ N then 2 else 0) =
      (census C p).drop (census N p) := by
  have hi (k : ℕ) (hk : 6 < k) : freq N p k = 0 := by
    refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun x hx => ?_)
    obtain ⟨h,e⟩ := mem_filter.mp hx
    exact (not_le_of_gt hk) (e ▸ up x h)
  unfold census
  rw [freq_drop C N p hn 1 (by decide), freq_drop C N p hn 2 (by decide),
    freq_drop C N p hn 3 (by decide), freq_drop C N p hn 4 (by decide),
    freq_drop C N p hn 5 (by decide), freq_drop C N p hn 6 (by decide),
    hi (5+2) (by decide), hi (6+2) (by decide), Nat.add_zero, Nat.add_zero]
  rfl

lemma possible_of_cut (D : Fin 25 → Points) (n : ℕ) (C : Points) (p : Fin 25 → ℕ) (h : ℕ)
    (up : ∀ x ∈ C, p x ≤ 6)
    (sym : ∀ x ∈ C, ∀ y ∈ C, y ∈ D x ↔ x ∈ D y)
    (loop : ∀ x ∈ C, x ∉ D x)
    (tri : ∀ x ∈ C, ∀ y ∈ C, y ∈ D x → Disjoint (D x) (D y))
    (cut : ∀ T : Points, T ⊆ C → (∑ x ∈ T, p x) ≤ h + ∑ x ∈ T, (D x ∩ T).card) :
    possible n h (census C p) = true := by
  induction n generalizing C p h with
  | zero =>
    rw [possible, decide_eq_true_eq]
    by_cases hz : (census C p).big = 0
    · omega
    obtain ⟨z,hz,e⟩ := top_exists C p hz
    rw [← e]
    exact (peel C D p h sym loop tri cut z hz).1
  | succ n ih =>
    rw [possible]
    dsimp only
    by_cases k : (census C p).big = 0
    · rw [if_pos k]
    obtain ⟨z,hz,e⟩ := top_exists C p k
    obtain ⟨le,near,step⟩ := peel C D p h sym loop tri cut z hz
    have ed : (census C p).remove (p z) = census (C.erase z) p := by
      unfold census Bag.remove
      simp only [freq_erase _ _ _ hz]
    rw [if_neg k, ← e, if_neg (not_lt_of_ge le), ed]
    let N := D z ∩ C
    have sub : N ⊆ C.erase z := by
      intro x hx
      refine mem_erase.mpr ⟨?_,(mem_inter.mp hx).2⟩
      intro eq
      subst x
      exact loop z hz (mem_inter.mp hx).1
    have upper : ∀ x ∈ N, p x ≤ 6 := fun x hx => up x (mem_inter.mp hx).2
    refine seek_intro sub p upper h near _ ?_
    rw [← census_drop _ _ p sub upper]
    have ec : C.erase z ⊆ C := erase_subset _ _
    refine ih _ _ _ (fun x hx => (Nat.sub_le _ _).trans (up x (ec hx)))
      (fun x hx y hy => sym x (ec hx) y (ec hy)) (fun x hx => loop x (ec hx))
      (fun x hx y hy => tri x (ec hx) y (ec hy)) ?_
    intro T ht
    refine le_trans (le_of_eq (sum_congr rfl fun x hx => ?_)) (step T ht)
    simp only [N, mem_inter, ec (ht hx), and_true]

def Fits (u v : Bag) : Prop :=
  u.a ≤ v.a ∧ u.b ≤ v.b ∧ u.c ≤ v.c ∧ u.d ≤ v.d ∧ u.e ≤ v.e ∧ u.f ≤ v.f

lemma census_subset (C : Points) (p : Fin 25 → ℕ) (u : Bag) (ok : Fits u (census C p)) :
    ∃ V ⊆ C, census V p = u := by
  unfold Fits at ok
  let need (k : ℕ) := if k = 1 then u.a else if k = 2 then u.b else
    if k = 3 then u.c else if k = 4 then u.d else if k = 5 then u.e else
    if k = 6 then u.f else 0
  have pick (k : ℕ) : ∃ W ⊆ C.filter (fun x => p x = k), W.card = need k := by
    apply exists_subset_card_eq
    unfold need
    split_ifs with h₁ h₂ h₃ h₄ h₅ h₆
    · rw [h₁]
      exact ok.1
    · rw [h₂]
      exact ok.2.1
    · rw [h₃]
      exact ok.2.2.1
    · rw [h₄]
      exact ok.2.2.2.1
    · rw [h₅]
      exact ok.2.2.2.2.1
    · rw [h₆]
      exact ok.2.2.2.2.2
    · exact Nat.zero_le _
  let W (k : ℕ) := Classical.choose (pick k)
  have hw (k : ℕ) : W k ⊆ C.filter (fun x => p x = k) ∧ (W k).card = need k :=
    Classical.choose_spec (pick k)
  let V := C.filter fun x => x ∈ W (p x)
  have counts (k : ℕ) : freq V p k = need k := by
    have eq : V.filter (fun x => p x = k) = W k := by
      ext x
      simp only [V, mem_filter]
      constructor
      · rintro ⟨⟨_, hx⟩, e⟩
        rwa [e] at hx
      · intro hx
        obtain ⟨hc, e⟩ := mem_filter.mp ((hw k).1 hx)
        exact ⟨⟨hc, by rwa [e]⟩, e⟩
    unfold freq
    rw [eq, (hw k).2]
  refine ⟨V, filter_subset _ _, ?_⟩
  change census V p = ⟨need 1, need 2, need 3, need 4, need 5, need 6⟩
  unfold census
  rw [counts 1, counts 2, counts 3, counts 4, counts 5, counts 6]

lemma possible_below (b : Frame) (u : Bag) (ok : Fits u (census b.C b.p)) :
    possible 3 b.g u = true := by
  obtain ⟨V, sub, e⟩ := census_subset b.C b.p u ok
  rw [← e]
  refine possible_of_cut b.D 3 V b.p b.g ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have hs := (b.rows x (sub hx)).2.2.2.1
    have hd := b.limit x
    unfold Frame.p minor Frame.s
    omega
  · intro x hx y hy
    exact ⟨fun h => (b.edge x (sub hx) y h).1, fun h => (b.edge y (sub hy) x h).1⟩
  · intro x hx h
    exact disjoint_left.mp (b.edge x (sub hx) x h).2.2 h h
  · exact fun x hx y _ h => (b.edge x (sub hx) y h).2.2
  · exact fun T ht => low_budget b T (ht.trans sub)

def attach (z : Kind) (a : ℕ) (p : Hist) : Hist :=
  if a = 0 then p else (z, a) :: p

def produce (c : Kind → ℕ) : List Kind → ℕ → List Hist
  | [], n => if n = 0 then [[]] else []
  | z :: zs, n => if n = 0 then [[]] else
      (List.range (n / c z + 1)).flatMap fun a =>
        (produce c zs (n - a * c z)).map (attach z a)

lemma attach_pop (z : Kind) (a : ℕ) (p : Hist) (f : Kind → ℤ) :
    pop (attach z a p) f = (a : ℤ) * f z + pop p f := by
  by_cases ha : a = 0
  · simp [attach, ha]
  · simp [attach, ha, pop]

lemma produce_exists (c : Kind → ℕ) (keys : List Kind) (pos : ∀ z ∈ keys, 0 < c z)
    (V : Points) (r : Fin 25 → Kind) (allowed : ∀ x ∈ V, r x ∈ keys) :
    ∃ q ∈ produce c keys (∑ x ∈ V, c (r x)), Represents V r q := by
  induction keys generalizing V with
  | nil =>
    have empty : V = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
      have h := allowed x hx
      simp at h
    refine ⟨[], by simp [produce, empty], ?_⟩
    intro f
    simp [empty, pop]
  | cons z zs ih =>
    by_cases zero : (∑ x ∈ V, c (r x)) = 0
    · have empty : V = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
        have low := pos (r x) (allowed x hx)
        have high : c (r x) ≤ ∑ y ∈ V, c (r y) :=
          single_le_sum (f := fun y => c (r y)) (fun _ _ => Nat.zero_le _) hx
        omega
      refine ⟨[], by simp [produce, empty], ?_⟩
      intro f
      simp [empty, pop]
    let Z := V.filter fun x => r x = z
    have zv : Z ⊆ V := filter_subset _ _
    have same (x) (hx : x ∈ Z) : r x = z := (mem_filter.mp hx).2
    have hz : 0 < c z := pos z (List.mem_cons.mpr (Or.inl rfl))
    have tail : ∀ y ∈ zs, 0 < c y :=
      fun y hy => pos y (List.mem_cons.mpr (Or.inr hy))
    have rest : ∀ x ∈ V \ Z, r x ∈ zs := by
      intro x hx
      obtain ⟨hv, hn⟩ := mem_sdiff.mp hx
      exact (List.mem_cons.mp (allowed x hv)).resolve_left
        (fun h => hn (mem_filter.mpr ⟨hv, h⟩))
    have weight : (∑ x ∈ Z, c (r x)) = Z.card * c z := by
      calc
        _ = ∑ _x ∈ Z, c z := sum_congr rfl fun x hx => congrArg c (same x hx)
        _ = _ := by rw [sum_const, smul_eq_mul]
    have total : (∑ x ∈ V \ Z, c (r x)) + Z.card * c z = ∑ x ∈ V, c (r x) := by
      rw [← weight, sum_sdiff zv]
    have cap : Z.card ≤ (∑ x ∈ V, c (r x)) / c z := by
      apply (Nat.le_div_iff_mul_le hz).mpr
      omega
    have diff : (∑ x ∈ V \ Z, c (r x)) = (∑ x ∈ V, c (r x)) - Z.card * c z := by
      omega
    obtain ⟨q, hq, rep⟩ := ih (V := V \ Z) tail rest
    rw [diff] at hq
    refine ⟨attach z Z.card q, ?_, ?_⟩
    · rw [produce, if_neg zero]
      exact List.mem_flatMap.mpr ⟨Z.card, List.mem_range.mpr (Nat.lt_succ_of_le cap),
        List.mem_map.mpr ⟨q, hq, rfl⟩⟩
    · intro f
      have flat : (∑ x ∈ Z, f (r x)) = (Z.card : ℤ) * f z := by
        calc
          _ = ∑ _x ∈ Z, f z := sum_congr rfl fun x hx => congrArg f (same x hx)
          _ = _ := by rw [sum_const, Int.nsmul_eq_mul]
      rw [← sum_sdiff zv, rep f, flat, attach_pop, add_comm]

/- The last move does not require enumeration of all sets of neighbors.
   Exactly the rows above the residual threshold have to be lowered.
   Each can lose two units, and their total gain is bounded. -/
def compulsory (u : Bag) (g : ℕ) : ℕ :=
  (if g < 1 then u.a else 0) + 2 * (if g < 2 then u.b else 0) +
  3 * (if g < 3 then u.c else 0) + 4 * (if g < 4 then u.d else 0) +
  5 * (if g < 5 then u.e else 0) + 6 * (if g < 6 then u.f else 0)

def quickPossible : ℕ → ℕ → Bag → Bool
  | 0, h, u => decide (u.big ≤ h)
  | n+1, h, u =>
      let k := u.big
      if k = 0 then true else if h < k then false else
      let v := u.remove k
      if n = 0 then decide (v.big ≤ h-k+2 ∧ compulsory v (h-k) ≤ h)
      else seek v h fun w => quickPossible n (h-k) (v.drop w)

lemma someLE_witness {n : ℕ} {p : ℕ → Bool} (ok : someLE n p = true) :
    ∃ i ≤ n, p i = true := by
  induction n with
  | zero =>
    rw [someLE] at ok
    exact ⟨0, le_rfl, ok⟩
  | succ n ih =>
    rw [someLE, Bool.or_eq_true] at ok
    rcases ok with yes | rest
    · exact ⟨n+1, le_rfl, yes⟩
    obtain ⟨i, hi, yes⟩ := ih rest
    exact ⟨i, by omega, yes⟩

lemma seek_witness {v : Bag} {h : ℕ} {p : Bag → Bool} (ok : seek v h p = true) :
    ∃ w : Bag, p w = true ∧ w.a + 2*w.b + 3*w.c + 4*w.d + 5*w.e + 6*w.f ≤ h ∧
      ∀ q : Bag → Bool, q w = true → seek v h q = true := by
  unfold seek at ok
  obtain ⟨f, hf, nf⟩ := someLE_witness ok
  obtain ⟨e, he, ne⟩ := someLE_witness nf
  obtain ⟨d, hd, nd⟩ := someLE_witness ne
  obtain ⟨c, hc, nc⟩ := someLE_witness nd
  obtain ⟨b, hb, nb⟩ := someLE_witness nc
  obtain ⟨a, ha, yes⟩ := someLE_witness nb
  refine ⟨⟨a,b,c,d,e,f⟩, yes, ?_, ?_⟩
  · change a + 2*b + 3*c + 4*d + 5*e + 6*f ≤ h
    replace hf := (le_min_iff.mp hf).2
    replace he := (le_min_iff.mp he).2
    replace hd := (le_min_iff.mp hd).2
    replace hc := (le_min_iff.mp hc).2
    replace hb := (le_min_iff.mp hb).2
    replace ha := (le_min_iff.mp ha).2
    omega
  · intro q good
    unfold seek
    refine someLE_intro _ hf ?_
    refine someLE_intro _ he ?_
    refine someLE_intro _ hd ?_
    refine someLE_intro _ hc ?_
    refine someLE_intro _ hb ?_
    exact someLE_intro _ ha good

lemma big_limits (u : Bag) (g : ℕ) (sm : u.big ≤ g) :
    (g < 1 → u.a = 0) ∧ (g < 2 → u.b = 0) ∧ (g < 3 → u.c = 0) ∧
    (g < 4 → u.d = 0) ∧ (g < 5 → u.e = 0) ∧ (g < 6 → u.f = 0) := by
  unfold Bag.big at sm
  split_ifs at sm <;> omega

lemma last_move {u w : Bag} {g h : ℕ}
    (cap : w.a + 2*w.b + 3*w.c + 4*w.d + 5*w.e + 6*w.f ≤ h)
    (sm : (u.drop w).big ≤ g) :
    u.big ≤ g + 2 ∧ compulsory u g ≤ h := by
  obtain ⟨a,b,c,d,e,f⟩ := big_limits _ _ sm
  dsimp only [Bag.drop] at a b c d e f
  constructor
  · unfold Bag.big
    split_ifs
    · by_contra ng
      have u6 := f (by omega)
      have w6 := d (by omega)
      omega
    · by_contra ng
      have u5 := e (by omega)
      have w5 := c (by omega)
      omega
    · by_contra ng
      have u4 := d (by omega)
      have w4 := b (by omega)
      omega
    · by_contra ng
      have u3 := c (by omega)
      have w3 := a (by omega)
      omega
    all_goals omega
  · have bound (i x y z : ℕ) (eq : g < i → x-y+z = 0) :
        (if g < i then x else 0) ≤ y := by
      by_cases lt : g < i
      · have := eq lt
        rw [if_pos lt]
        omega
      · rw [if_neg lt]
        exact Nat.zero_le _
    have a1 := bound 1 u.a w.a w.c a
    have a2 := bound 2 u.b w.b w.d b
    have a3 := bound 3 u.c w.c w.e c
    have a4 := bound 4 u.d w.d w.f d
    have a5 := bound 5 u.e w.e 0 e
    have a6 := bound 6 u.f w.f 0 f
    clear a b c d e f
    unfold compulsory
    omega

lemma possible_quick (n h : ℕ) (u : Bag) (ok : possible n h u = true) :
    quickPossible n h u = true := by
  induction n generalizing h u with
  | zero =>
    rw [possible] at ok
    rw [quickPossible]
    exact ok
  | succ n ih =>
    rw [possible] at ok
    rw [quickPossible]
    dsimp only at ok ⊢
    by_cases zero : u.big = 0
    · rw [if_pos zero]
    rw [if_neg zero] at ok ⊢
    by_cases lt : h < u.big
    · rw [if_pos lt] at ok ⊢
      exact ok
    rw [if_neg lt] at ok ⊢
    obtain ⟨w, small, cap, back⟩ := seek_witness ok
    by_cases final : n = 0
    · subst n
      rw [if_pos rfl, decide_eq_true_eq]
      rw [possible, decide_eq_true_eq] at small
      exact last_move cap small
    · rw [if_neg final]
      exact back _ (ih _ _ small)

lemma quick_below (b : Frame) (u : Bag) (ok : Fits u (census b.C b.p)) :
    quickPossible 3 b.g u = true :=
  possible_quick _ _ _ (possible_below b u ok)

def cardOf (q : Hist) (f : Kind → ℕ) : ℕ := (q.map fun t => t.2 * f t.1).sum
def mass (q : Hist) := cardOf q fun _ => 1
def hits (q : Hist) := cardOf q fun t => t.2
def charge (q : Hist) := cardOf q fun t => t.2 * star t.1 t.2
def halves (q : Hist) := cardOf q fun t => t.2 * (star t.1 t.2 / 2)
def pick (q : Hist) (k : ℕ) := cardOf q fun t => if minor t.1 t.2 = k then 1 else 0

def shape (q : Hist) (x y z : ℕ) : Bag :=
  ⟨pick q 1, pick q 2+z, pick q 3, pick q 4+y, pick q 5, pick q 6+x⟩

def typesSmall : List Kind :=
  [(2,1),(3,1),(3,2),(4,1),(4,2),(4,3),(5,1),(5,2),(5,3),(5,4),
   (6,1),(6,2),(6,3),(6,4),(6,5),(7,1),(7,2),(7,3),(7,4),(7,5),(7,6)]
def typesTall : List Kind := [(8,5),(8,6),(8,7),(8,8)]
def weak (m B : ℕ) := produce (fun t => 8-t.1) typesSmall (200-2*m-B)

def halfCap (g B t : ℕ) :=
  (8+t-B)*((g+8)/2) + (B-2*t)*((g+7)/2) + t*((g+6)/2)
def available (g B t : ℕ) (q : Hist) :=
  min (8*g + 64 - B - charge q) (2 * (halfCap g B t - halves q))

def permits (B t : ℕ) (q : Hist) : Bool :=
  decide ((8+t-B)*B ≤ cardOf q (fun k => (8-k.1)*k.2)) &&
    (B != 2 || t != 0 || q.all (fun k => decide (7 ≤ k.1.1)))

/- Stop scanning a count as soon as the partial set of positive
   gains is already impossible. -/
def scan : ℕ → ℕ → (ℕ → Bool) → (ℕ → List Hist) → List Hist
  | 0, _, _, _ => []
  | n+1, i, p, f => if p i then f i ++ scan n (i+1) p f else []

def tailList (n v f x y z : ℕ) : List Hist :=
  let r := n-x-y-z
  let h := v+3*x+2*y+z-4*n
  if 4*n ≤ v+3*x+2*y+z ∧ h ≤ 4*r then
    ((produce (fun t => t.2-4) typesTall h).filter fun a =>
      decide (mass a ≤ r ∧ 8*x+12*(y+z)+8*(r-mass a) ≤ f)).map fun a =>
      attach (8,1) x (attach (8,2) y (attach (8,3) z (attach (8,4) (r-mass a) a)))
  else []

def loZ (n v f x y : ℕ) :=
  max (4*n-(v+3*x+2*y)) ((40*n+3-(f+8*v+24*x+12*y))/4)
def hiZ (n f x y : ℕ) := min (n-x-y) ((f - (8*x+12*y))/12)

def fromSmall (g B t : ℕ) (q : Hist) : List Hist :=
  let n := 16-mass q
  let v := 56-B-hits q
  let f := available g B t q
  if permits B t q then
    scan (n+1) 0 (fun x => quickPossible 3 g (shape q x 0 0)) fun x =>
    scan (n-x+1) 0 (fun y => quickPossible 3 g (shape q x y 0)) fun y =>
    let low := loZ n v f x y
    scan (hiZ n f x y + 1 - low) low (fun z => quickPossible 3 g (shape q x y z)) fun z =>
      (tailList n v f x y z).map (fun p => q ++ p)
  else []

lemma scan_mem (n i j : ℕ) (p : ℕ → Bool) (f : ℕ → List Hist) (q : Hist)
    (lo : i ≤ j) (hi : j < i + n) (tested : ∀ a, i ≤ a → a ≤ j → p a = true)
    (mem : q ∈ f j) : q ∈ scan n i p f := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [scan, if_pos (tested i le_rfl lo)]
    apply List.mem_append.mpr
    by_cases eq : i = j
    · subst i
      exact Or.inl mem
    · refine Or.inr (ih (i := i + 1) (by omega) (by omega) ?_)
      exact fun a ha hj => tested a (by omega) hj

lemma tails (n v f x y z u : ℕ) (a : Hist)
    (size : n = x + y + z + u + mass a)
    (hit : v = x + 2 * y + 3 * z + 4 * u + hits a)
    (cap : 8 * x + 12 * (y + z) + 8 * u ≤ f)
    (small : 5 * mass a ≤ hits a) (big : hits a ≤ 8 * mass a)
    (mem : a ∈ produce (fun t => t.2 - 4) typesTall (hits a - 4 * mass a)) :
    loZ n v f x y ≤ z ∧ z ≤ hiZ n f x y ∧
      attach (8, 1) x (attach (8, 2) y (attach (8, 3) z (attach (8, 4) u a))) ∈
        tailList n v f x y z := by
  have lower : 4 * n ≤ v + 3 * x + 2 * y + z := by omega
  have cost : 40 * n ≤ f + 8 * v + 24 * x + 12 * y + 4 * z := by omega
  refine ⟨?_, ?_, ?_⟩
  · unfold loZ
    exact max_le (by omega) (by omega)
  · unfold hiZ
    exact le_min (by omega) (by omega)
  · have rem : n - x - y - z = u + mass a := by omega
    have height : v + 3 * x + 2 * y + z - 4 * n = hits a - 4 * mass a := by omega
    have valid : 4 * n ≤ v + 3 * x + 2 * y + z ∧
        v + 3 * x + 2 * y + z - 4 * n ≤ 4 * (n - x - y - z) := by
      rw [height, rem]
      exact ⟨lower, by omega⟩
    have count : n - x - y - z - mass a = u := by rw [rem, Nat.add_sub_cancel]
    simp only [tailList, if_pos valid]
    refine List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [height]
      exact mem
    · rw [decide_eq_true_eq, count]
      exact ⟨by omega, cap⟩
    · rw [count]

def Frame.small (b : Frame) := b.C.filter (fun x => b.d x < 8)
def Frame.tall (b : Frame) := b.C.filter (fun x => b.d x = 8 ∧ 5 ≤ b.s x)
def Frame.num (b : Frame) (i : ℕ) := (b.C.filter (fun x => b.d x = 8 ∧ b.s x = i)).card

lemma split_frame (b : Frame) {R : Type} [AddCommMonoid R] (f : Kind → R) :
    (∑ x ∈ b.C, f (b.key x)) =
      (∑ x ∈ b.small, f (b.key x)) +
        (b.num 1 • f (8,1) + (b.num 2 • f (8,2) + (b.num 3 • f (8,3) +
          (b.num 4 • f (8,4) + ∑ x ∈ b.tall, f (b.key x))))) := by
  simp only [Frame.small, Frame.tall, Frame.num, ← sum_const, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  have hi := b.limit x
  have lo : 1 ≤ b.s x := (b.rows x hx).2.2.2.1
  by_cases sm : b.d x < 8
  · have ne : b.d x ≠ 8 := by omega
    simp [sm, ne]
  have e : b.d x = 8 := by omega
  rcases (show b.s x = 1 ∨ b.s x = 2 ∨ b.s x = 3 ∨ b.s x = 4 ∨ 5 ≤ b.s x by omega)
    with t | t | t | t | t
  · simp [Frame.key, e, t]
  · simp [Frame.key, e, t]
  · simp [Frame.key, e, t]
  · simp [Frame.key, e, t]
  · have ne (i : ℕ) (h : i < 5) : b.s x ≠ i := by omega
    simp [e, t, ne 1 (by decide), ne 2 (by decide), ne 3 (by decide), ne 4 (by decide)]

lemma rep_card (C : Points) (r : Fin 25 → Kind) (q : Hist) (rep : Represents C r q)
    (f : Kind → ℕ) : (∑ x ∈ C, f (r x)) = cardOf q f := by
  have cast : pop q (fun k => f k) = (cardOf q f : ℤ) := by
    clear rep
    induction q with
    | nil => simp [pop, cardOf]
    | cons h q ih =>
      simp only [pop, cardOf, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul] at ih ⊢
      rw [ih]
  have h := rep (fun k => f k)
  rw [cast, ← Nat.cast_sum] at h
  exact Int.ofNat_inj.mp h

lemma rep_mass (C : Points) (r : Fin 25 → Kind) (q : Hist) (rep : Represents C r q) :
    C.card = mass q := by
  simpa only [sum_const, smul_eq_mul, mul_one, mass] using rep_card C r q rep (fun _ => 1)

def fill (b : Frame) (q a : Hist) :=
  q ++ attach (8,1) (b.num 1) (attach (8,2) (b.num 2)
    (attach (8,3) (b.num 3) (attach (8,4) (b.num 4) a)))

lemma rep_fill (b : Frame) (q a : Hist) (w : Represents b.small b.key q)
    (t : Represents b.tall b.key a) : Represents b.C b.key (fill b q a) := by
  intro f
  have cat (u v : Hist) : pop (u ++ v) f = pop u f + pop v f := by
    simp [pop]
  rw [split_frame, w, t, fill, cat, attach_pop, attach_pop, attach_pop, attach_pop]
  simp only [nsmul_eq_mul]

lemma small_sum (b : Frame) (f : Kind → ℕ) (zero : ∀ i, f (8,i) = 0) :
    (∑ x ∈ b.small, f (b.key x)) = ∑ x ∈ b.C, f (b.key x) := by
  apply sum_subset (filter_subset _ _)
  intro x hx hn
  have hi := b.limit x
  have h : b.d x = 8 := by
    have low : ¬b.d x < 8 := fun lt => hn (mem_filter.mpr ⟨hx,lt⟩)
    omega
  rw [Frame.key, h, zero]

lemma small_exists (b : Frame) : ∃ q ∈ weak b.m b.B, Represents b.small b.key q := by
  let c : Kind → ℕ := fun t => 8-t.1
  have pos : ∀ z ∈ typesSmall, 0 < c z := by
    unfold c
    decide
  have test : ∀ d s : Fin 9, d.val < 8 → 1 ≤ s.val → s.val < d.val →
      (d.val,s.val) ∈ typesSmall := by decide
  have keys : ∀ x ∈ b.small, b.key x ∈ typesSmall := by
    intro x h
    obtain ⟨hx, lt⟩ := mem_filter.mp h
    obtain ⟨_, _, eq, lo, imp⟩ := b.rows x hx
    exact test ⟨b.d x, by omega⟩ ⟨b.s x, by unfold Frame.s; omega⟩ lt lo
      (by dsimp only [Frame.s]; omega)
  have weight : (∑ x ∈ b.small, c (b.key x)) = 200-2*b.m-b.B := by
    rw [small_sum b c (fun _ => rfl)]
    change (∑ x ∈ b.C, (8 - b.d x)) = _
    have := b.defC
    omega
  obtain ⟨q, hq, r⟩ := produce_exists c typesSmall pos b.small b.key keys
  rw [weight] at hq
  exact ⟨q, hq, r⟩

lemma tall_exists (b : Frame) : ∃ a : Hist, Represents b.tall b.key a ∧
    5 * mass a ≤ hits a ∧ hits a ≤ 8 * mass a ∧
    a ∈ produce (fun t => t.2 - 4) typesTall (hits a - 4 * mass a) := by
  let c : Kind → ℕ := fun t => t.2 - 4
  have pos : ∀ z ∈ typesTall, 0 < c z := by
    unfold c
    decide
  have up : ∀ x ∈ b.tall, b.s x ≤ 8 := by
    intro x h
    have hx := (mem_filter.mp h).1
    exact (card_le_card (b.rows x hx).1).trans b.na.le
  have low : ∀ x ∈ b.tall, 5 ≤ b.s x := fun _ h => (mem_filter.mp h).2.2
  have keys : ∀ x ∈ b.tall, b.key x ∈ typesTall := by
    intro x h
    have l := low x h
    have u := up x h
    rw [Frame.key, (mem_filter.mp h).2.1]
    simp only [typesTall, List.mem_cons, Prod.mk.injEq, true_and, List.not_mem_nil, or_false]
    omega
  obtain ⟨a, prod, r⟩ := produce_exists c typesTall pos b.tall b.key keys
  have hn := rep_mass _ _ _ r
  have hs : (∑ x ∈ b.tall, b.s x) = hits a := rep_card _ _ _ r Prod.snd
  have size (i : ℕ) : (∑ _x ∈ b.tall, i) = i * mass a := by
    rw [sum_const, smul_eq_mul, hn, mul_comm]
  refine ⟨a, r, ?_, ?_, ?_⟩
  · rw [← size, ← hs]
    exact sum_le_sum low
  · rw [← size, ← hs]
    exact sum_le_sum up
  · have eq : (∑ x ∈ b.tall, c (b.key x)) + 4*mass a = hits a := by
      rw [← size, ← hs, ← sum_add_distrib]
      refine sum_congr rfl fun x hx => Nat.sub_add_cancel ?_
      exact (show 4 ≤ 5 by decide).trans (low x hx)
    have h : hits a - 4*mass a = ∑ x ∈ b.tall, c (b.key x) := by omega
    rw [h]
    exact prod

lemma collect (b : Frame) (q : Hist) (r : Represents b.small b.key q) (f : Kind → ℕ) :
    (∑ x ∈ b.C, f (b.key x)) =
      cardOf q f + (b.num 1 * f (8,1) + (b.num 2 * f (8,2) + (b.num 3 * f (8,3) +
          (b.num 4 * f (8,4) + ∑ x ∈ b.tall, f (b.key x))))) := by
  rw [split_frame, rep_card _ _ _ r]
  simp only [smul_eq_mul]

lemma volume (b : Frame) (q a : Hist) (r : Represents b.small b.key q)
    (t : Represents b.tall b.key a) :
    16 - mass q = b.num 1 + b.num 2 + b.num 3 + b.num 4 + mass a ∧
    56 - b.B - hits q = b.num 1 + 2 * b.num 2 + 3 * b.num 3 + 4 * b.num 4 + hits a := by
  constructor
  · have h := collect b q r (fun _ => 1)
    rw [rep_card _ _ _ t (fun _ => 1)] at h
    simp only [sum_const, smul_eq_mul, mul_one, b.nc] at h
    unfold mass
    omega
  · have h := collect b q r (fun k => k.2)
    rw [rep_card _ _ _ t (fun k => k.2)] at h
    have e : (∑ x ∈ b.C, (b.key x).2) + b.B = 56 := (col_counts b).1
    unfold hits
    rw [h] at e
    dsimp only at e
    omega

lemma fee (b : Frame) (q : Hist) (r : Represents b.small b.key q) :
    8 * b.num 1 + 12 * (b.num 2 + b.num 3) + 8 * b.num 4 ≤
      available b.g b.B b.two q := by
  obtain ⟨_, full, half, _⟩ := col_counts b
  have cap : (∑ a ∈ b.A, (b.g + b.d a) / 2) = halfCap b.g b.B b.two := by
    obtain ⟨h₈, h₇, _⟩ := tier_numbers b
    rw [tier_expansion b (fun d => (b.g + d) / 2), h₈, h₇]
    simp only [halfCap, smul_eq_mul, Frame.two]
  rw [cap] at half
  unfold available
  apply le_min
  · have h := collect b q r (fun k => k.2 * star k.1 k.2)
    change (∑ x ∈ b.C, b.s x * b.f x) = charge q +
      (b.num 1 * 8 + (b.num 2 * 12 + (b.num 3 * 12 + (b.num 4 * 8 +
        ∑ x ∈ b.tall, b.s x * b.f x)))) at h
    omega
  · have h := collect b q r (fun k => k.2 * (star k.1 k.2 / 2))
    change (∑ x ∈ b.C, b.s x * (b.f x / 2)) = halves q +
      (b.num 1 * 4 + (b.num 2 * 6 + (b.num 3 * 6 + (b.num 4 * 4 +
        ∑ x ∈ b.tall, b.s x * (b.f x / 2))))) at h
    omega

lemma no_empty (c : Kind → ℕ) (keys : List Kind) (n : ℕ) (q : Hist)
    (h : q ∈ produce c keys n) : ∀ t ∈ q, 0 < t.2 := by
  induction keys generalizing n q with
  | nil =>
    simp only [produce] at h
    split at h <;> simp_all
  | cons k ks ih =>
    rw [produce] at h
    split at h
    · simp_all
    obtain ⟨a, _, hmap⟩ := List.mem_flatMap.mp h
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmap
    have rest := ih _ _ hp
    unfold attach
    split
    · exact rest
    intro t ht
    rcases List.mem_cons.mp ht with eq | ht
    · subst t
      dsimp only
      omega
    exact rest t ht

lemma permission (b : Frame) (q : Hist) (hq : q ∈ weak b.m b.B)
    (rep : Represents b.small b.key q) : permits b.B b.two q = true := by
  simp only [permits, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rw [← rep_card _ _ _ rep, small_sum b (fun k => (8-k.1)*k.2) (fun i => by simp)]
    have cap := (col_counts b).2.2.2
    rw [(tier_numbers b).1] at cap
    simpa only [Frame.key, mul_comm (8 - _)] using cap
  · by_cases eq : b.B = 2
    · by_cases z : b.two = 0
      · have zero : cardOf q (fun k => if 7 ≤ k.1 then 0 else 1) = 0 := by
          rw [← rep_card _ _ _ rep]
          refine sum_eq_zero fun x hx => if_pos ?_
          exact tier_rule b eq z x (mem_filter.mp hx).1
        have h : ∀ t ∈ q, 0 < t.2 := no_empty _ _ _ _ hq
        have valid : ∀ t ∈ q, 7 ≤ t.1.1 := by
          clear rep hq
          unfold cardOf at zero
          induction q with
          | nil => simp
          | cons a q ih =>
            simp only [List.map_cons, List.sum_cons] at zero
            have pos := h a List.mem_cons_self
            have ha : 7 ≤ a.1.1 := by
              by_contra hn
              rw [if_neg hn, mul_one] at zero
              omega
            intro t ht
            rcases List.mem_cons.mp ht with rfl | ht
            · exact ha
            have hz := Nat.eq_zero_of_add_eq_zero_left zero
            exact ih hz (fun u hu => h u (List.mem_cons_of_mem _ hu)) t ht
        simp [List.all_eq_true, eq, z]
        exact fun i j n hmem => valid ((i,j),n) hmem
      simp [z]
    simp [eq]

lemma shape_census (b : Frame) (q : Hist) (r : Represents b.small b.key q) :
    census b.C b.p = shape q (b.num 1) (b.num 2) (b.num 3) := by
  have count (k : ℕ) (hk : k ≠ 0) : freq b.C b.p k =
      pick q k + ((b.num 1 * (if 6 = k then 1 else 0)) + ((b.num 2 * (if 4 = k then 1 else 0)) +
         (b.num 3 * (if 2 = k then 1 else 0)))) := by
    have e := collect b q r (fun t => if minor t.1 t.2 = k then 1 else 0)
    have z : (∑ x ∈ b.tall, if minor (b.key x).1 (b.key x).2 = k then 1 else 0) = 0 := by
      refine sum_eq_zero fun x hx => if_neg ?_
      obtain ⟨eq, lo⟩ := (mem_filter.mp hx).2
      simp only [minor, eq]
      omega
    rw [z] at e
    unfold freq pick
    rw [card_filter]
    have last : minor 8 4 ≠ k := Ne.symm hk
    rw [if_neg last, mul_zero, add_zero, add_zero] at e
    exact e
  unfold census shape
  rw [count 1 (by decide), count 2 (by decide), count 3 (by decide),
      count 4 (by decide), count 5 (by decide), count 6 (by decide)]
  norm_num

lemma row_test (b : Frame) (q : Hist) (r : Represents b.small b.key q)
    (x y z : ℕ) (hx : x ≤ b.num 1) (hy : y ≤ b.num 2) (hz : z ≤ b.num 3) :
    quickPossible 3 b.g (shape q x y z) = true := by
  apply quick_below b
  rw [shape_census b q r]
  simp only [Fits, shape]
  omega

lemma enumerate (b : Frame) : ∃ q ∈ weak b.m b.B, ∃ p ∈ fromSmall b.g b.B b.two q,
    Represents b.C b.key p := by
  obtain ⟨q, hq, r⟩ := small_exists b
  obtain ⟨a, s, lo, hi, ha⟩ := tall_exists b
  obtain ⟨hn, hv⟩ := volume b q a r s
  obtain ⟨l, h, mem⟩ := tails _ _ _ _ _ _ _ _ hn hv (fee b q r) lo hi ha
  refine ⟨q, hq, fill b q a, ?_, rep_fill b q a r s⟩
  simp only [fromSmall, if_pos (permission b q hq r)]
  refine scan_mem _ _ (b.num 1) _ _ _ (Nat.zero_le _) (by omega)
    (fun x _ hx => row_test b q r _ _ _ hx (Nat.zero_le _) (Nat.zero_le _)) ?_
  refine scan_mem _ _ (b.num 2) _ _ _ (Nat.zero_le _) (by omega)
    (fun y _ hy => row_test b q r _ _ _ le_rfl hy (Nat.zero_le _)) ?_
  refine scan_mem _ _ (b.num 3) _ _ _ l (by omega)
    (fun z _ hz => row_test b q r _ _ _ le_rfl le_rfl hz) ?_
  exact List.mem_map.mpr ⟨_, mem, rfl⟩

def scaled (x : ℕ) (u : ℤ) := if x = 0 then (0 : ℤ) else (x : ℤ)*u
def speedy (w : Mix) (k i : ℕ) (u : Kind) : ℤ :=
  scaled w.one (price 1 k i u) + scaled w.two (price 2 k i u) + scaled w.three (price 3 k i u)
def quickSide (w : Factor) (r t : Kind) (i e : ℕ) : ℤ :=
  w.degree * e + w.inc * i + (w.gain : ℤ) * (e * minor t.1 t.2 : ℕ) +
  speedy w.inside r.2 i t +
  speedy w.outside (8-r.2) (t.2-i) t

def fastCost (w : Plan) (r t : Kind) (i e : ℕ) : ℤ :=
  quickSide (w.row r) r t i e + quickSide (w.row t) t r i e - (w.col.getD neutral).L r t * i

def fastMin (w : Plan) (r t : Kind) : ℤ :=
  let lo := r.2 + t.2 - 8
  let hi := min r.2 t.2
  least (hi-lo) fun k =>
    let i := k+lo
    if i = 0 then min (fastCost w r t 0 0) (fastCost w r t 0 1) else fastCost w r t i 0

def fastLower (B t : ℕ) (w : Plan) (q : Hist) : ℤ :=
  twinsum q (fastMin w) + (income B t (w.col.getD neutral) +
    2 * pop q (fun k => k.2 * (w.col.getD neutral).u k))

def fastTest (g B t : ℕ) (q : Hist) (w : Plan) : Bool :=
  checkCols g B t q w.col && decide (upperSum g B w q < fastLower B t w q)

lemma scaled_eq (x : ℕ) (u : ℤ) : scaled x u = (x : ℤ)*u := by
  by_cases e : x = 0 <;> simp [scaled, e]

lemma fast_eq (g B t : ℕ) (q : Hist) (w : Plan) :
    fastTest g B t q w = verifies g B t q w := by
  have eq : fastMin w = floorCost w := by
    funext r s
    simp only [fastMin, floorCost, fastCost, cost, quickSide, side, speedy, combined, scaled_eq]
  rw [fastTest, verifies, fastLower, eq, lowerSum]

def Good (g B t : ℕ) (qs : List Hist) : Prop :=
  ∀ q ∈ qs, ∀ p ∈ fromSmall g B t q, ∃ w, verifies g B t p w = true

def tested (g B t : ℕ) : List Hist → List ℕ → Bool
  | [], [] => true
  | q :: qs, w :: ws => fastTest g B t q (decode q w) && tested g B t qs ws
  | _, _ => false

lemma tested_sound (g B t : ℕ) (qs : List Hist) (ws : List ℕ)
    (ok : tested g B t qs ws = true) : ∀ q ∈ qs, ∃ w, verifies g B t q w = true := by
  induction qs generalizing ws with
  | nil => simp
  | cons q qs ih =>
    cases ws with
    | nil => simp [tested] at ok
    | cons w ws =>
      rw [tested, Bool.and_eq_true, fast_eq] at ok
      intro p hp
      rcases List.mem_cons.mp hp with rfl | h
      · exact ⟨_, ok.1⟩
      exact ih ws ok.2 p h

lemma good_of_test (g B t : ℕ) (qs : List Hist) (ws : List ℕ)
    (ok : tested g B t (qs.flatMap (fromSmall g B t)) ws = true) : Good g B t qs := by
  intro q hq p hp
  exact tested_sound _ _ _ _ _ ok _ (List.mem_flatMap.mpr ⟨q,hq,hp⟩)

lemma good_add {g B t : ℕ} {u v : List Hist} (one : Good g B t u) (two : Good g B t v) :
    Good g B t (u ++ v) := by
  intro q h
  rcases List.mem_append.mp h with l | r
  · exact one q l
  exact two q r

lemma no_frame
    (h0 : Good 9 0 0 (weak 99 0))
    (h1 : Good 9 1 0 (weak 98 1))
    (h2 : Good 8 0 0 (weak 98 0))
    (h3 : Good 9 2 1 (weak 97 2))
    (h4 : Good 9 2 0 (weak 97 2))
    (h5 : Good 8 1 0 (weak 97 1))
    (h6 : Good 7 0 0 (weak 97 0))
    (b : Frame) : False := by
  have cap := (tier_numbers b).2.2
  have lo := b.lo
  have hi := b.hi
  have cases' :
      (b.m = 99 ∧ b.B = 0 ∧ b.two = 0) ∨
      (b.m = 98 ∧ b.B = 1 ∧ b.two = 0) ∨
      (b.m = 98 ∧ b.B = 0 ∧ b.two = 0) ∨
      (b.m = 97 ∧ b.B = 2 ∧ b.two = 1) ∨
      (b.m = 97 ∧ b.B = 2 ∧ b.two = 0) ∨
      (b.m = 97 ∧ b.B = 1 ∧ b.two = 0) ∨
      (b.m = 97 ∧ b.B = 0 ∧ b.two = 0) := by omega
  have ok : Good b.g b.B b.two (weak b.m b.B) := by
    unfold Frame.g
    rcases cases' with ⟨a,c,d⟩ | ⟨a,c,d⟩ | ⟨a,c,d⟩ | ⟨a,c,d⟩ | ⟨a,c,d⟩ | ⟨a,c,d⟩ | ⟨a,c,d⟩
    · rw [a,c,d]
      exact h0
    · rw [a,c,d]
      exact h1
    · rw [a,c,d]
      exact h2
    · rw [a,c,d]
      exact h3
    · rw [a,c,d]
      exact h4
    · rw [a,c,d]
      exact h5
    · rw [a,c,d]
      exact h6
  obtain ⟨q, hq, p, hp, rep⟩ := enumerate b
  obtain ⟨w, hw⟩ := ok q hq p hp
  exact clash b p rep w hw

lemma solve (impossible : ∀ _b : Frame, False) : OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro G _ A tf sat lo hi _ ind _ deg size _ _ _
  by_contra fail
  have bad : ∀ S : Finset (Fin 25),
      (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ G.edgeFinset.card := by
    intro S
    by_contra h
    obtain ⟨T, dis, small, win⟩ := transfer_cut G A S ind (by omega)
    exact fail ⟨T, dis, by omega, win⟩
  obtain ⟨b⟩ := make_frame G tf sat lo hi deg bad
  exact impossible b

/- The seven lists correspond to (m, B, t) equal to
   (99,0,0), (98,1,0), (98,0,0), (97,2,1), (97,2,0), (97,1,0)
   and (97,0,0), where t counts degree-six columns.
   Each block first encodes its small rows. The following words
   supply one certificate per completion, in order. -/
/- The low three decimal digits give degree, support size and multiplicity.
   The equality with weak is checked independently in each tier. -/
def weakDigits : ℕ → ℕ → Hist
  | 0, _ => []
  | n+1, w => if w = 0 then [] else
      ((w / 100 % 10, w / 10 % 10), w % 10) :: weakDigits n (w / 1000)

def w0 : List Hist :=
  List.map (weakDigits 6)
    [762,761751,752,761741,751741,742,761731,751731]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk0 : Good 9 0 0 w0 :=
  good_of_test 9 0 0 w0
    [11418077160992783832174520963860649417929392148,11418076480428049990297594037111434554392969236,
     6321548758899269762157393737007285787781443486761353240,
     40711692223419265206120399271169592097909934712581521044744755973317361664041,
     6321548758899269762157393737007285787781443486761353240,98308]
    (by decide +kernel)

def w1 : List Hist :=
  List.map (weakDigits 6)
    [741731]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk1 : Good 9 0 0 w1 :=
  good_of_test 9 0 0 w1
    [16455046050105516544753480935961620561164197733692179218004607004,
     43422034788822202474288528038066753705550282821315511653704413582200058183708,
     12260066266666314697345320924219555429690533978763690004,1330059574578665591391188897583071248,
     12260066266666314697345320924220188226799238511222325268,
     29400353355876315570947931812597347841620036749087813809439548791812888985624,6291460]
    (by decide +kernel)

def w2 : List Hist :=
  List.map (weakDigits 6)
    [732]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk2 : Good 9 0 0 w2 :=
  good_of_test 9 0 0 w2
    [12367929475092538825207422526475117032535506371500884830111680107774148640,
     19435317747524378654359123933138572917168997608707379075069891940513021984,
     9873027644966829061772857709111897175735275450907545494570172444,11418076480428049990297594037111434554392969236,
     16455046075008569083824174884284759752356721967496689954016690204,94284393627491209059156116547332870388431221612036121,
     13164036859796137130190280189403535085652210210985455744838893596,12259970441256226419198906670899566590743577328207609880,
     98308,12260066266666314697345320924219555429691123316996177940,98308]
    (by decide +kernel)

def w3 : List Hist :=
  List.map (weakDigits 6)
    [761721,751721]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk3 : Good 9 0 0 w3 :=
  good_of_test 9 0 0 w3
    []
    (by decide +kernel)

def w4 : List Hist :=
  List.map (weakDigits 6)
    [741721]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk4 : Good 9 0 0 w4 :=
  good_of_test 9 0 0 w4
    [10633912384908692902231210877291339796,842498754306592622952622946206991652415289793068604884403870580760,
     842498753521954906029287850727517974514331491055810453845866266648,
     12260066266666314697345320924219555429690533978763690004,
     842498753521954906029287850727517974514331491055810453845866266648,22314696775574381618537716631553064002650128,
     434413522872668041387963272080664277955950338740995536310790783000,22314696775574381618537716631553064002650128,
     3481262661195006308221822711205430909283340583486481191460620293529891022704834505932832,6291460,
     374378487778314924480636876074358170234285501448208]
    (by decide +kernel)

def w5 : List Hist :=
  List.map (weakDigits 6)
    [731721]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk5 : Good 9 0 0 w5 :=
  good_of_test 9 0 0 w5
    [3481262661429304363787954700382812824261857522033313426673546203085191201780627896991776,
     11712956864007839052136503945336724311447892092861922344219441204506945895069867024684154920,
     187966859183051011466902476948705819354825173059370573843510165299018684665780602104175756872908836,
     1018076699851098432384600077960663510517477268215558364289095484196367528215404736974267762987435375489555559070683762423825411751086271271012227139368295570502030570539949393753368977319636053709373817208708543586800027324089045615154,
     72370057980247006346016270072000130547291320090790971738568165450287101149212,
     8030875698866505853312471112693937283517361162765713218627484227141275400791967098558129025180664813158097253904721689493104917495610568003078867963557799598911708938178945450046694358167833954609,
     842498753521954906029287850727517974534680130451563892114520621080,
     2983939424081420873670877962749717675926953242768474169249130760582031223387719789117472,
     342193132164879280030673830080921206796,
     3868339126768433565230608664711788160692724033263404506686101676954276499408621580757926455277571407479770932464542229230147396580445045274107527361708014763974260338720805]
    (by decide +kernel)

def w6 : List Hist :=
  List.map (weakDigits 6)
    [722]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk6 : Good 9 0 0 w6 :=
  good_of_test 9 0 0 w6
    [3741444300000129384160000185138783436096719582363676,40922045849971496505529406521313909935230413832228,
     12259970429838244877551227622433278834991116150161621016,9873027644966829061772857709111897175735275450907545494574366748,
     356837444354009040649331245457931166711545872,
     1278668261083916653997217115817545200075251289222529407890737502215807610679218153224254354985356718562972893209084615200707959264203459111327464161325,
     1330100139397872894732036792085643280,9873027644966829061772857709111897175735275450907545494574366748,
     678869782864844416102570593940001458812588391007459086710674618759156694487214721842799142251368101599212906083959575276055207254743318558,
     618808011008563037368659579942556048131113709633752835561710554165975553929895907391014389308422119373568527503805142205726754,
     79280146324507766648056315920,1330100139397872894732036792085643280,
     22765651080792504505837843498418712474753160255710803666374382501931676798649263897,4979565450992657570614738956,
     1330100139397872894732036792085643280,1330100139397872894732036792085643280,
     409971275391933513154767766044151959504143852076243538794324914827934614110297694469009926051884730555741035834723484264562722,
     4979565450992657570614738956,1305363205585019226191230125735948,22315377340308223495464643380767927539073040]
    (by decide +kernel)

def w7 : List Hist :=
  List.map (weakDigits 6)
    [761711,751711,741711]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk7 : Good 9 0 0 w7 :=
  good_of_test 9 0 0 w7
    [11418076480428049990297594037111434554393567252,12367929476757326639059736451936589760200950827713887131670653485283475488,
     12260065535915496031893861822377139071549024150798245908,
     3481262661429304363787954700382812824261857522033313426673546203065914354223592979234848,
     22314696775574381618537716631553064002650128,12260066266666314697345320924219555429690533978764517396,
     1330059574578665591391188897583071248,6291460,22314696775574381618537716631553064002650128,6291460]
    (by decide +kernel)

def w8 : List Hist :=
  List.map (weakDigits 6)
    [731711]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk8 : Good 9 0 0 w8 :=
  good_of_test 9 0 0 w8
    [16455046049913954602145244828666827182770411467243319781271830556,12259970441256226419198906670899566590664764334730919960,
     274877906948,178406050563443952985091988757459083138973720,12260066266666314697345320924219555429690533978764517396,
     3481262661428399738090788167606066175941477147753209754918345887378077132566300104523808,
     13575547163268402199747370485833901680456366085721874570365894676,
     11416035532174446909810171593178970308599090636042486209472842144747612008971330096280544213034574921947791708827879967888155273476489753615078057096460213719543609698297224330705385476135723871603155901387195458096595920760912650755064181598331863680464362912083708059243913271737833511825470,
     1305363205585019226191230125735948,12260066266666314697345320924219555429690533978764517396,
     29852666258379475293622535562121565155711133973957231976390228084184242454552,
     209265478190652751770858090375936200082852126101181028311107147067675338790656563077094564940222010144526461354475336363721553385278847938082818288921860674335615604398424588326,
     1330059574578665591391188897583140880,1330181269036287501413732581090856976,6291460,1305363205585019226191230125735948,
     274884199940,
     32286001548609589849578917244239831620396885158876769233197268684339252895715037251476811690761098448738086950312228364944689688566358065081001111041148715042,
     1305363205585019227457867520952332]
    (by decide +kernel)

def w9 : List Hist :=
  List.map (weakDigits 6)
    [721711]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk9 : Good 9 0 0 w9 :=
  good_of_test 9 0 0 w9
    [12259970452674207960846585719365854350874663244037013528,13164036859987699072798516296698328464046001090705600677300764700,
     22315377340308223495464643380767927539142672,
     109835262111917746730102212429200315143435436187532903100192540112992026565070757099931697638724809335197230498926873281324161680002667286832831422645445223144085832774044614694,
     1330059574578665591391188897583140880,22315377340308223495464643380767927539073040,6291460,
     1305363205585019226191230125735948]
    (by decide +kernel)

def w10 : List Hist :=
  List.map (weakDigits 6)
    [712,651,641,631,621,611]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk10 : Good 9 0 0 w10 :=
  good_of_test 9 0 0 w10
    [18995534709902410776588,79280146324507766648056385552,1540,6044629098073145873549324]
    (by decide +kernel)

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma tier0 : Good 9 0 0 (weak 99 0) := by
  rw [show weak 99 0 =
    w0 ++ (w1 ++ (w2 ++ (w3 ++ (w4 ++ (w5 ++ (w6 ++ (w7 ++ (w8 ++ (w9 ++ (w10))))))))))
    from by decide +kernel]
  exact good_add chk0 (good_add chk1 (good_add chk2 (good_add chk3 (good_add chk4 (good_add chk5 (good_add chk6 (good_add chk7
      (good_add chk8 (good_add chk9 (chk10))))))))))

def w11 : List Hist :=
  List.map (weakDigits 6)
    [763,762751,761752,753,762741,761751741,752741,761742,751742,743,762731,761751731,752731,761741731,751741731,742731,761732,
     751732,741732]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk11 : Good 9 1 0 w11 :=
  good_of_test 9 1 0 w11
    [3481262661428399738090788167606066175941477147753209754918345886159356091848535298998304,
     1937012929631379616164093122916513309647602096215759465524333913151023924557702557685188848726024842777455435948749948309785945009233617441950727029342818600189995035827126337273894,
     1330181269036287501413732581090787344,
     19540461424325745967665049765344374899908406438496881032778759587773298503494666410782884839124090722161092722717,
     180228945488365529215672450584939304148247943359478613630408984346908467636490022597513193197552897401640912764944153490966555131933,
     4971104150853731283783135244]
    (by decide +kernel)

def w12 : List Hist :=
  List.map (weakDigits 6)
    [733]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk12 : Good 9 1 0 w12 :=
  good_of_test 9 1 0 w12
    [43964232156292199525453690984965600457167416146328506401824,
     18865037501259520967037726938410561560549838333319148194144269866858591311884426764169533818969551916,
     5463074263028821003915086457953518616754604615842408863366492703333940260715024276158365216209265119338231906612281575479832288890317697497956390,
     649438156588786667418786747199944821248651185946110270829331140658629388850159698585373878385639450,
     1654703368731288283373091447057276727109598109160719467554451124654125286025704387469610834451902253252009749643294,
     58783689880200012119020183579884869818648443033828316825257597756324319115759410946833647545434112034,
     17054691965458444324170691265041319373148735289547243026006095428680716186055799517977335654534448923429415042918738573390054126780457,
     601493997503761107449135000906544590656913845244858103493282105803608119221224928092188263335062596824483545068108949788229584494233066987136058520867093399211394538898157660027398421418606642,
     699286918183625599637431605407025027711377148543628316555501191111059265139564764478363606076971982027893274790723472088173722945432837851963238693,
     152493646615071285164862946116149814733938767741070104448415709630908370535294674783765658863484373417889026806986428502096536321406772842993679771919314920109959959213506084751858219526937957143412778,
     183694885257673312760909881812465436532242035133018616407296214176850435871672791304605917801087002]
    (by decide +kernel)

def w13 : List Hist :=
  List.map (weakDigits 6)
    [762721,761751721,752721,761741721,751741721,742721,761731721,751731721]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk13 : Good 9 1 0 w13 :=
  good_of_test 9 1 0 w13
    [72370057980247006346016270072000130547291320090790971738568165450287633891356,
     12260066266666314697345320924219555429690533978763690004,
     434413522872668041387963272080664277955950338740995536310790783000,
     434413522872668041387963272080664277955950338740995536310790783000,
     12065105960162610865242536393716402863613596174934819183352086830802845425355393350539460291821588560403896053720450838595768068184879088104270539140155610781498848416046821677]
    (by decide +kernel)

def w14 : List Hist :=
  List.map (weakDigits 6)
    [741731721]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk14 : Good 9 1 0 w14 :=
  good_of_test 9 1 0 w14
    [19631379105304803750207991870513755296167731213841507689978585260331486845724637915998224326077468845433958210846862358928426024,
     842498753521954906029287850727517974514331491055888140939371298840,
     5524427883097347249207938935814222421330597719194535830805659014602362218959712497214850735481403150086543318990141910032213178509566023225131908176306385006584063490643122499128,
     766518444263045242870743091527368213161604201342417306076787254602701557055070914182096240234639339814322292741477653423600764083076720665628425557637022257226800490352539927491331768413777166370,
     374389905759856572159685342362113766195376563421200,
     821267721905813290919775309164271869076968427337276394170011105942698964137292644424820138100735646042147696577680791149590352120567414753483084563624336157569774550972880346935570061306558283810,
     374389905759856572159685342362113766195376563421200,
     77829792847364113126074872904615577536011037328158879355894102186626456451645102698090716281672479518290711520920246190045888639489905451125176497878135529283854430058345965350739908078845618923377638506541,
     402653188,6281220317152757840142627480843132872033330805854902943760]
    (by decide +kernel)

def w15 : List Hist :=
  List.map (weakDigits 6)
    [732721,761722]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk15 : Good 9 1 0 w15 :=
  good_of_test 9 1 0 w15
    [2983939424081420873670877962749717675926953242768458099090353594086317468369821323427872,
     144111144127095670092416215380050077722887496454675344417749500520254128305445528046084635219842996928287338869111182441022443263515004110293566547964780544786466,
     4684694077647256233837855422426254425879686898682275748359437855654802198150389619001639818373109445992677625160242809516937579845664551936821100262784192825233250596584047498236818482021870643082503858869942786202123535674746789037617779194088217653232534070,
     121505871595502845096187803883871795385330940441565290351712055089147146127603138578,
     4763753662990585465034431504215621633549627530479123957262125432815265657483516770364258948600899046008864912729601243451628486636654259339294,
     1783041010472709701058474048719488431736823032292295788231767583182508584044487150137746557691050886329088850537252136406040757159506205540978038876625762346195874247330714819493926,
     2702683835045551096226540937732764472498711000751599650493286172556225627399743285019664427308492120853286908597578964333904182420798046849146851780470868980243772536332916937960592758982778882165084000115176524660867118,
     374389905759856572159685342362113766195376563421200,
     369556782616636437303878232520447817687117435798849719090500791818661491665117536525069673240658987171217720362604047098282968478690250438032575320754341868175498401093726475895564080073810705982573538503795420086403110]
    (by decide +kernel)

def w16 : List Hist :=
  List.map (weakDigits 6)
    [751722]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk16 : Good 9 1 0 w16 :=
  good_of_test 9 1 0 w16
    [6937626677066695231572290288100532947874573483421148556917713519676476295527828222430960364156988561981356195078712728476357574158191340538593867812411006115400533524267103374278694,
     190766437049890480167356200963113235985967014398071703916982548843892942625461464332577409534684723967083137677467518971647334903624378048737924433233519025256187079293604332120702269612407838805590314,
     22315377340308223495464643380767927539073040,22315377340308223495464643380767927539073040,281659660304400]
    (by decide +kernel)

def w17 : List Hist :=
  List.map (weakDigits 6)
    [741722]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk17 : Good 9 1 0 w17 :=
  good_of_test 9 1 0 w17
    [895154479286016408973998407190268876556965720153410420186126090276,
     43422034787979704140940070544483409484080919362764350890500020692165574557724,
     10495519549218222753873164309615135282500427551255811970450295102398763017520632686889466669116318613166032654854249180558902302438412470238593416664434020003341383547419413325231341371781154506672392430803641985240633417269685319323328655720313366510542260790,
     44538038386807689266755956502743276739261406583113575488687538770193909723382718226757694595050570235825717176053280362292238614561,
     181017529341719317351411807366415191614041676272820712289025879811380613966718231747509126062787036255430581912716520426240909618600161908863828928327314486198306,
     1330059574578665591391188897583071248,
     2730356986688594036706173486271056821520689043244637164718337899304171225079250119127794443306515136534,
     22314696775574381618537716631553064002650128,
     7207070466442745297109287166012258857265621608677250036584676962789940832917758580401767047199762454782948749764697002817652192346939541814678777890708478572363817,
     6291460,374378487778314924480636876074358170234285501448208]
    (by decide +kernel)

def w18 : List Hist :=
  List.map (weakDigits 6)
    [731722,723,762711,761751711,752711,761741711,751741711]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk18 : Good 9 1 0 w18 :=
  good_of_test 9 1 0 w18
    [12259970441256226419198906670899566590664764334795735064,
     358845822076732336313983110008204986432370367826866264678091004923929305265000601023778072046469156,
     2167530940102419488528780435134655551565392704696714583634298242877322259591332757050330224395182064523894569716618793914333930511148513230878,
     127830084773725966230973408469186031796920984872851040854045493437114243747211551953691071606372502307635400770482855739418,
     3811007420804655579122683738600747432728635812959116546862662509715195895609166199084071377760489316695745378309590663696940155381893168103454,
     252056452872972470026113299553976933663552697968881170450481877432716894076003384512207055090614298,
     1305363205585019226191230125735948,
     1353469525166930216844846007159115603780993425925134230579626940122620753178917680213808067543669631051597155254553713725319964429990426520248133831675179199834293537380840687796262,
     1305363205585019226191230125735948]
    (by decide +kernel)

def w19 : List Hist :=
  List.map (weakDigits 6)
    [742711,761731711]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk19 : Good 9 1 0 w19 :=
  good_of_test 9 1 0 w19
    [12361037111901709410511195000059177829172950661982104750534136672239265098957336612,
     12367929476757326639059736451936589760200950827713887131670653485283475488,
     434413522872668041387963272080664277955950338740995536310790783000,
     19540461424325951022420498172712284821992198715499882892412905826439213419489017343876559780616892926521438634013,
     8669982307754537187425049993733093530327431547616689121458293416003409317399611654376636170402943640830667044313411621,
     434413522872668041387963272080664277955950338740995536310790783000,
     10662914035967609624791322278234943515726164650617970742928589146863315932944654731167251048274722850,
     1337571027119632058030634560290448175912922539785297422089981009421195986182114588285921903190149341743673431232413349450887657502352090907074085976330368214516194979532291204142]
    (by decide +kernel)

def w20 : List Hist :=
  List.map (weakDigits 6)
    [751731711]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk20 : Good 9 1 0 w20 :=
  good_of_test 9 1 0 w20
    [51652599959867378220176230965942534580000089586992179340537937174320353895181754342849231649705222322323130044407089594394,
     55845663954975909852582451137495429052871630465989877526352734375041312372213962617731007170302808228616414855705157337959938579752149401578231994006552279099741712755621651025729985500980470740054704017430135738489360298313884298234670612522,
     1241040655739579949318208183785161559951910785671060634338791098094976730009900030989134065141104577903592111856878229436024115430260759377350850701541463887144711581664655632022056262216481898530,
     498460498419343452347935121737779210,
     339424906676328391705779783282961987258420892550086493417258713492305748618371167921810827961628083160583687099783721447960570138895422725011237045615245793652558749860709170733899128085256831436658988155141144459545825386556100431660991538]
    (by decide +kernel)

def w21 : List Hist :=
  List.map (weakDigits 6)
    [741731711]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk21 : Good 9 1 0 w21 :=
  good_of_test 9 1 0 w21
    [222142651761785528034315600404441825254618070845853733844271186298431682031141625380360906604937252,
     68351708268894011964780033876951601623119656395935629130293652153523273554365447798687667642171418,
     180228945488367420511969877519941493542172750252941257457893966688348529154573426392158225063662245286421147240894912209110089859101,
     894601106252693320333678617652181835862047749080967200441628481034935593784957763490974578596744649750898988430366787260117244042299028441507447648758475729016806364010553541344139806564645382269281620727076176168822737664675622325130159464909345327289006156480203559149886844316529197106,
     374389905759856572159685342362113766195376563421200,
     693519954053890571294370042924433931326784630436671501787981371312826529889164396307296977514108245536258547493479773008087836908353568509750374985867554753620673763380262402651097406954206265378,
     22316738469775907249318496879197654611918864,402653188,374389905759856572159685342362113766195376563421200,402653188]
    (by decide +kernel)

def w22 : List Hist :=
  List.map (weakDigits 6)
    [732711,761721711,751721711]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk22 : Good 9 1 0 w22 :=
  good_of_test 9 1 0 w22
    [15787028816706539034333681922264928990655168739786561706711116184436700950450606524020293672,
     312174855031599223172055243992433096697287297638031596467401710568279147136155496549723763088876706547574071668680820923531723882956703291656372269,
     52283307763869849900922584337176886768875656781709656850197382127144375690155672415422378404425932530085578619754941608597935618858771304354517786358366848024610,
     738374168141462573600943295020661491064882019549051587166578755149355607900247714680218992672092945206669507540345859651040611512718412546078,
     766302942119753670764335702677589631493361572545568788,
     1810224086657623530932763852040337347558147601016848743226708810791790665886832922510493561619092044203093183518925160653341089900394675044382,
     6291460,766302942119753670764335702677589631493361572545568788]
    (by decide +kernel)

def w23 : List Hist :=
  List.map (weakDigits 6)
    [741721711,731721711,722711,761712,751712,741712,731712,721712,713,761651,751651,741651,731651,721651,711651,761641,751641,
     741641,731641,721641,711641,761631,751631,741631,731631,721631]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk23 : Good 9 1 0 w23 :=
  good_of_test 9 1 0 w23
    [43422034787979704140940070544483409484080919362764350892880947714366248058908,
     10330297589513600180000845566212995379677456187769836638687842243968681761751121487221409627797382390673071428718557331482,
     374389905759856572159685342362113766195376563421200,
     77307723535555295181082073902076104658129946312919737727852118466186693158983534110911928960316572969780291989475054351175923399169291640695738171120365347147356561859894396389641451881107633711563523094715373045568568247380683074461468983338,
     9873039898130707026291342766922949445229250645139325149761290258,374389905759856572159685342362113766195376563421200,
     402653188]
    (by decide +kernel)

def w24 : List Hist :=
  List.map (weakDigits 6)
    [711631,761621,751621,741621,731621,721621,711621,761611,751611,741611,731611,721611,711611,541,531,521,511]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk24 : Good 9 1 0 w24 :=
  good_of_test 9 1 0 w24
    [93715034933168514858864764879264930377538856232467539952540393583846465703669007715033423986923626838574209390156036658311234169134951584722282927674455097688211622276890677,
     174267107159385610601180720830994295294986,3213888348856451897351502198518685724693243390510481870436366,
     1330140704217080198072885854819319824,766302942119753670764335702677589631493651843615031316,6291460]
    (by decide +kernel)

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma tier1 : Good 9 1 0 (weak 98 1) := by
  rw [show weak 98 1 =
    w11 ++ (w12 ++ (w13 ++ (w14 ++ (w15 ++ (w16 ++ (w17 ++ (w18 ++ (w19 ++ (w20 ++ (w21 ++ (w22 ++ (w23 ++ (w24)))))))))))))
    from by decide +kernel]
  exact good_add chk11 (good_add chk12 (good_add chk13 (good_add chk14 (good_add chk15 (good_add chk16 (good_add chk17
      (good_add chk18 (good_add chk19 (good_add chk20 (good_add chk21 (good_add chk22 (good_add chk23 (chk24)))))))))))))

def w25 : List Hist :=
  List.map (weakDigits 6)
    [764,763751,762752,761753,754,763741,762751741,761752741,753741,762742,761751742,752742,761743,751743,744,763731,762751731,
     761752731,753731,762741731,761751741731,752741731,761742731,751742731,743731,762732,761751732,752732,761741732,751741732,
     742732,761733,751733]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk25 : Good 8 0 0 w25 :=
  good_of_test 8 0 0 w25
    [11418076480428049990297594037111434554392969236,3393853255121398810386837112103083600701332068586086703688581148,
     30544401564320579281506587432453393253942453633154406884053537,6321548758899269762157393737007285787781443486761353240,
     4573405577250556906638731942391100097729195273842140753271691701613053987082462021734174341906121409185521846885289509,
     57896046384113355243478170308241770015686119726777661314534093071226329464860,
     332368529432967189804153897479478867323524650758977176174317126418256367751734740275471494296031496924378957360917613933672384043254040082953158291498518927960502971778759240712237,
     12260066266666314697345320924220188226799238511222325268,
     29852669978852115360410827226169647164420166935893297921060879527483193425944]
    (by decide +kernel)

def w26 : List Hist :=
  List.map (weakDigits 6)
    [741733]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk26 : Good 8 0 0 w26 :=
  good_of_test 8 0 0 w26
    [14134776544026464937244468879769549519157236758498920730155588585451225120,
     3978585898775378602510698372462414675956001052737961410746338178246875409425115567685664,
     24300285349236746284427939396257388413935911265498207703115175494270572601612673010280264234656376958956412926179124670048084952330758053459158139212346688699396393,
     356860583554959664464846754931236526949924880,6291460]
    (by decide +kernel)

def w27 : List Hist :=
  List.map (weakDigits 6)
    [734,763721,762751721,761752721,753721,762741721,761751741721,752741721,761742721,751742721,743721,762731721,761751731721,
     752731721,761741731721,751741731721]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk27 : Good 8 0 0 w27 :=
  good_of_test 8 0 0 w27
    [16129374864179663559719358257367627197299821440873527922586071039597733171398840356,
     11386530888463386039786516731082786578112193275013876462835974969258570374052452388,
     12367929476754112762971218471385505836016268502508842725683087903753961504,
     9766464313650626096318585354303885797822787729391227097062580410466212783406721269793,
     6102560421210546522909166203718886472307259446215914556222355167107223840797364085731973760114738185475754803923459149343904801090246633534901094731125389820451856230388782,
     21270548317131976155331537421419413520,12367929476754112762971218471385505836016268502508909336875938068944846880,98308,
     13564498427266201509614527839481565355326818113401098153616686130480613198760565538965862692055316574872277674803522267850794973335913694421003877103914204803342040229748631613081138437961054486152664794647861]
    (by decide +kernel)

def w28 : List Hist :=
  List.map (weakDigits 6)
    [742731721,761732721,751732721]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk28 : Good 8 0 0 w28 :=
  good_of_test 8 0 0 w28
    [1259856419783103944374054923942290649266776634800869770179353762278544815435441616238120112451456139296,
     979888326483540729680784553288491236914593176204339697906585877774639972711303616090995810151651672096,
     22314696775574381618537716631553064002650128,13575524408774611423029601581097577212424067967245383517887004692,402653188,
     17599954116299245477053993246681842205534716070006574188199513759714321241810343751735662258010095315060148765295532694622703656,
     42054612897129539737779761943042233230550627382211648263112614523635289903667071161764260474749555054790818884777614316361598413440650544832804145909168520100771414223631515668243006575738914,
     3694689614538471983717489623198465167308015111925067969478037698814724139158757473808245548862404428118687437864733,
     1107191571848456250717757472842446611833591645138683321372804592207070600828229134718653923314249521273430065122535342202657131758549202729588013118312307030309486583665056053025876793841118494471887738474200932493313645312397726226375898038325,
     402653188]
    (by decide +kernel)

def w29 : List Hist :=
  List.map (weakDigits 6)
    [741732721]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk29 : Good 8 0 0 w29 :=
  good_of_test 8 0 0 w29
    [14241500640949489393554958875641711979370779456606239162537482938483797108732198948,
     254629504810070443536624629627702512394287911268418762578011716448430439608545707465015324,
     979888326549235139917571729570648610365795621898249553602312321857655502202983631729404136695012982816,
     23018629889414440732503628674787774543892470860847845787794943409050842622612005982584880056165599996512092276364911613482110504,
     108755477414099384722639360214590471210758754493881466560827890160513785041324461902197944757315928124461849292451822543627467023660247299126277210465069627966188945438,
     2472245017693741803330347979975329784261264346991384829003663913676994176743620539150724785317881447725113947040541,
     402653188,
     47581614927509735180969233256724667804372988639679542369323695942693591882638710429003475744295945573800125421266147312443459303032687345874482040304157421738441586929851574808872199289412962040535713565630526861579072360677425,
     402653188]
    (by decide +kernel)

def w30 : List Hist :=
  List.map (weakDigits 6)
    [733721,762722,761751722,752722,761741722,751741722]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk30 : Good 8 0 0 w30 :=
  good_of_test 8 0 0 w30
    [3481262661427495112393621634829319527621096773473106083163145570471518870191246719516704,
     23485425827909711342248812796157095258740676914227465848557960498931129754796742215640445930847253698749661224,
     356860583554959664464846754931236526949924880,
     948258531624387548339772246738145363891857310841885090986553830887043556658134648743491222558057515291299098296293272108,
     2374397132042616882388710713662295509524870463571450779214432773570955471106020477569838809337408106301958737861208767513971815690730273776757990157850875213154216837157,
     374389905759856572159685342362113766195376563421200,402653188]
    (by decide +kernel)

def w31 : List Hist :=
  List.map (weakDigits 6)
    [742722,761731722,751731722]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk31 : Good 8 0 0 w31 :=
  good_of_test 8 0 0 w31
    [11418076480428049990297594037111434554401382420,10633911751083392788116510128948142100,
     434413519734117173694625699550523138817646375479817871069364092952,
     842498753521954906029287850727517974514331491055810453845866266648,22314696775574381618537716631553064002650128,
     434413522872668041387963272080664277955950338740995536310790783000,6291460,22314696775574381618537716631553064002650128,
     14768510828532794446313923206993761748650860803410315966471407244710422916542630109309042728]
    (by decide +kernel)

def w32 : List Hist :=
  List.map (weakDigits 6)
    [741731722]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk32 : Good 8 0 0 w32 :=
  good_of_test 8 0 0 w32
    [12260066266666314697345320924219555429690841842027880468,
     190972128604310654153823618748916896715472672031422512362870851543216250898298670319697948,
     705388360728504107787734996976775658670015262353176977796994743921782021584235853677601079578956988448,
     342193132164879280030673830080921206796]
    (by decide +kernel)

def w33 : List Hist :=
  List.map (weakDigits 6)
    [732722,761723,751723]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk33 : Good 8 0 0 w33 :=
  good_of_test 8 0 0 w33
    [12259970441256226419198906670899566590664764334795735064,178406050563443952985091988757459083136679960,
     222142651761285290794567475168680063813611014727393314083215260371709340335633857526920701839278116,
     239230548051154728986914387861380747666421343258001956251490748937659432525632135379414480798220324,
     1032904837083531789874696230147857045620906033678810474330495127786234426228301741677586926404153169347028867674094875836453,
     4161070597521952010100127916554402636072481118715670600653129248453509663652914063762478684689491467742796307255258784754869098378440038569416327254329673159704594035366110307967987829075959272753,
     6291460,
     800345906043684179746459742149568871299102323861527743891659041262184426150987071875434309301233704323869840625865160732988629294365167598633484325,
     51284277267621432069056619001678323937260557947285674409464492982164577370884364611558388618174290245191541005349479885682868627529307884514334736429,
     138905906930309142123965353295669496004560419464505530878526798031380827780967170067458001442177049]
    (by decide +kernel)

def w34 : List Hist :=
  List.map (weakDigits 6)
    [741723,731723]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk34 : Good 8 0 0 w34 :=
  good_of_test 8 0 0 w34
    [12259970441256226419198906670899566590587077241223594008,9873027644966829061772857709111897175735275450907545494574366748,
     22315377340308223495464643380767927539073040,
     28800101006572533535265841024550887359381599062825620138024984784816085712705304856084512532539723853919776784768154763176174619250824169516353838491986040192761897,
     16455046075200131026432410991579553130750512996952515298353184796,
     13164036859796137130190280189403535085652212442465027911391281180,356837444354009040649331245457931166711545872,
     950269531216230216892294349139784563845856844744816273751478250610470479178217604584960085827166856520050637266895973515301,
     22314696775574381618537716631553064002650128,
     75555249164794348977402154475060709444423418196533151374562626741514535024841756116633655458172163342481514821369862942905743704112]
    (by decide +kernel)

def w35 : List Hist :=
  List.map (weakDigits 6)
    [724,763711,762751711,761752711,753711,762741711,761751741711,752741711,761742711,751742711,743711,762731711,761751731711,
     752731711,761741731711,751741731711,742731711,761732711,751732711]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk35 : Good 8 0 0 w35 :=
  good_of_test 8 0 0 w35
    [79277728472868537389706903568,43939712227558419258363569387902648331476842001598774575136,
     22600425350024208881688910793740910608,
     10739292498260906887439425368721979686784330699329451060205955519710023685226684961575532165201954,
     79277728472868537389706903568,1330059574578665591391188897583071248,
     16440048930828058024094624000528554382637364359335495008987040187089152851262471769890385082230900062590861345,
     2500214870160558654451476434438524241244021267921772617462843783365283274893637938321440,
     29400349905003142175666038095219416703107310523528298592836674353184002621464,4971104150847117174268575756]
    (by decide +kernel)

def w36 : List Hist :=
  List.map (weakDigits 6)
    [741732711,733711,762721711,761751721711,752721711,761741721711,751741721711,742721711,761731721711]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk36 : Good 8 0 0 w36 :=
  good_of_test 8 0 0 w36
    [842498753521954906029287850727517974514331491055888140939373592600,
     13164145915531159142485572847036871223545017709891701748391518228,22314696775574381618537716631553064002719760,
     13164036860179261015406752403993121842439789738369712691422003228,12259970441256226419198906670899566590664764334730919960,
     356860583554959664464846754931236526949994512,
     2044128348575984363992319548513304788642241147582319113364628379173542445631109214107359363819331467618608807084554498668653076796738225435434129141370015073627023825483956026278685664257656750122,
     17187491050322226352890010495954128650715987782381094288038575955266814356778387586760769569,
     842498752737317189105952755248044296613373189047705396399799713816,374378487778314924480636876074358170234285501448208]
    (by decide +kernel)

def w37 : List Hist :=
  List.map (weakDigits 6)
    [751731721711,741731721711,732721711,761722711]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk37 : Good 8 0 0 w37 :=
  good_of_test 8 0 0 w37
    [2378084441788624909229798301599531639461168382296801454087906603904392173902548155453645480387925073911138246162676312991718720672728534846113510092580164444333876052005,
     6281028755210149604035332687464739083385378463464629993488,
     3386109907908140594671303023241661254254921683235717697481237331591467509415077367875893128293822819571675401682980,
     839904279899326217822415638863357126334178306464918800691324258933067414021935790528434044525567213600,
     89703876438230113984360960512733008831184908,
     198549172408023507137329936592398603093054220378292559632020966750810837139132193223208990443170281228689135913861152,
     101318081040242070215384643106931808839811657826285352763546626472993511342108,
     324670029498497085651871998923695282242631114399390203268550509449444182081290174321159242149920804,
     1305363205585019226191230125735948,
     1693109556253831073898209564002336911645542832323812218421369062903350545598826669878378415947518520400973165418964419717096109292812233435423158509542704791485782952116261]
    (by decide +kernel)

def w38 : List Hist :=
  List.map (weakDigits 6)
    [751722711,741722711]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk38 : Good 8 0 0 w38 :=
  good_of_test 8 0 0 w38
    [22314696775574381618537716631553064002650128,72462214316949516,1305363205585019226191230125735948,
     22315377340308223495464643380767927539142672,1305363205585019226191230125735948]
    (by decide +kernel)

def w39 : List Hist :=
  List.map (weakDigits 6)
    [731722711,723711,762712,761751712,752712,761741712,751741712,742712,761731712,751731712]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk39 : Good 8 0 0 w39 :=
  good_of_test 8 0 0 w39
    [1304729380284905111490481774133260,22314696775574381618537716631553064002650128,
     13986924871874137556956303740420595108618654077719130652211945492,
     170180492934512926576715818722676369190048482230984928819377102649059723980948735502872364819632308160537791634602789263254165396774309889075649789148388753139497065639988166694,
     1305363205585019226191230125735948,22314696775574381618537716631553064002650128,18995534709902410776588,
     1330059574578665591391188897583071248,1540,1540]
    (by decide +kernel)

def w40 : List Hist :=
  List.map (weakDigits 6)
    [741731712,732712,761721712,751721712,741721712,731721712,722712,761713,751713,741713,731713,721713,714,762651,761751651,
     752651,761741651,751741651,742651,761731651,751731651,741731651,732651,761721651,751721651,741721651,731721651,722651,
     761711651,751711651,741711651,731711651,721711651,712651,652,762641,761751641,752641,761741641,751741641]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk40 : Good 8 0 0 w40 :=
  good_of_test 8 0 0 w40
    [1540,1305363205585019226191230125735948,72339070088445964,1540,4294968836,11418076480428049990297594037111434554393796628,
     1540,1540,1305363205585019226191230125735948,4979565450992657570614738956]
    (by decide +kernel)

def w41 : List Hist :=
  List.map (weakDigits 6)
    [742641,761731641,751731641,741731641]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk41 : Good 8 0 0 w41 :=
  good_of_test 8 0 0 w41
    [11418076480428049990297594037111434554392969236,12260066266666314697345320924219555429690533978763690004,
     12260066266666314697345320924219555429690533978763690004,
     2216677583820720374967685459217448626052557064634697107469976590255755454442302101384322744357,
     12260066266666314697345320924219555429690533978763690004,
     2541765364507121115176546369293066095832461315682890561105753033924150799233826484530736727702435678104255870721779483778487841]
    (by decide +kernel)

def w42 : List Hist :=
  List.map (weakDigits 6)
    [732641,761721641,751721641,741721641]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk42 : Good 8 0 0 w42 :=
  good_of_test 8 0 0 w42
    [12367929476757326639059736451936589760200950827713906408518210511576236064,
     290494236918760151936070399267364833998917280857079561305254458789099090502385639705497862175457316,
     18904224878086391988334201402517203065887478183052091624302235178899689546951103323147697768828868693552881534521504476197183141162924030788530691990661293072761385,
     12260066266666314697345320924220188226799238511222325268,13164145915531159142485572847036871223545650507000406280849326100]
    (by decide +kernel)

def w43 : List Hist :=
  List.map (weakDigits 6)
    [731721641]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk43 : Good 8 0 0 w43 :=
  good_of_test 8 0 0 w43
    [16455046049722392659537008721372204303382351173408981336436244508,
     1259856419783103944374054923942290649266776634800869770179353762621605061175697430963991580217142411296,
     979888326483540729680784553288491236914593176204339697906585877774639972711306043774749630688567230496,
     22314696775574381618537716631553064002650128,374389905759856572159685342362113766195376563421200,402653188]
    (by decide +kernel)

def w44 : List Hist :=
  List.map (weakDigits 6)
    [722641,761711641,751711641,741711641]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk44 : Good 8 0 0 w44 :=
  good_of_test 8 0 0 w44
    [12259970452674207960846585719365854350874663244030541848,12259970441256226419198906670899566595276450353154883608,
     842498752737317189105952755248044296613373189047705396399793242136,
     43422034787979704140940070544483409484080919362764350892880947714366248058908,22314696775574381618537716631553064002650128,
     300672174904325336898223516223355147137203454813660738591179338552435590502566046760588461311292277177058581451858303341746179208747744457748643877,
     6291460,22314696775574381618537716631553064002650128]
    (by decide +kernel)

def w45 : List Hist :=
  List.map (weakDigits 6)
    [731711641,721711641,712641,651641]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk45 : Good 8 0 0 w45 :=
  good_of_test 8 0 0 w45
    [12260065535915496031893861822377139071549912556192661524,
     57896069880128124831934980107337090464028933530824605940245577219108719558680,4971104150991935518283950092,
     842498752737317189105952755248044296935624455519936306560674824216,374378487778314924480636876074358170234285501448208,
     98308]
    (by decide +kernel)

def w46 : List Hist :=
  List.map (weakDigits 6)
    [642,762631,761751631,752631,761741631,751741631]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk46 : Good 8 0 0 w46 :=
  good_of_test 8 0 0 w46
    [11418076480428049990297594037111434554392969236,11418076480428049990297594037111434554392969236,
     11418076480428049990297594037111434554392969236,1024952084352340328647951526378800575991416841174305523965212139876389,
     11418076480428049990297594037111434554392969236,
     2348973174794143953058572998958272343223626309345908979632048853123333453441934765187039740541557055615408673]
    (by decide +kernel)

def w47 : List Hist :=
  List.map (weakDigits 6)
    [742631,761731631,751731631]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk47 : Good 8 0 0 w47 :=
  good_of_test 8 0 0 w47
    [72370057980247006346016270072000130547291320090790971738568165450287626027036,
     899844020372867614878859003837676677242342470866833968409755761441030587075077526163723772693913850007158402990360405667813881828559758463871127589,
     1330181269036287501413732581090787344,12260066266666314697345320924220188226799238511222325268,
     29400353355876315570947931812597347841620036749087813809439548791812888985624,4971104150853731283782078476]
    (by decide +kernel)

def w48 : List Hist :=
  List.map (weakDigits 6)
    [741731631]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk48 : Good 8 0 0 w48 :=
  good_of_test 8 0 0 w48
    [72370057981089504679364727565583474768760683549342132501830060300363327504412,
     4309594428226268429075951380968319274586541013610725627938962373991334204374209067072248479759778934629161890099236,
     1449673316434581437362536208890858147926246165753703553092616341352174281992599672923798044646832156215238602162157720280723466751321133893166881247448082850696297680232997,
     13164145915531159142485572847037550684266740040850903981308772372,402653188]
    (by decide +kernel)

def w49 : List Hist :=
  List.map (weakDigits 6)
    [732631,761721631,751721631]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk49 : Good 8 0 0 w49 :=
  good_of_test 8 0 0 w49
    [170878962888221939598261298414587824756139467946522669017663084335109073998748499318559748464705572,
     13509280222922307276123851419540681988976322638248386701435693624755114307546044926380005116385343822668001320,
     18907739654488378860531413378212894972554623176241185656973858957599145211789149004455785335412083880898148444263416412759789402559165565023587792882401812321432105,
     44365084991581150886469622535487003259241754556559133203889879629463244469933887785904302808447273783808655131196800127685355389985,
     389040828312456395170275296847839304676766425981465683502036687944851109267659892876919489828574053261291928397846721913175699338357279987828791187714793490699454347079025803598893,
     19976372945421385212846697029149067091953220184278302910263761182242617943745752259990030291981287329331163688,
     3481262661428399738090788167606066175941477147753228504302302056640643756188553389211680,6291460,
     107891438398433998081355369127926398928342043569131872060106682571070364243236969292640881617058692793098240371376241420098690261592061246133706063759833988959916630013318670795669428270458071059894390001030189]
    (by decide +kernel)

def w50 : List Hist :=
  List.map (weakDigits 6)
    [741721631]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk50 : Good 8 0 0 w50 :=
  good_of_test 8 0 0 w50
    [13241169815425803104962288952850250319672529490677863342546845724,
     318286880526724447981002031037324287396405427733202597565486838850975811916111758729510940,
     113151345243495271237288011855962235949018410437615824282061081908516098812734342080559140053048592562721423721149494861067199292165767859756,
     22314696775574381618537716631553064002650128,402653188,1303145203892948136896953718935564]
    (by decide +kernel)

def w51 : List Hist :=
  List.map (weakDigits 6)
    [731721631]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk51 : Good 8 0 0 w51 :=
  good_of_test 8 0 0 w51
    [3693938081335495409489445042280862655458556346336739115685143444288285549423292951892058901143001497449416777400356,
     5588965393637677751867305494295803892888609531534790334759174165633449348121622009320511484376042848240855864170377252977028156497225810781970387645365289259601205178113870408242069863449641,
     3693938080912031622205614365866740302776319735282641464734082206992994759409230642938000584635790924442375022685725,
     11144209900462162378363869466605973298581934101824462116385491173911554075702196356263518042229292530998134846708824145391942221751134553122289794216477488080397267028435491365569800037466153,
     402653188]
    (by decide +kernel)

def w52 : List Hist :=
  List.map (weakDigits 6)
    [722631,761711631,751711631,741711631]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk52 : Good 8 0 0 w52 :=
  good_of_test 8 0 0 w52
    [12259970452674207960846585719365854350874663244032819224,178406050563443952985091988757459083137826840,
     43422034788822202474288528038066753705550282821315511656085340604401281695772,
     299958353620157609236046250603097519085241571935122601566141787653238614639273752216746396171087672945894866795100903259362923510769822151804527860751599210528338103727408092339245,
     2297618365217202789716644535251645412092704333384994765151741677290467013889658743904145819260058772351426138495235311966275108804611163380409827365,
     699466786043742716773370699504931971278229249660378337679386314333765275828368789765315312330154431983497010364715226001336658241045041727838258725,
     6291460,
     2472245017693741529924007382098839237698485984572172984717618155434774825555583034336359722010492469682430841952797]
    (by decide +kernel)

def w53 : List Hist :=
  List.map (weakDigits 6)
    [731711631,721711631,712631,651631]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk53 : Good 8 0 0 w53 :=
  good_of_test 8 0 0 w53
    [72370057980247006346016270072000130547291330564754056124467654452850425954332,
     13164145915531159142485572847036871223545017709892590153785933844,1584563250617328145202482774028,
     187966859183049068798010251219634899892918349540463931481361204577845717287274591441864671413010468,
     187966859183051011466902476948705819354825173059370573888200256717366969099684330346149876621770788,
     342193132164879280030673830080921206796,
     157125149803650003124917613810577629942158138950604445691937695823589712739452664967971547468908534164923082615021469834986131347290898441478958999404577,
     18963253470740552351756,98308]
    (by decide +kernel)

def w54 : List Hist :=
  List.map (weakDigits 6)
    [641631]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk54 : Good 8 0 0 w54 :=
  good_of_test 8 0 0 w54
    [11418075799863316148420667110362219690856849428,
     72370057980247006346016270072000130547291320090790971738568165450287626027036,
     899648911088472865254524863550440489091377845141869609803082705915907875788807029386492559326583230582613055616761966907565815409745582391110040613,
     1330181269036287501413732581090787344,12260066266666314697345320924220188226799238511222325268,
     13164145915531159142485572847036871223545650507000406280849326100,6291460]
    (by decide +kernel)

def w55 : List Hist :=
  List.map (weakDigits 6)
    [632]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk55 : Good 8 0 0 w55 :=
  good_of_test 8 0 0 w55
    [11418076480428049990297594037111434554393272340,
     11214999932106633431174030036113012537921451516203811569609913296624453703782945199815442836307406380,
     537430755876837850484931977755204206574275180028103707994858326876485830386462141996324813254767749807648122610762960491045,
     13127375825205753410651796164779631291406048514856407822250551372034894546968938345790386507874926636,
     413240676418251937114807218829566404142330162011012464431809502469459277028867835135808482732753758881950220705697319272485,
     4332790137498976063322063885,
     2348578418689708076448977276210505775196547027248099058386694682097283578566583359313534700414630082419621921,
     330770071860335814206930548092808368007338162664834768917582486775786416217579251810063008055205130626678270561443342346789,
     98308,
     16196089668735386934362405482564927309004494408009292867793556405671040374424687369400395883591300703122025962187948360129371040829324978332410214537143270568675881,
     98308]
    (by decide +kernel)

def w56 : List Hist :=
  List.map (weakDigits 6)
    [762621,761751621,752621,761741621,751741621]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk56 : Good 8 0 0 w56 :=
  good_of_test 8 0 0 w56
    [62534296483516687061576735654485430058459380559279251863430532492949074413243061599957682668676547976003428142113233543538391279642811598380,
     260718180393287457195497805188942743449951966152674344493687411100040779530009746335499985209944430223650503419036385771511983573006516321837388917109774181051884656383213933241974706560144480499017154302872133891201075339377201,
     374389905759856572159685342362113766195376563421200,374389905759856572159685342362113766195376563421200,402653188]
    (by decide +kernel)

def w57 : List Hist :=
  List.map (weakDigits 6)
    [742621,761731621,751731621]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk57 : Good 8 0 0 w57 :=
  good_of_test 8 0 0 w57
    [12260066266666314697345320924219555429690533978772381716,
     12367929475918504979956543528103685547998863949197297168916035659480629280,
     12260066266666314697345320924219555429690533978763690004,
     43422034787979704140940070544483409484080919362764350890500020692166115950620,22314696775574381618537716631553064002650128,
     3703557711331073687391310123863227778994807767388119953286691961284982383272533482455298346439657624779966449418269,
     434413468732665573677841683996980502799963133929828878809229688856,
     12260066266666314697345320924220188226799238511222325268,6291460,374389905759856572159685342362113766195376563421200]
    (by decide +kernel)

def w58 : List Hist :=
  List.map (weakDigits 6)
    [741731621]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk58 : Good 8 0 0 w58 :=
  good_of_test 8 0 0 w58
    [190972128608016001009417737002471168235750685082727151872171349592478912321526340870832156,
     318286881004714192352643285745825313512269111351501094265251087205854338782561274273169436,
     22802435564449916007009498032310191050669789183083423000100500936474934270088120838208886743842522387455985172856038936162264252842013,
     190972128604310654153823618748916896715472674202957576069790279950256798241882482265391132,402653188]
    (by decide +kernel)

def w59 : List Hist :=
  List.map (weakDigits 6)
    [732621,761721621,751721621]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk59 : Good 8 0 0 w59 :=
  good_of_test 8 0 0 w59
    [72370057979404508012667812578416786325821956632239810977745276043207205945372,
     13164036860179261015406752403993121842439787395633215330837102620,
     324670029497494668503483522723100839898710178643562721306015479788512088485512479171241939387678756,
     6059669665616103891758536098873967489716139325528471854144055830698303987463355874445398424976511255972044596777489159409800360062948670785610650100851261968603296820823207205843678959891821678641,
     266998379490118593924577006026240403346132132709357189664500336902275213224791796269490270149661,
     1098855491199794972856884613518446329511457053985090667732714800638794678160307030354930563527262235482273917940842450033120754820707488884059194917,
     205054755471917061176414800576276601132761154074698412879918033534663767443219082431184543108169764,
     3481262661428399738090788167606066175941477147753228504302302056640643756188566291284000,6291460,
     2901233614081559917594729753941924664636427915969542918304501233147227623371995290665841832245709348533916865930245886655853635547279927791424938733631305545422319815118373]
    (by decide +kernel)

def w60 : List Hist :=
  List.map (weakDigits 6)
    [741721621]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk60 : Good 8 0 0 w60 :=
  good_of_test 8 0 0 w60
    [842498752737317189105952755248044296613373189047705396399861579800,
     318286880526724447981002031037324287396405427733202597565486838850975811916111759803383836,
     705388360794453147521563984019716587832268880317218267041929430036127068632086375867405949688000544800,
     342193132164879280030673830080921206796]
    (by decide +kernel)

def w61 : List Hist :=
  List.map (weakDigits 6)
    [731721621]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk61 : Good 8 0 0 w61 :=
  good_of_test 8 0 0 w61
    [2987824761167501307403647922000686146356988719821539866207247472616609722869730682404896,
     10601082407813758898757136156988905505101126499050572182754585743812919328,
     1259856419717154904640225936899349720104523016836828480934419076507260014127849336347260066232909889568,
     4617422601680675160858209691488159783335166417758434427394716320444241739473981891923778385902754504090157347897380,
     822812303445947656212288771015034675801471911590727619004604436,
     1691206915222284254281958362539523225818976292083905922759367192593760491259032928608612268396077199522122037281355412707890663562717586439625923362972586721592470152039973,
     402653188,822811518808230732877193291541356774843169898796297061000290324]
    (by decide +kernel)

def w62 : List Hist :=
  List.map (weakDigits 6)
    [722621]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk62 : Good 8 0 0 w62 :=
  good_of_test 8 0 0 w62
    [14155481781434187649199433757978497633275776624800458971084660935848165408,
     12367929475924932732133579489205853396368228599609813664644987363510779936,356837444354009040649331245457931166711545872,
     9873027644966829061772857709111897175735277831834567696330620956,22315377340308223495464643380767927539073040,
     43422034787979704140940070544483409484080919362764350892880947714367330811932,
     156318994332375249928574014072299436001762864825504550650521143745792497136464498357801396279811346159185204232217,
     7222511850931281262858155973954450151002690615710512505549679160159600348917182235196118549844005375907832332405740900406669842579343352918886653280955953017948165440288496535265117767344131672618,
     1330100139397872894732036792085643280,22315377340308223495464643380767927539073040,
     410109510897152274539868388010626262516507851824596092129558621929633222406076493245423402724053017,
     4977147599353428312265326604,6291460,22315377340308223495464643380767927539073040]
    (by decide +kernel)

def w63 : List Hist :=
  List.map (weakDigits 6)
    [761711621,751711621,741711621,731711621,721711621]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk63 : Good 8 0 0 w63 :=
  good_of_test 8 0 0 w63
    [842498752737317189105952755248044296613373189043460753751064887320,342193132164879280030673830080921206796,
     2000948963451853331032963426086659576366250723927941116879541352217553415745778919868960,
     187966859183549306037758376455396661333925405658924351220094437093371035310353253360477439553306660,
     342026978665406165546560854198386163724,
     5470561049220204214860096581171299809923209602243223318227485186540921074255157248032796,
     22314696775574381618537716631553064002650128,
     187966859183051011466902476948705819354825173059370573888200256717366969099684330346150014129143844,
     1304729380284905111490481774133260,374378487778314924480636876074358170234285501448208]
    (by decide +kernel)

def w64 : List Hist :=
  List.map (weakDigits 6)
    [712621,651621]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk64 : Good 8 0 0 w64 :=
  good_of_test 8 0 0 w64
    [98308,4977147599353428312265326604]
    (by decide +kernel)

def w65 : List Hist :=
  List.map (weakDigits 6)
    [641621]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk65 : Good 8 0 0 w65 :=
  good_of_test 8 0 0 w65
    [527692742769349505095899798667939465864403042062284189152848131108,
     12260066266666314697345320924219555429690533978772381716,
     43422034787979704140940070544483409484080919362764350890500020692166115950620,
     12260066266666314697345320924219555429690533978763690004,
     43422034787979704140940070544483409484080919362764350890500020692166115950620,22314696775574381618537716631553064002650128,
     2472245017693741871681933129444452420901958978656174581610338232336538310090566407080946238308207466201955256467485,
     22315377340308223495464643380767927539073040,12260066266666314697345320924220188226799238511222325268,6291460,
     374389905759856572159685342362113766195376563421200]
    (by decide +kernel)

def w66 : List Hist :=
  List.map (weakDigits 6)
    [631621]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk66 : Good 8 0 0 w66 :=
  good_of_test 8 0 0 w66
    [3481262661429304363787954700382812824261857522033313426673546203099727236110723960471584,
     13279963132004396504446425182672586873110207318219049136010995095665722563506077732,
     3481262661428399738090788167606066175941477147753209754918345888596816620028164133683232,
     18909497043527360292246025214134990895311987014502184223616793871070514813720067262372529838680482331056779562936064488125085237146304128091065562039158010455288361,
     273406340598327675515382251377639129292896467040566717352649463142622552412505995363278098247307289,
     44362715766989006957748560818184447355812178618508526811713955299497256952516561077164186953099722918397368271555803590347103338529,
     43422034787979704140940070544483409484080919856514259679395372575132014444572,
     9010129311521274792024945143999164192004111435174899888656316327908318068427736262625012252017795031284728453737272032131644298041128000519223087955649850481854505,
     6291460,
     1449673320033705607736146119856848664831221353882658898451710192160192183168989629168244917775870587802497664449802309000769234157762436875917022815239267440809883185854501]
    (by decide +kernel)

def w67 : List Hist :=
  List.map (weakDigits 6)
    [622]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk67 : Good 8 0 0 w67 :=
  good_of_test 8 0 0 w67
    [2262404581215091420815038312398786704015953267527196,133804471432808084457516659396373773709017120,
     9873027644966829061772857709111897175735275450907545495115759644,12259970441256226419198906670899566590587077241223725080,
     37576681339194820496884410014896448634271202566413654442847456252136541446683825648211780658461418424680316968,
     9873027644966829061772857709111897175735275450907545495115759644,1330059574578665591391188897583071248,
     9873027644966829061772857709111897175735275450907545495115759644,
     399762638282292348373090386471783159612269864163244635892791912365780359737432421644116916139954360156333774293329332153621346026579361822,
     618808011008566644730066720550394086373310378055426884610105677345296960328828180864076965346991279615230046508532999258636322,
     79277728472868537389706903568,1330100139397872894732036792085643280,
     15177100720528632896638567655983549653787466242538078017296678480467547298801538073,98308,
     154266206168883952169740572231231149251310117110258697045835804,
     6582028822468691732721479514277233616740332689816295865996853272,
     1759622989770302061794204505398616260138354895616183938490270318687772779364301018736963622875633776025524897225714078518589339471831522870310,
     98308,98308,22315377340308223495464643380767927539073040]
    (by decide +kernel)

def w68 : List Hist :=
  List.map (weakDigits 6)
    [762611,761751611,752611,761741611,751741611]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk68 : Good 8 0 0 w68 :=
  good_of_test 8 0 0 w68
    [842498753521954906029287850727519272598709564128217773941639725080,
     47471813035668786951239621177909547966600789352357204713402642533971473075012969474005046609698944652637901547837706206790745276774809653201001593484583980298953198845550329219772756491408864316020343387314659559670500362893361,
     374389905759856572159685342362113766195376563421200,4725464959413276258320,402653188]
    (by decide +kernel)

def w69 : List Hist :=
  List.map (weakDigits 6)
    [742611,761731611]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk69 : Good 8 0 0 w69 :=
  good_of_test 8 0 0 w69
    [11418076480428049990297594037111434554393583636,10633912384908692902231210877291946004,
     12260066266666314697345320924219555429690533978763690004,12260066266666314697345320924219555429690533978764304404,
     22315377340308223495464643380767927539073040,
     238373842905493038578187199126991949800602426205839314856837232787834213676194920014051909731674164333319734706260513,
     1330059574578665591391188897583071248,6291460,22315377340308223495464643380767927539073040,6291460]
    (by decide +kernel)

def w70 : List Hist :=
  List.map (weakDigits 6)
    [751731611]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk70 : Good 8 0 0 w70 :=
  good_of_test 8 0 0 w70
    [4973232373470240957047685314951858324305429415393543278353582199058046660937767076823072,
     47466009684570543699176182996211411342260358478512190455100662082897917056807561110718434893931038267252293107951438193302245753884838235070993407207424961406204290563497371735935025014912222325367410992940864832055829841652273,
     374389905759856572159685342362113766195376563421200,402653188]
    (by decide +kernel)

def w71 : List Hist :=
  List.map (weakDigits 6)
    [741731611]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk71 : Good 8 0 0 w71 :=
  good_of_test 8 0 0 w71
    [72370057869879724677368338412582037534804707020588911761174200338722204647452,
     3481262661429304363787954700382812824261857522033313426673546203085191201780619512447008,
     13164145915531159142485572847036871223545017709891701748391796756,
     27753773793891088546142559399911699590436872917054598619069300947465016700752644052261997192599911435685450573487955843303604264,
     342193132164879280030673830080921225228,
     40154558393991083388283477863524855089081373290324643210217175952322327301727384840420455640184057207103498819505442629614134703277890704003098043572627640993589396044841,
     402653188,402653188]
    (by decide +kernel)

def w72 : List Hist :=
  List.map (weakDigits 6)
    [732611]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk72 : Good 8 0 0 w72 :=
  good_of_test 8 0 0 w72
    [10001582690231623305326713178542780472010552133264533594021332508,
     9873027644775267119164621601817103797341486822410753494026911772,274877906948,
     178406050563443952985091988757459083140120600,
     72370057869037226344019880918998693313335343562037750997969807448687758180380,
     324670029497494668503483522723100839898710178643562721306015479788512088485512479171241529162989604,
     13575547163268402199747370485833901680456366085721874570365894676,
     65690514341164581923066059648915304020795492937910204060497879619044226747173764068478890275477549624407817988075744103756449264116303654361311533800499572413782674803361685489870794124296149667015429498758085229614,
     4977147599353428312265326604,
     14937799708444206941707438017424201781380717368696214835917096018733619802494065069704705696460419487682456324546165580490263789002956747711521630722911113978921,
     374378487778314924480636876074358170234285501448208,
     76589146351711076324833952143296103723966716997755157197480665374796945173177481690359583140099650897442372090419536139310243904692493990782991076421295886694489058686820076585882966727672304968700769925220909716526,
     18963258537549978714124,6291460,383130827706083237958788980793316927386285017303875604,
     390218568789500075168255366419676913343002426367396763364737683485208556843970929119003726949693788216134830722555271201060821794120513269871653]
    (by decide +kernel)

def w73 : List Hist :=
  List.map (weakDigits 6)
    [761721611,751721611,741721611]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk73 : Good 8 0 0 w73 :=
  good_of_test 8 0 0 w73
    [767186612148914142815315442596049261611045152313745302796090674221678720144770259242431213161507555699239258401181063212,
     374389905759856572159685342362113766195376563421200,95781702054937761213645051286964004142095272380579864,
     2004834302642093108768099945878962439416347474455448999256712063912554012990355425665568,
     187966859183551248706650602184467580795832229177830993604566091225741027600451502162059474919882788,
     342193132164879280030673830080921206796,
     423233016503000578507061623076849613222052540921921189213289884061148356487156961068111384352326484000,
     1305363205585019226191230125735948,402653188]
    (by decide +kernel)

def w74 : List Hist :=
  List.map (weakDigits 6)
    [731721611]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk74 : Good 8 0 0 w74 :=
  good_of_test 8 0 0 w74
    [3481262661428399738090788167606066175941477147753552794394898709044010863458206786453536,
     307582133208128381554223073859768296679767141509774462542616672813865973571095610405188408521130020,
     374389905759856572159685342362113766195376563490832,
     4305308257623546383458146595514894663420054955662858144767504413082803534743483649503879767946760380015587427708316194927287335837452895894040801967153719996285935060345303938961315851163694286466459191890160419864265992926299757852754986,
     22315377340308223495464643380767927539142672,402653188]
    (by decide +kernel)

def w75 : List Hist :=
  List.map (weakDigits 6)
    [722611,761711611,751711611,741711611]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk75 : Good 8 0 0 w75 :=
  good_of_test 8 0 0 w75
    [1330059574578665591391188897583140880,9873027644966829061772857709111897175735277831834567695298953244,
     145306626515127572556395294172762725078090545669111305333642670774855513717489800121743709586615760727438681628089921561876462841543794778131694389738702569310322783851648647206,
     7785818597051568078724802592238572308960301960480977713290421223360409483497968569673619243526995572371261490173941179008233342117336075232008012518336017079965956626734638,
     4979565450992657570614738956,22314696775574381618537716631553064002719760,22315377340308223495464643380767927539073040,
     15944940600165727781839213468969735915677810275140777194776216378924483246815493293604889,
     1305363205585019226191230125735948,4971104150847116647061323788]
    (by decide +kernel)

def w76 : List Hist :=
  List.map (weakDigits 6)
    [731711611,721711611,712611,651611]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk76 : Good 8 0 0 w76 :=
  good_of_test 8 0 0 w76
    [1304729380284905111490481774133260,19746218284818451021227037660950048409598800055314913198030798872,
     1304729380284905111490481774133260,18963256285494614491148,1304729380284905111490481774133260,
     1305363205585019226191230125754380,22314696775574381618537716631553064002719760]
    (by decide +kernel)

def w77 : List Hist :=
  List.map (weakDigits 6)
    [641611]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk77 : Good 8 0 0 w77 :=
  good_of_test 8 0 0 w77
    [11418076480428049990297594037111434554393583636,11418076480428049990297594037111434554393583636,
     12260066266666314697345320924219555429690533978763690004,12260066266666314697345320924219555429690533978764304404,
     22315377340308223495464643380767927539073040,
     2575054817797763831239789058349001329548971464893225938358516596716665516993775414429180505702924333675276387572257,
     1330059574578665591391188897583071248,6291460,22314696775574381618537716631553064002650128,6291460]
    (by decide +kernel)

def w78 : List Hist :=
  List.map (weakDigits 6)
    [631611]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk78 : Good 8 0 0 w78 :=
  good_of_test 8 0 0 w78
    [6659151384426235740517158198855030796239550713804299431447627804,11418076480428049990297594037111760009835405332,
     274877906948,10633912384908692902231536332733767700,12260066266666314697345320924219555429690533978764795924,
     3481262661428399738090788167606066175941477147753209754918345888596816620028142912208928,
     13575547163268402199747370485833901680456366085721874570365894676,
     6150863731405000039658548811414064106878360742639794321588125536210912987216632111786466321957798965958045811094053157475710880094845449229525835222004590755881,
     1305363205585019226191230125754380,
     13496741389495505117781993728724186175589610108348544861906673577313953480481344052288991751599629953614101644353296246424000908829693901556639442975055376220782633,
     374389905759856572159685342362113766195376563421200,
     699271676759347967204417184058752433703489129383213643244779850067883084596646597891889197268816160551640576596198164447299453777114158568008468005,
     191562233768159226519341264316840304988088594753306648,1330181269036287501413732581090930704,4971103117834937531554119692,
     6291460,383141788968363219730675508429864530963818501905580052,
     27631261795989952635385254237189124988596823596828392018800652073517160367435395640810674656114946589,6291460]
    (by decide +kernel)

def w79 : List Hist :=
  List.map (weakDigits 6)
    [621611]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk79 : Good 8 0 0 w79 :=
  good_of_test 8 0 0 w79
    [12367929475924932732133579489205853396368228599613455051925137607678296096,11418076480428049990297594037120767209090146324,
     26548570528121377876937115833994060841537299321151281741170931236892,
     9873027644966829061772857709111897175735280212905705084564897820,22314696775574381618537716631553064002719760,
     43422034787979704140940070544483409484080919362764350895262018851755589861404,
     77395801452036300788737174654815346510650433495464817231443843594774758072378346284664393175463930657713286249172822074013795778104533561962388849561946108206934786078,
     1148097151975976884529969381847304913004684113245052326124301752737991000358944385809475091572613118364390203456414303496294618063442524165380291241991607548317806433231964495933121838599356117791296146856728548333893134531932551415346,
     1330059574578665591391188897583140880,22314696775574381618537716631553064002719760,
     904633542537341212160122895998408582688429398709787958334107659774204166168,
     827540130109178049970793214349358715510714116840520849451857199196101579606415870246000944032992150211449510468517921,
     6291460,6291460,6291460,22314696775574381618537716631553064002719760]
    (by decide +kernel)

def w80 : List Hist :=
  List.map (weakDigits 6)
    [612]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk80 : Good 8 0 0 w80 :=
  good_of_test 8 0 0 w80
    [18995534709902410795020,79280146324507766648056385552,60926506539427879809231460831248,
     10633912384908692902231210877292437524,
     28182582665530408020817745555968592647822248824784484343739866417028091291256514627559326217559693931560566814,
     221912098938018930830726138461466547846803422233053583350913988101976805806128644961686998380271201282203430226436031021,
     1133921710088,4979565450992657570614757388,216172782113788936,1330100139397872894732036792085712912,
     2383306668585967117138354288814463193104,774478387907236429381399342584613461221576696623863121632232555489001497,
     79277728472868537389706973200,79277728472868537389706973200,67208708]
    (by decide +kernel)

def w81 : List Hist :=
  List.map (weakDigits 6)
    [761541,751541,741541,731541,721541,711541,761531,751531,741531]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk81 : Good 8 0 0 w81 :=
  good_of_test 8 0 0 w81
    [16455046075200131026432410991579553130750510615449032343787307036,
     2983939424081420873670877962749717675926953242943363293107217552229890292686552281864224,
     899258692519683366051929539776772971915054801788256286920785663563678650374566237366651909630402639703468266005623527656694533918711678591461129253,
     1330181269036287501413732581090787344,
     3978585898775378602510698372462414675956001052737982839355473351480498354783466258890784,
     29852669978852115360410827226169647164420166935893297921060879527483193425944,4971104150853731283781027852]
    (by decide +kernel)

def w82 : List Hist :=
  List.map (weakDigits 6)
    [731531,721531,711531,761521,751521,741521]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk82 : Good 8 0 0 w82 :=
  good_of_test 8 0 0 w82
    [170878962884252095726261388280967674480335596751338005253639788152135080925451022244074133482245668,
     324903653075569934058868142648301846787894508465072430292832893144227036555401638536265389894695460,
     77651166777201664237009818355672155892591996483758757467373463077838734128422386594798093654352604069957118591054392447302739787312,
     1231387846999980937218524212401139490732334541042213421678398158665966458311685980398658027546787927385607004752925,
     6291460,12260066266666314697345320924219555429690533978772414484,12260066266666314697345320924219555429690533978772414484,
     2472245017693737497180483563420603677750178178112249401064662431902611807211209237962616421703204721854717465309725,
     12260066266666314697345320924220188226799238511222325268,342193132164879280030673830080921206796]
    (by decide +kernel)

def w83 : List Hist :=
  List.map (weakDigits 6)
    [731521]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk83 : Good 8 0 0 w83 :=
  good_of_test 8 0 0 w83
    [12260066266666314697345320924219555429690841842028191764,12259970429838244877551227622433278835068803243735007256,
     187966859183549306037758376455396661333925405658924351197727039086219774548878631053331133850583076,
     57896046384113355243478170308241770015686119726777661316896861579731614793756,
     23312029569396767534526514896651028330909355821820682517464428745341981410576737322528,
     66630719247896804724528582715780831872686736649565092513753641304917309756348437083897561475918746583822272742124038582957831452705,
     188167107970674876897846325970907082784045391341566783110723479840864266944809906314518370101893156,
     3481262661428399738090788167606066175941477147753228504302302056640643756188574916345888,6291460,
     314860857432267953533242169724617301606097225681114720746810567101155797629093721748622129676883866016823619814073798481266976088958807935290576283715617]
    (by decide +kernel)

def w84 : List Hist :=
  List.map (weakDigits 6)
    [721521]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk84 : Good 8 0 0 w84 :=
  good_of_test 8 0 0 w84
    [13241169790522732936550112336117593943721849966560859859198971932,3741444305618871826758536093846063720995667643301916,
     72370058089771789681315744237834879338308569702441870959900951083987028770844,
     43422034787979704140940070544483409484080919362764350892880947714367872204828,22315377340308223495464643380767927539073040,
     43422034787979704140940070544483409484080919362764350892880947714367872204828,1330140704217080198072884686588215312,
     6291460,22315377340308223495464643380767927539073040,6291460]
    (by decide +kernel)

def w85 : List Hist :=
  List.map (weakDigits 6)
    [711521,761511,751511,741511]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk85 : Good 8 0 0 w85 :=
  good_of_test 8 0 0 w85
    [15901623611305244863694755249255761050667569664899211268915722842900070432,22316057905042065372391570129983959306600464,
     1330059574578665591391190065814175760,10601082407813758898757136156988905501025173465100718013664048254941462560,
     43422034787137205807591613050900065262611555904213190127295627802130576146460,
     434413522872668041387963272080664277955950338740995536310790783000,1330059574578665591391188897583071248,
     1305363205585019226191230125735948,6291460]
    (by decide +kernel)

def w86 : List Hist :=
  List.map (weakDigits 6)
    [731511]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk86 : Good 8 0 0 w86 :=
  good_of_test 8 0 0 w86
    [11418076480428049990297594037111443350486900756,3741444299956573241194120061815510253331044626563100,
     842498753521954906029287850727517974514331491055888140939376902168,
     842498753521954906029287850727517974514331491055888140939375886360,
     12260066266666314697345320924219555429690533978765074452,
     9897610353860948011557070350043343212742724747686693241587630880195125392862142540713848312690427058240206067400698091987081223399731009382757777045393305304142377,
     1330140704217080198072884686588358672,6291460,12260066266666314697345320924220188226799238511223709716,6291460]
    (by decide +kernel)

def w87 : List Hist :=
  List.map (weakDigits 6)
    [721511]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk87 : Good 8 0 0 w87 :=
  good_of_test 8 0 0 w87
    [8903252813197784099431139702777444140786121486318995592490706000803998240,
     16455046075200131026432410991579553130750515376870731182011416604,
     564989554937721610102028284134915230520041134303219463628969441799169724027105907614057321712266349379628,
     16455046075200131026432410991579553130750515376870731182011416604,22314696775574381618537716631553064002650128,
     187966859183051011466902476948705819354825173059370573843510165299018685904939011942136266230464548,
     64496429701705044059378760845875016106824966081493280445163585552552387965034775523250198094943392742346921290473317705876507580820203169388962445037716441759221088286,
     8997827599980236708763443251343666338871172772972545953658551202234565174104521898498752073684220598828854098011749457231975862317041504975959364725121707312599593,
     4977147599353428312265326604,22314696775574381618537716631553064002650128,22315377340308223495464643380767927539073040,
     906357369493793190624090768104367060696654551878793362906164699055832168998353678600354112752715011251068799055239201,
     18963259663185745068044,1304729380284905111490481774133260,6291460,22314696775574381618537716631553064002650128]
    (by decide +kernel)

def w88 : List Hist :=
  List.map (weakDigits 6)
    [711511]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk88 : Good 8 0 0 w88 :=
  good_of_test 8 0 0 w88
    [4979565450992657570614738956,1330059574578665591391188897583071248,341612467060336336358106644223853854736,
     11418076480428049990297594037112322959789596692,18963256285490319491084,1304729380284905111490481774133260,
     13164061174753513124351591611454893798630838728878974001765941272,22314696775574381618537716631553064002650128]
    (by decide +kernel)

def w89 : List Hist :=
  List.map (weakDigits 6)
    [431]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk89 : Good 8 0 0 w89 :=
  good_of_test 8 0 0 w89
    [6225765561090144885033682888851417638705005866800734744,11418076480428049990297594037111434554392975380,
     11418076480428049990297594037111434554392975380,79284982027786225164755140624,
     8854940580423813975557832497433439103318445918605332097627972623755740704,
     22181696013622539791742847850683088212117637817761923793587900947307149261744848577271542329262775772154563113649468141723199755809,
     79266848232725734891775488016]
    (by decide +kernel)

def w90 : List Hist :=
  List.map (weakDigits 6)
    [421]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk90 : Good 8 0 0 w90 :=
  good_of_test 8 0 0 w90
    [6659151363354427899623942474430914754759597330488942143197388316,10633912384908692902231210877291638804,
     11418076480428049990297594037408718034418608148,11418076480428049990297594037111434554401695764,
     1070468096686654681932219020393054596426379284,
     268041341910001887853988835932103913033709825565143393273329746119427741040846595056659547401757,
     79284982027786225164755140624,3630318595938709800923488518895117883275264462802229547263337175944214560,
     11418076480428049990297594037112023892634183700,98308,
     55454579155768342504080881413082572015975162718564308362694173316480946923578413566106108976607688364026082178633965860552739597345,
     4295065604]
    (by decide +kernel)

def w91 : List Hist :=
  List.map (weakDigits 6)
    [411]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk91 : Good 8 0 0 w91 :=
  good_of_test 8 0 0 w91
    [777518875350324422315145739125212919636111474563100,9903602070252776879926665236,
     6916261697167648423118131048812108089665018277371965004234926108,11418075799863316148420667110362219690857455636,
     14385141865915986787371601255191138516818627425511163211077258551819697625258091085446181170349999132804135491260558641255447423034646747872660924969,
     11418076480428049990297594037111434554393894932,3470986378176184995404570612859270303388284996605754394921702940,
     9412518599991346283249503529379330321509739804376292200012642115629353704340144274035493222089263872074228257,
     667423384478817875720428008794139707574049412892823783576835326941176362763259344699214110629536941734156185277777315247750178853,
     9394170611063425997868933308059420481610545934314479193915634599021084656998085865735113622271553433133808161,
     2787597386750847021457466534292907597299736,1330100139397872894732036792085643280,1330100139397872894732036792085643280,
     8238696027695018502545440210033193588472353725944145422869,98308,1330100139397872894732036792085643280,
     885443715538079449096,
     289776855353534313854373480118668339188492157403350158817734073441628673282903075287869732546151880759695222049065028648997,
     18963256285490319462412,98308,98308,22315377340308223495464643380767927539073040]
    (by decide +kernel)

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma tier2 : Good 8 0 0 (weak 98 0) := by
  rw [show weak 98 0 =
    w25 ++ (w26 ++ (w27 ++ (w28 ++ (w29 ++ (w30 ++ (w31 ++ (w32 ++ (w33 ++ (w34 ++ (w35 ++ (w36 ++ (w37 ++ (w38 ++ (w39 ++ (w40
      ++ (w41 ++ (w42 ++ (w43 ++ (w44 ++ (w45 ++ (w46 ++ (w47 ++ (w48 ++ (w49 ++ (w50 ++ (w51 ++ (w52 ++ (w53 ++ (w54 ++ (w55
      ++ (w56 ++ (w57 ++ (w58 ++ (w59 ++ (w60 ++ (w61 ++ (w62 ++ (w63 ++ (w64 ++ (w65 ++ (w66 ++ (w67 ++ (w68 ++ (w69 ++ (w70
      ++ (w71 ++ (w72 ++ (w73 ++ (w74 ++ (w75 ++ (w76 ++ (w77 ++ (w78 ++ (w79 ++ (w80 ++ (w81 ++ (w82 ++ (w83 ++ (w84 ++ (w85
      ++ (w86 ++ (w87 ++ (w88 ++ (w89 ++ (w90 ++ (w91)))))))))))))))))))))))))))))))))))))))) ))))))))))))))))))))))))))
    from by decide +kernel]
  exact good_add chk25 (good_add chk26 (good_add chk27 (good_add chk28 (good_add chk29 (good_add chk30 (good_add chk31
      (good_add chk32 (good_add chk33 (good_add chk34 (good_add chk35 (good_add chk36 (good_add chk37 (good_add chk38 (good_add
      chk39 (good_add chk40 (good_add chk41 (good_add chk42 (good_add chk43 (good_add chk44 (good_add chk45 (good_add chk46
      (good_add chk47 (good_add chk48 (good_add chk49 (good_add chk50 (good_add chk51 (good_add chk52 (good_add chk53 (good_add
      chk54 (good_add chk55 (good_add chk56 (good_add chk57 (good_add chk58 (good_add chk59 (good_add chk60 (good_add chk61
      (good_add chk62 (good_add chk63 (good_add chk64 (good_add chk65 (good_add chk66 (good_add chk67 (good_add chk68 (good_add
      chk69 (good_add chk70 (good_add chk71 (good_add chk72 (good_add chk73 (good_add chk74 (good_add chk75 (good_add chk76
      (good_add chk77 (good_add chk78 (good_add chk79 (good_add chk80 (good_add chk81 (good_add chk82 (good_add chk83 (good_add
      chk84 (good_add chk85 (good_add chk86 (good_add chk87 (good_add chk88 (good_add chk89 (good_add chk90
      (chk91)))))))))))))))))))))))))))))))))))))))) ))))))))))))))))))))))))))

def w92 : List Hist :=
  List.map (weakDigits 6)
    [764,763751,762752,761753,754,763741,762751741,761752741,753741,762742,761751742,752742,761743,751743,744,763731,762751731,
     761752731,753731,762741731,761751741731,752741731,761742731,751742731,743731,762732,761751732,752732,761741732,751741732,
     742732,761733,751733,741733,734,763721,762751721,761752721,753721,762741721,761751741721,752741721,761742721,751742721,
     743721,762731721,761751731721,752731721]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk92 : Good 9 2 1 w92 :=
  good_of_test 9 2 1 w92
    []
    (by decide +kernel)

def w93 : List Hist :=
  List.map (weakDigits 6)
    [761741731721,751741731721,742731721,761732721,751732721,741732721,733721,762722,761751722,752722,761741722,751741722,
     742722,761731722,751731722,741731722,732722,761723,751723,741723,731723,724,763711,762751711,761752711,753711,762741711,
     761751741711,752741711,761742711,751742711,743711,762731711,761751731711,752731711,761741731711,751741731711,742731711,
     761732711,751732711,741732711,733711,762721711,761751721711,752721711,761741721711,751741721711,742721711]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk93 : Good 9 2 1 w93 :=
  good_of_test 9 2 1 w93
    []
    (by decide +kernel)

def w94 : List Hist :=
  List.map (weakDigits 6)
    [761731721711,751731721711,741731721711,732721711,761722711,751722711,741722711,731722711,723711,762712,761751712,752712,
     761741712,751741712,742712,761731712,751731712,741731712,732712,761721712,751721712,741721712,731721712,722712,761713,
     751713,741713,731713,721713,714,762651,761751651,752651,761741651,751741651,742651,761731651,751731651,741731651,732651,
     761721651,751721651,741721651,731721651,722651,761711651,751711651,741711651]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk94 : Good 9 2 1 w94 :=
  good_of_test 9 2 1 w94
    []
    (by decide +kernel)

def w95 : List Hist :=
  List.map (weakDigits 6)
    [731711651,721711651,712651,652,762641,761751641,752641,761741641,751741641,742641,761731641,751731641,741731641,732641,
     761721641,751721641,741721641,731721641,722641,761711641,751711641,741711641,731711641,721711641,712641,651641,642,762631,
     761751631,752631,761741631,751741631,742631,761731631,751731631,741731631,732631,761721631,751721631,741721631,731721631,
     722631,761711631,751711631,741711631,731711631,721711631,712631]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk95 : Good 9 2 1 w95 :=
  good_of_test 9 2 1 w95
    []
    (by decide +kernel)

def w96 : List Hist :=
  List.map (weakDigits 6)
    [651631,641631,632,762621,761751621,752621,761741621,751741621,742621,761731621,751731621,741731621,732621,761721621,
     751721621,741721621,731721621,722621,761711621,751711621,741711621,731711621,721711621,712621,651621,641621,631621,622,
     762611,761751611,752611,761741611,751741611,742611,761731611,751731611,741731611,732611,761721611,751721611,741721611,
     731721611,722611,761711611,751711611,741711611,731711611,721711611]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk96 : Good 9 2 1 w96 :=
  good_of_test 9 2 1 w96
    []
    (by decide +kernel)

def w97 : List Hist :=
  List.map (weakDigits 6)
    [712611,651611,641611,631611,621611,612,761541,751541,741541,731541,721541,711541,761531,751531,741531,731531,721531,711531,
     761521,751521,741521,731521,721521,711521,761511,751511,741511,731511,721511,711511,431,421,411]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk97 : Good 9 2 1 w97 :=
  good_of_test 9 2 1 w97
    []
    (by decide +kernel)

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma tier3 : Good 9 2 1 (weak 97 2) := by
  rw [show weak 97 2 =
    w92 ++ (w93 ++ (w94 ++ (w95 ++ (w96 ++ (w97)))))
    from by decide +kernel]
  exact good_add chk92 (good_add chk93 (good_add chk94 (good_add chk95 (good_add chk96 (chk97)))))

def w98 : List Hist :=
  List.map (weakDigits 6)
    [764,763751,762752,761753,754,763741,762751741,761752741,753741,762742,761751742,752742,761743,751743,744,763731,762751731,
     761752731,753731,762741731,761751741731,752741731,761742731,751742731,743731,762732,761751732,752732,761741732,751741732,
     742732,761733,751733,741733,734,763721,762751721,761752721,753721,762741721,761751741721,752741721,761742721,751742721,
     743721,762731721,761751731721,752731721]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk98 : Good 9 2 0 w98 :=
  good_of_test 9 2 0 w98
    [148688204406042472005251366922,2619010934096978029421042834308836321406643578339342,
     64174678913249858799490536145180616075532956335130623699545227286,
     46997557914569896386266753457563385944313693118561067345908745342931639877086904825180408833376282,
     1439816487656055286885598034820758441596488903453762101648031758,498460498419343452338928197360943114]
    (by decide +kernel)

def w99 : List Hist :=
  List.map (weakDigits 6)
    [761741731721,751741731721,742731721,761732721,751732721,741732721,733721,762722,761751722,752722,761741722,751741722,
     742722,761731722,751731722,741731722,732722,761723,751723,741723,731723,724,763711,762751711,761752711,753711,762741711,
     761751741711,752741711,761742711,751742711,743711,762731711,761751731711,752731711,761741731711,751741731711]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk99 : Good 9 2 0 w99 :=
  good_of_test 9 2 0 w99
    [6332379880165729437226538242662620134950274150001939877227772701205195657230,
     3171853114593232682036919747484781896870808048210162406780280123593708799125917975900442887971530904158637043030779586413051012591227004467464536090,
     216716159707631855673237306174933468322027841376791501274210824104570670432941527508211055355428462254700780845733671391557370246165926135468623274181277354698767026368331981217335760390512836642,
     26637883590985518595517449940113594567799670716930858365015428526144138384865318003946676596330868388401793687038729570186607509964744253245009811169208157237793836504906083209738048835879519490106523678,
     9336667258188904493990038631084124923327439643746299287233258636768693614936536638992294779969559416759722806046261687279124400970675423616685652782130713469674014462581576087896102,
     1441423425700314277161139996913099604199011106447544881598431246,22315377340308223495464643380767927539073040,
     22315377340308223495464643380767927539073040,617867678017581760945884424505177099897987344341713197192970254]
    (by decide +kernel)

def w100 : List Hist :=
  List.map (weakDigits 6)
    [742731711,761732711,751732711,741732711,733711,762721711,761751721711,752721711,761741721711,751741721711,742721711,
     761731721711,751731721711,741731721711,732721711,761722711,751722711,741722711,731722711,723711,762712,761751712,752712,
     761741712,751741712,742712,761731712,751731712,741731712,732712,761721712,751721712,741721712,731721712,722712,761713,
     751713,741713,731713,721713,714,762651,761751651,752651,761741651,751741651,742651,761731651]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk100 : Good 9 2 0 w100 :=
  good_of_test 9 2 0 w100
    [2495872196186959955698260153506727946,
     198469247731493003830464794006577048033874314689538069918413812333325847337929743774541643418108699374033558056050081080639623949682806493465722199223552698297777716719235632833033241154233040930,
     6332379880165729437226538242662620134950274150001939877227772701205195661326,499758572633977159255067745820084234,
     197700133008658919721438919083696592796076339405395444419902079524922889236892524997145252697921154647902151712982655478799799619736829982]
    (by decide +kernel)

def w101 : List Hist :=
  List.map (weakDigits 6)
    [751731651,741731651,732651,761721651,751721651,741721651,731721651,722651,761711651,751711651,741711651,731711651,
     721711651,712651,652,762641,761751641,752641,761741641,751741641,742641,761731641,751731641,741731641,732641,761721641,
     751721641,741721641,731721641,722641,761711641,751711641,741711641,731711641,721711641,712641,651641,642,762631,761751631,
     752631,761741631,751741631,742631,761731631,751731631,741731631,732631]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk101 : Good 9 2 0 w101 :=
  good_of_test 9 2 0 w101
    []
    (by decide +kernel)

def w102 : List Hist :=
  List.map (weakDigits 6)
    [761721631,751721631,741721631,731721631,722631,761711631,751711631,741711631,731711631,721711631,712631,651631,641631,632,
     762621,761751621,752621,761741621,751741621,742621,761731621,751731621,741731621,732621,761721621,751721621,741721621,
     731721621,722621,761711621,751711621,741711621,731711621,721711621,712621,651621,641621,631621,622,762611,761751611,752611,
     761741611,751741611,742611,761731611,751731611,741731611]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk102 : Good 9 2 0 w102 :=
  good_of_test 9 2 0 w102
    []
    (by decide +kernel)

def w103 : List Hist :=
  List.map (weakDigits 6)
    [732611,761721611,751721611,741721611,731721611,722611,761711611,751711611,741711611,731711611,721711611,712611,651611,
     641611,631611,621611,612,761541,751541,741541,731541,721541,711541,761531,751531,741531,731531,721531,711531,761521,751521,
     741521,731521,721521,711521,761511,751511,741511,731511,721511,711511,431,421,411]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk103 : Good 9 2 0 w103 :=
  good_of_test 9 2 0 w103
    []
    (by decide +kernel)

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma tier4 : Good 9 2 0 (weak 97 2) := by
  rw [show weak 97 2 =
    w98 ++ (w99 ++ (w100 ++ (w101 ++ (w102 ++ (w103)))))
    from by decide +kernel]
  exact good_add chk98 (good_add chk99 (good_add chk100 (good_add chk101 (good_add chk102 (chk103)))))

def w104 : List Hist :=
  List.map (weakDigits 6)
    [765,764751,763752,762753,761754,755,764741,763751741,762752741,761753741,754741,763742,762751742,761752742,753742,762743,
     761751743,752743,761744,751744,745,764731,763751731,762752731,761753731,754731,763741731,762751741731,761752741731,
     753741731,762742731,761751742731,752742731,761743731,751743731,744731,763732,762751732,761752732,753732,762741732,
     761751741732,752741732,761742732,751742732,743732,762733,761751733]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk104 : Good 8 1 0 w104 :=
  good_of_test 8 1 0 w104
    []
    (by decide +kernel)

def w105 : List Hist :=
  List.map (weakDigits 6)
    [752733,761741733,751741733,742733,761734,751734,741734,735,764721,763751721,762752721,761753721,754721,763741721,
     762751741721,761752741721,753741721,762742721,761751742721,752742721,761743721,751743721,744721,763731721,762751731721,
     761752731721,753731721,762741731721,761751741731721,752741731721,761742731721,751742731721,743731721,762732721,
     761751732721,752732721,761741732721,751741732721,742732721,761733721,751733721,741733721,734721,763722,762751722,761752722,
     753722,762741722]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk105 : Good 8 1 0 w105 :=
  good_of_test 8 1 0 w105
    [80672220792985267945516545639371341646568728291889482106348699701606962633524644287818567169088576723658330651677938937165669469059397065563989772000778609442618393053170741,
     1885630781386823000257839678796256265879437763031130109654829992413703307950835334044355625621467162341989117067294,
     4943458783769835550619903948461860730587631886125761860302227608081231837381696603069100556542456452289720027126250019542860184881344303294256671318830403851313,
     887677947097295684297181547196457647428319773748391184534328253117430405432137627716084881857386622869001986294479851052,
     4954353921240564793732801802613504238424399926276128585057114338344998122378155651659900594555333029031548981444427601755735642476340516225054,
     2723188370970109443093702348551529351795136144130217363781350368933173579797707003882076965254818683054358979984047980665873207350557510605753127746172327135463262648461385636249638]
    (by decide +kernel)

def w106 : List Hist :=
  List.map (weakDigits 6)
    [761751741722,752741722,761742722,751742722,743722,762731722,761751731722,752731722,761741731722,751741731722,742731722,
     761732722,751732722,741732722,733722,762723,761751723,752723,761741723,751741723]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk106 : Good 8 1 0 w106 :=
  good_of_test 8 1 0 w106
    [11207676455804404208039286497996478902869555087058856204202404801175436961715103696011666984,
     784771818117060003578880855446684761960105504988631881762951048345491396538120678025274637596171529905962991012947119422544655164913651258462850857415681445569129646975816924432842688825797247010,
     1268149059233485790657085955542659295138453555124867406836399411660814147984905319269942488000513818330108624983599518288547332942292917159117953231458549968223327541133342,
     374389905759856572159685342362113766195376563421200,
     14245205987778339244508609903695515867864338714122519565541141463821047507412058148,
     25507015481898788083090824651825312566241436717747090703156677264830795862540370810801152217497207568577145954394151010303028204702429284537562153443756195991849,
     431606854542186305297875957455720140811300838362736183551642506905109789318210703998921486205558906711216268939159468145721909582028115735224175780161791216719508104663658193434727794434748737109662908660153135095950359824415652863627232562,
     17444166123675697722145908058414488116529380933841111518339895731297614889614199749027390682766430630989536784305966808280545034613358889,
     6291460,
     2191384059714653960071814061896493138335889196907954642773810942529491286457143946474046780303713065071571087964502347733793966619948918833182]
    (by decide +kernel)

def w107 : List Hist :=
  List.map (weakDigits 6)
    [742723,761731723,751731723,741731723,732723,761724,751724]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk107 : Good 8 1 0 w107 :=
  good_of_test 8 1 0 w107
    [18362489243170140703590026345895267104332388002909772619157363512924336532506469153975416551892089996567782702891139124,
     44450885428938343664959234471636725504487894475327147322016386528928215399451353686153811409919028415276309815849606433434595491873,
     31313355583528297900926529958617114815941756641998164424100722363812202408249097032124269734875763290121980913971137414779039241356659036393723875309839580094897012212044260438909329788928666240985587446666057136914966353306938423349916813230141,
     205388503441855274984008291981057171799966727118010119290729104986540869269659263006857818261159972,
     153863711801574166564627814768446128270180625131955387710786215906908294963496457613753404358584790156498665744729775337752447037146532380411548468320840243686672739086230054357911967464105683302575630133130952757,
     180922112911898569875013194533478359164994262968516533515429077754222215240566534695240734598242954123335612281610642461139100762141,
     16002526217853824210692605311627473930560507248384798923184206566220216397521118172025339742392569073883865901980484260828852924854304809,
     286240432156671171123132335480139788442593857588529196794810899307524198573655320132706263124392640220347455625464922045415466,
     6288172711232171944496504164345094346978057922142078590182783693103264466847785854316490133286726168726607159099878470447810737762589676535838]
    (by decide +kernel)

def w108 : List Hist :=
  List.map (weakDigits 6)
    [741724,731724,725,764711,763751711,762752711,761753711,754711,763741711,762751741711,761752741711,753741711,762742711,
     761751742711,752742711,761743711,751743711,744711,763731711,762751731711,761752731711,753731711,762741731711,
     761751741731711,752741731711,761742731711,751742731711,743731711,762732711,761751732711,752732711,761741732711,
     751741732711,742732711,761733711,751733711,741733711]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk108 : Good 8 1 0 w108 :=
  good_of_test 8 1 0 w108
    [248220976966935606502630118607815267837435935537988608697118767979254024448013168122988185370842096769280464725242074365989,
     22315377340308223495464643380767927539073040,
     2376459041208430182987508264676445383899300107360142787942086076194908188000571357492767163721924941120012321,
     581090742023993260596807182726804844942537118535027951865154879389039433704882427841768844526092314,
     1330100139397872894732036792085643280,79277728472868537389706903568,
     3986470395102600670097571167093874308614378157312934009347495823133481651657116577955873,
     8808396849607071076577663420223864086142993856934601367969748799370436599232922838707892749708598418243270284401458894787245535280915023964402968528268711442217,
     239935712791596834001150651975061546734862511431146619199846513236793466198176729718562357347227620784765688385279092216639458918758553115571868526931952450969401223158130345885318470744431057648846803820199061031223334,
     2262705643128720795299967578865366680147717961950301399950082308568479432066672325175199588407016627606953670407475811730663128725896745320478]
    (by decide +kernel)

def w109 : List Hist :=
  List.map (weakDigits 6)
    [734711,763721711,762751721711,761752721711,753721711,762741721711,761751741721711,752741721711,761742721711,751742721711,
     743721711,762731721711,761751731721711,752731721711,761741731721711,751741731721711,742731721711,761732721711,751732721711,
     741732721711,733721711,762722711,761751722711,752722711,761741722711,751741722711,742722711,761731722711,751731722711]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk109 : Good 8 1 0 w109 :=
  good_of_test 8 1 0 w109
    [10704385340542865169372360381372031878641263052698670211117640356505174607191701718737616936,
     13219886607960508523267497224956247882365089478652418315166357335948534409317540563922562624018971783249463392112542213268389343020095418144039291597051810825769,
     52996008385104706748793687995613521512698625802705210481517851738883881988821447513596665477335529586677795593410004054698869083704456631350573444104225,
     6281220317152757840142627480843132872033330805854902943760,
     16353746060480504511179718832637640484482303024298299036039845377687535775325524518163300622629810756937860046960062241205148020920702176091450780410309022295168337393541263398110536663081,
     883487141013359973332414292860180194854862561075431410724000704477011988,
     7164539968408157284069319747932829886382368423488837071142013380260088132000041703274144753042370857354106170704167014282837365934468849829334333227226078445106282414618212936974374,
     397136390157244390111516556356807082130072067204842119324723616497334765270515520965086260625233730489969331845551886587816815711480045700040963098738974102190289710484801068634258240027741599181801527367751927223812134,
     22315377340308223495464643380767927539073040,1427334804997083938163854655032237293216997396]
    (by decide +kernel)

def w110 : List Hist :=
  List.map (weakDigits 6)
    [741731722711,732722711,761723711,751723711,741723711,731723711,724711,763712,762751712,761752712,753712,762741712,
     761751741712,752741712,761742712,751742712,743712,762731712,761751731712,752731712,761741731712,751741731712,742731712,
     761732712,751732712,741732712,733712,762721712,761751721712,752721712,761741721712,751741721712,742721712,761731721712,
     751731721712]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk110 : Good 8 1 0 w110 :=
  good_of_test 8 1 0 w110
    [52996807552733587688232341952979779222605635436830016111235056726022924851579722822385371782785284048509353178714593982341987918777866649997554521800737,
     342193132164879280030673830080921206796,
     12325750064680479093717518857109644073740430273045435670061980451387292908864014696616381140173340245859427177281387772036448652374753143105836205767090896633897,
     1305363205585019226191230125735948,4979565450992657570614738956,22315377340308223495464643380767927539073040,
     4971122081154273400550670348,22314696775574381618537716631553064002650128,4977147599353428312265326604,
     20105916810248155074047111450214202760943754138066433045457967245448030404162794528433185920546343540842153161556462041870712724521]
    (by decide +kernel)

def w111 : List Hist :=
  List.map (weakDigits 6)
    [741731721712,732721712,761722712,751722712,741722712,731722712,723712,762713,761751713,752713,761741713,751741713,742713,
     761731713,751731713,741731713,732713,761721713,751721713,741721713,731721713,722713,761714,751714,741714,731714,721714,715,
     763651,762751651,761752651,753651,762741651,761751741651,752741651,761742651,751742651,743651,762731651,761751731651,
     752731651,761741731651,751741731651,742731651,761732651,751732651,741732651,733651]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk111 : Good 8 1 0 w111 :=
  good_of_test 8 1 0 w111
    [1540,4979565450992657570614738956]
    (by decide +kernel)

def w112 : List Hist :=
  List.map (weakDigits 6)
    [762721651,761751721651,752721651,761741721651,751741721651,742721651,761731721651,751731721651,741731721651,732721651,
     761722651,751722651,741722651,731722651,723651,762711651,761751711651,752711651,761741711651,751741711651,742711651,
     761731711651,751731711651,741731711651,732711651,761721711651,751721711651,741721711651,731721711651,722711651,761712651,
     751712651,741712651,731712651,721712651,713651,761652,751652,741652,731652,721652,711652,763641,762751641,761752641,753641,
     762741641,761751741641]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk112 : Good 8 1 0 w112 :=
  good_of_test 8 1 0 w112
    []
    (by decide +kernel)

def w113 : List Hist :=
  List.map (weakDigits 6)
    [752741641,761742641,751742641,743641,762731641,761751731641,752731641,761741731641,751741731641,742731641,761732641,
     751732641,741732641,733641,762721641,761751721641,752721641,761741721641,751741721641,742721641,761731721641,751731721641,
     741731721641,732721641,761722641,751722641,741722641,731722641,723641,762711641,761751711641,752711641,761741711641,
     751741711641,742711641,761731711641,751731711641,741731711641,732711641,761721711641,751721711641,741721711641,
     731721711641,722711641,761712641,751712641,741712641,731712641]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk113 : Good 8 1 0 w113 :=
  good_of_test 8 1 0 w113
    [46156939614893249509969993007115415001874775717984636448438902214552233052280761917348191343077237872142369,
     41721997244722706379557014600406325924202556198126332396397923990818509486559320136443861831799873700052014237899821154341,
     11222341293787213387042962476246015748182454037275074967966156640132513185402998583163140406061282749181721892507315484228809916449,
     52996008385104706748793687995613521512698625802705210481517851738883881988821447513596665477335529586677795593410004054698869083704456631350573444104225,
     6281220317152757840142627480843132872033330805854902943760,22315377340308223495464643380767927539073040,
     1427334804997083938166810856453319644791136276,4971122081154836094954506252]
    (by decide +kernel)

def w114 : List Hist :=
  List.map (weakDigits 6)
    [721712641,713641,761651641,751651641,741651641,731651641,721651641,711651641,761642,751642,741642,731642,721642,711642,
     763631,762751631,761752631,753631,762741631,761751741631,752741631,761742631,751742631,743631,762731631,761751731631,
     752731631,761741731631,751741731631,742731631,761732631,751732631,741732631,733631,762721631,761751721631,752721631,
     761741721631,751741721631,742721631,761731721631,751731721631,741731721631,732721631,761722631,751722631,741722631]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk114 : Good 8 1 0 w114 :=
  good_of_test 8 1 0 w114
    [1676057826008022040994636300811108380994386705126432962560763084663045469933350593341028366663608897370088280529087121346535007420465470129395253772322659889,
     468470027582188784134229968134036475133037107891184084367512012179728250780676005581481880459734512695774293505791689609786898373181197678763715444948562910542403303454976141827075456339927818468882662524297556840622320575537,
     1570095587745830738952131986161961291838633606382774340451111662075075870518133927919255358010821872270577244376197821123658595867599418967377840584356874078504228919607326,
     10332795072242773416512112030484750594645266947640533695793829863057743010935132571696410449547981312179272399189866184730,
     91443967954456870616801632679390101343807001964172102695378740178211947706033407017753508779538990145984859671959514043040870683786449870814483264145165000174780233695217294224466708624661061361438360985597982192208476917120146686148141451114095962300485170683184686,
     402653188,13944390866446590307196442894337170889985096044377478158992731887251700461939478686854041929805994540,
     386104202051413991169412648903130421254466676821841334024427199839643798554174534830916387226396971868301355372184642422013908887313981878341548607283276505670850879120727875335184879100836338529482450952460063303794726,
     362333580848157268043426414948130517804426899532169071942742768031231695049583030026956799900844640676936558544645030615256446288334676099797067112215671906329220953931806,
     374389905759856572159685342362113766195376563421200]
    (by decide +kernel)

def w115 : List Hist :=
  List.map (weakDigits 6)
    [731722631,723631,762711631,761751711631,752711631,761741711631,751741711631,742711631,761731711631,751731711631,
     741731711631,732711631,761721711631,751721711631]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk115 : Good 8 1 0 w115 :=
  good_of_test 8 1 0 w115
    [154058064979861048154499663107271696132772632707965342354270116081120334523599311516170909876617252,
     32673487878252921636685442627150418913794071859607245031227878453944774542710167903835121861057668881749947886652892123320140867213949842273688829916473663825424934795294548666453465556521,
     2898434474498174475180753485532449155810579968206652237780558910860411639953019296849029380850309919039140883226806383561194136062819002750322915234786134386183779589080101,
     402653188,
     524391385502314317054683630438910823193475944075265118663697738662040995529692852745854549517647715681038958970185297268298691981041702656406852225581,
     5716493725982653506514888684196376407930814243538587237812666402271712334937847734826083981061224942521135362014788669126878688475805634265118,
     1089928444903482958053383005312361829209371764290275409129217690636834459668178459649820404566047160793247094155922440748,
     21829773579526912197267855412409887795001733131276986472860501420194835890343176421757052920738007991203294770179069546629016563876768984454738245841663402269237048719241547265870745582633,
     99817293600645407096165008421168756137115017549965192292176864270188847961204811172895359194750215201201486431660364159963013054497]
    (by decide +kernel)

def w116 : List Hist :=
  List.map (weakDigits 6)
    [741721711631,731721711631,722711631,761712631,751712631,741712631,731712631,721712631,713631,761651631,751651631,741651631,
     731651631,721651631,711651631,761641631,751641631,741641631,731641631,721641631,711641631,761632,751632,741632,731632,
     721632,711632,763621,762751621,761752621,753621,762741621,761751741621,752741621,761742621,751742621,743621,762731621,
     761751731621,752731621,761741731621,751741731621,742731621,761732621,751732621]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk116 : Good 8 1 0 w116 :=
  good_of_test 8 1 0 w116
    [14182451871087776171116738397010249816164275513640991652822845980142372636767226491016682527302455838556554571320876409310489467757550808608455673922902365582753324158617828497183454795817,
     883487141013359973332414292860180194854862561075431410724290975546474516,
     821271634595465767950253120532045043356333652576282824771289575886860096714112013055181458013344527127557967809248470268140381182928688640236596073626803753445649912438474609436778808211943718946,
     13213539440726777475828183999274091334388438919108626978847519224726792107890816404423096673017495273427396526577400295771480009505829757471182702862582427547227710818386440670570317014922943216790186421384356110830245399224587847969445660581048936034359181350,
     48722255382242771220120649749523104036681316959505604205371899414535454825631682640714320725956800708180126444423413394599770943591611202191763190835185884336625236602196825473069,
     1305363205585019226191230125735948,22315377340308223495464643380769095770177552,18963256285498910445580,
     1305363205585019226191230125735948]
    (by decide +kernel)

def w117 : List Hist :=
  List.map (weakDigits 6)
    [741732621,733621,762721621,761751721621,752721621,761741721621,751741721621,742721621,761731721621,751731721621]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk117 : Good 8 1 0 w117 :=
  good_of_test 8 1 0 w117
    [34866964620179324468478229600884735646459266070443929204145857928564156003628138624007932655790410408405762769394277118424209088158764670403293438429380665076951612,
     468840416754989285112696196256604707876478949759767774476951058440833999705503616959325662011624852586655030196331970605842598244232311660046577237619819121183037406272057849868951334207859454504082651515487819742314534,
     1147374890618835461001696838191393711573404292093331831037742459659301849290766433446075842622376336526983479685341051911340565604602194794699401050990359158156276806254622,
     4797825033242809161073242987200325392747532152616671066981848984533317480069075514370710792633141847143086796990186675901754632002215771073997172329524926732969075206385193200548250280524207037416842056643662623081345124566533802338286836984873552457112110622777,
     209548195581578408774861106504126844632688561333211791489359596570538595927436050157835457835328619216576013126074478887234754231505748057281577904767005,
     222576524121536204992185357722835449833205899921402840309910920164912170373755914189221669965414948,
     2157140498386681626439097819160810810796461683739095994475676296219223512841220178698963397710983321365550855345203345427645012285103395203548156642325808481467538040083433648694360644530529073,
     473107565551849499326936534136098047808672031844926773899602204615234428815661160338518424055785515625797380361747113886056076995786559425109293077037,
     142661350970283905915200639247183985007157271782310084987610045655968816586247331234926639269821427856876263573137801167214922211872816966113206050449760836255941012336015310893,
     6291460]
    (by decide +kernel)

def w118 : List Hist :=
  List.map (weakDigits 6)
    [741731721621,732721621,761722621,751722621]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk118 : Good 8 1 0 w118 :=
  good_of_test 8 1 0 w118
    [154258313761525776786363755926596065888571604934091555751713299113315312664536471230200290727701028,
     1963581327747417926686398839550270226017853437288601705483143482479612054620079546550105569506004322193502633216597638642389621727000234616689096845561724766070127006003139632,
     172562629708354616726892934669167437993606997353990773839218440689323635504322162162504957313000894333593079897374369891421599730977159930407947401192223305521395630108118691134951640543627848675280746265963887696050582446366816254158767405,
     89703876438230113984360960512733008831184908,
     903394998969272928136207487909757251399579774014620807338250355587939345957138392504843795636047722640518495397169648150500554466695642355405482392561802598190961071813927814033256938709092270114,
     1932410729711003564328223806989025988905869370716472570299789276457624087574117747118645388281689274563863010735499259067205817827485832778123357848406282386044875945934878,
     1539891003401953886574514976352498542642774378582024085609066677201495490423399681080569811863351823038201681714800303169766019761704982337276659245479608091109706442997790]
    (by decide +kernel)

def w119 : List Hist :=
  List.map (weakDigits 6)
    [741722621,731722621]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk119 : Good 8 1 0 w119 :=
  good_of_test 8 1 0 w119
    [1199339057611451766760133179690355005527693298013118106288501021207050358087221211446192882351163103122791051374327585042376083882665719163488436261,
     2626880634106216176300383986627333326495608688631353219710785687626816808460578424765347676808607802234568373919800559374326827151201295948037922438374741266762587575877662,
     15594329388996339585364650307650524510195910417919213261727671228915305990551727801301258260652151802401209542772276719666753807615625155571987846525328900139782137832003874562673099841470505,
     342193132164879280030673830080921206796,
     4475909136122357466930608577318763175970524957723057466432660230557647040163372257181728,
     1831258198294502019246356623400108042,
     2385328604056000017205959150042663465391236299317739248130540748411180647611451108981675669327638913531691060750552328098610606921640451242769338091837356516335099467661342,
     99818649426437397869268129296766626842343679259809706141043961438208480587360431065191766624099486190085565005175129053658443939873,
     1305363205585019226191230125735948]
    (by decide +kernel)

def w120 : List Hist :=
  List.map (weakDigits 6)
    [723621,762711621,761751711621,752711621,761741711621,751741711621,742711621,761731711621,751731711621,741731711621,
     732711621,761721711621,751721711621,741721711621]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk120 : Good 8 1 0 w120 :=
  good_of_test 8 1 0 w120
    [2376351533460805642274293578443519839768613203148141041610005695720253171418644501957485899287001038429814817,
     1093798568644523743521613107540289638493556989082944264616069338269528816289547338905520762827833370,
     22314696775574381618537716631553064002650128,
     7001254519990251015605201792340115662782612298373945973143586909420761690261460570729304997818148061206,
     134692672710841106797668933141044551598570088213453615223308170549136054910233777464381406068072824916632750873817680190093803096814390172742494073000914301619531624946312185389,
     1449314048053476143513951117786781352517850470270280454250574484297826913711002660049216526878528190119035571932828295700517675370501936029492739373694489848459078815186974,
     104756494250713899496855779684928405855211321196536435691549204771111782451387226943479253964566328588770178859792613038669920055185340549959787095261217,
     89703876438230113984360960512733008831184908]
    (by decide +kernel)

def w121 : List Hist :=
  List.map (weakDigits 6)
    [731721711621,722711621,761712621,751712621,741712621,731712621,721712621,713621,761651621,751651621,741651621,731651621,
     721651621,711651621,761641621,751641621,741641621,731641621,721641621,711641621,761631621,751631621]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk121 : Good 8 1 0 w121 :=
  good_of_test 8 1 0 w121
    [209509791830912275204725592105814922292503346486385954028721562376634195578780994659429780908254647393265579930983863322351846074545572223934432530137121,
     377829377967019544626343169495053429911132169202042986654667119075872632880733086254019092252149254797796299838835888468014111659831318024075826454010685556263888443615704276962380187706650402980036489401577547287232550,
     342026978665406165546560854198386163724,
     37969562448572260539329211414222062735846872040836822300741057478982027635957396952440122918077200701771963232129943139656183278795279606060501524076167909497685251823876479452635781560560388005095931934,
     1304729380284905111490481774133260,22314696775574381618537716631553064002650128,98308,18963253189265575673868,
     1304729380284905111490481774133260,4977147599353428312265326604]
    (by decide +kernel)

def w122 : List Hist :=
  List.map (weakDigits 6)
    [741631621,731631621,721631621,711631621,761622,751622]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk122 : Good 8 1 0 w122 :=
  good_of_test 8 1 0 w122
    [26360823014901541392914516070347958388167445390600202752654336988799041626238438976902492235113084430590043728194943747364192945208667419966634872562052901143593,
     921647833879732589236099026307563432444500753650638820721240121150209261523895245621546953958890657135993392313240193510141325700865466473137581758311976596538707842725236678896561822853379391522,
     19227993735269865258143919237491949797830529790581444763969155758234269813682280552456036645459032205566420418012063583002391671624267087628766184726963505429085868750960588872284168122126905274908884694479493899670251524184608218464404005294651701,
     984345937553185903424212963701724326090549512566761277773650922383258014547306065536833458323417470653733023157624173074199982615451238683222876706944602020109698929501944649439676681882954532419434159273118032873824429619770149187901636135198773,
     591952796892662111453090108047728601200334288522544610355653946775090583435983019995390332527549502424486294565694812629168411519971044638313975007244758843662031693993735154483625005303998200761952861409397150046371548756945447413576902727718152747964161851441,
     2469238883369489102828093978576774654538811765773712551577846371367690015351445206965295731075039227298534047886884,
     6152959246327700111683443490686801461871651508720546340684937159954509351068653255461247193376286297734097092879741692108149602846964945216200256021852395660418369978405,
     2898440000963879692041144261459444161225760113592461646075572897299992598978005848925205119957837320306463414760032723900577061506883210210415528081818316950443809915553317,
     245807869219532712063561265920470079669525832650348245763963687453290497878239803169353901568172646097473803186606908295185177625485261755459066124298562993937796157931557,
     402653188]
    (by decide +kernel)

def w123 : List Hist :=
  List.map (weakDigits 6)
    [741622,731622]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk123 : Good 8 1 0 w123 :=
  good_of_test 8 1 0 w123
    [640336506129137552682918966812033545068182965364376413161330688459166272466812553712950543246851379035989101547398630686461645851437352307981345493754002933469616222636176662069293,
     239014237111364787207250331342405589946082193003568424932552423552724455899038474721434880990934801192169928050674945805239833605465183804683113991988471952048162,
     167044584447220864302813032208921980783665499132860463484413227798282589893067538450,
     2463227201311492539761196859226372342248981905481024439985435860665139494796211852291598869536705343818719209455645,
     342193132164879280030673830080921206796,
     1399327217334533269612749087553737250117890340202468944157468054219933082856531271919579338982300527337914920432321258522350741150641146519644935205,
     5787792357725063585026003258125856996335901416364764876850446416205083570825231957053622536919773765015197868882241299330554725149345377681438,
     1380962235839707760988573463721719879117761532546174063576545820709268888800568077482991775076671351929150014316957473791999360775060739094997784123437,
     59834049975647369291100696512712123405524231676423643200409556780008968574646434863762116789893094491403430948442246673998190760897774605078935677950356757424808681926751486448189010770594932962197988425966031413,
     1304729380284905111490481774133260]
    (by decide +kernel)

def w124 : List Hist :=
  List.map (weakDigits 6)
    [721622,711622,763611,762751611,761752611,753611,762741611,761751741611,752741611,761742611,751742611]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk124 : Good 8 1 0 w124 :=
  good_of_test 8 1 0 w124
    [8555645890292931292380153585601829363450297928466049217554747193380595971141021220,
     146675711254236828681276855555415929109537613683946431704697061010811163476214908328560417785941929360285692467007991680003811360622437223502870101848918963324797296056578330707014881011470221873,
     22315377340308223495464643380767927539073040,1304729380284905111490481774133260,
     18155889809098903744657173174960811985397080725154902620362686399670842857534824344408444421303340,
     1304729380284905111490481774133260]
    (by decide +kernel)

def w125 : List Hist :=
  List.map (weakDigits 6)
    [743611,762731611,761751731611,752731611,761741731611,751741731611,742731611,761732611,751732611]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk125 : Good 8 1 0 w125 :=
  good_of_test 8 1 0 w125
    [133502851136477265579393028380049055685274818303923342681896665425843935147796012,
     19540461424325814319250199234467011540603003864164548319323475000661936808826116721814109819621691456947874693149,
     15039402797138706590522927645622907331319011059781775564164402554216619442204,77371252455336816953788426,
     133597158444043818736947754938650006720736504373651567385697612912982648909249854387683268900893,
     9997933841795656033457066640711744746236293649078463771775812457447239495527219965083569471278600443858029096,
     2377157665546947927589528489964652325751388463239942388026081363218255474732938235682760125894144218474266696546162779406248186937638913833670813696411838034024617490469,
     29852669978852115360410827226169647164420166935883162286989230476482456846360,402653188]
    (by decide +kernel)

def w126 : List Hist :=
  List.map (weakDigits 6)
    [741732611,733611,762721611,761751721611,752721611,761741721611,751741721611,742721611,761731721611,751731721611]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk126 : Good 8 1 0 w126 :=
  good_of_test 8 1 0 w126
    [99522337766636299425866342239853832747211600150267689534131114395459117949043368989683248787224271050687946262423635202922289116976723197914175467951680136977427862791517237,
     579155692971926856635259326406421804158699601540769190796561936410315046335019273623101269861342790021301217349083084244934701268654567962214999083196227201506867432646516604690389462428248414123082278028675080214282278,
     839527227501594604420088504666951864382844242330241454944064425838066511466298831531724829386984568693115593661815262805050112394996112356843595514252748298278949170462790976131716237776726917154,
     218978173810466207171880910479099760883300195381720639551976069199330861473177928402730556777950152275610051499089558834730299013564245033784692441121,
     18866639491538606720295818141073754860908838675732534128614986104109659029180796554475931689654172716,
     121266008404263201678576838649595762932066883269924833698294742487147908514303981013920692864454317007876359261620567651357696405279411171232699652268245491777570,
     3715838042884480299760761714170856525001680376320421468601460896909286878557131435615813735229107761255927077570214738575495078405314015526942,
     6291460]
    (by decide +kernel)

def w127 : List Hist :=
  List.map (weakDigits 6)
    [741731721611,732721611,761722611]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk127 : Good 8 1 0 w127 :=
  good_of_test 8 1 0 w127
    [364547736250553727671142294421034024149128040153354134140004003373436332032053488532393135257432889642637540756748477039144272665431816268213784517994402483767316967945947771852024744719297168918503887313178876809406112088625,
     45318934519755622570453860878652364363429448544089785687649669417718635239973376067623993406473640273397731162528201270425212091630961567436071420239602899613677572064222343546764370425663607117481443358,
     342193132164879280030673830080921206796,25769803780,
     118849998304760037597426310622794819227030018489059491755397115659076662073783914865307166210130046936080800238220357035870238346896961523079969222101526665517958904404963801133,
     114220646252209212346604507930233774696132584256047740629182002358971903510339405936983189920014196560435294894811503018457566049478539033067346972430652373010552429800594370328147442498556076091768874,
     6550886523841702942653126730700368313682136970613466328356605017542440606898380086952251424407721746757681334352721507041437964420475823264195720099003828605485931619890870518592275383818470935205492353663638045242352405013472495527504484116800412989963983124025,
     899068657919409132272493691941999533786617399657454097651125565647401299321841494109842499016528778770578221466264273557245213540822627272646957750157821144131805489970303388901639082194909913934194768608155193200869414,
     4859056483067794536110681563986071160729592939578965833248549637955743759171084639660631396322059228315515666335979687048508264016424557805598,
     402653188]
    (by decide +kernel)

def w128 : List Hist :=
  List.map (weakDigits 6)
    [751722611,741722611,731722611]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk128 : Good 8 1 0 w128 :=
  good_of_test 8 1 0 w128
    [19540461425166060355492623159039235599289157596798501813510045640692624248344790228662795076627524190858637213725,
     374389905759856572159685342362113766195376563421200,
     34678678815872945473614831561897840744083857497954488731738635169999793028628301036340259287485626712587044067593706565904589940272,
     1191367299433515776911263387968374769313237690053207309824633114230792883126216320077584646661119675964357910918811657029600663467046114593486416294301888365751901632704342176301094,
     342193132164879280030673830080921206796,
     488333698046388233315554958463672289532018203884229425831833949027614617069649103375088379585831896467845536329047827050895735628708569117778133174703595266881034911781,
     188968103114186443968891613692989027056607330075328518858656659487477754228517364704405688901047844,
     4287430012090053488807518998124285452444097478635532667499394452171825358835434568956332665584740376319808173874651562462760924653550747648030,
     1305363205585019226191230125735948,374389905759856572159685342362113766195376563490832]
    (by decide +kernel)

def w129 : List Hist :=
  List.map (weakDigits 6)
    [723611,762711611,761751711611,752711611,761741711611,751741711611,742711611,761731711611,751731711611,741731711611,
     732711611,761721711611,751721711611,741721711611]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk129 : Good 8 1 0 w129 :=
  good_of_test 8 1 0 w129
    [1330059574578665591391188897583071248,
     2260716012640271800786672179518045646997918157895486505524647941406593043445013094113567386680240791312363275485214,
     374378487778314924480636876074358170234285501448208,1303145126519666684531461519900684,1304729380284905111490481774133260,
     534037009484754731130119490728478971324463486476060839105199475504442233314526069985938422508335229113401908392294456561862304037934680243848866522900046436984996566498670610170004691257195642837757899544657325243200246148441417274649518037565,
     1304729380284905111490481774133260,79280146324507766648056385552,1303144855720282949272617395240972,
     342193132164879280030673830080921206796]
    (by decide +kernel)

def w130 : List Hist :=
  List.map (weakDigits 6)
    [731721711611,722711611,761712611,751712611,741712611,731712611,721712611,713611,761651611,751651611,741651611,731651611,
     721651611,711651611,761641611,751641611,741641611]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk130 : Good 8 1 0 w130 :=
  good_of_test 8 1 0 w130
    [342026978665406165546560854198386163724,
     9590011547332906552854980685812475361010127686585666228378503896095706069445590489676034304627405209685852179893399377341616094834695953813026570273,
     4979565450992657570614738956,
     7645377636435214881208340603277699393169618215009744909686833005332583062514029930526314383563660264292248104,
     180228945488366159647771592896606700612889545657299494906237311794055154809184490529061537152922680029900990923594406397014400040989,
     29852669978852115360410827226169647164420166935883162286989230476482456846360,498460498419343452347934846876649482,
     22184237112766569253033542726088043674116292083361848483463782223571666191784301075303805246538092014232257657623708474023551457825]
    (by decide +kernel)

def w131 : List Hist :=
  List.map (weakDigits 6)
    [731641611,721641611,711641611,761631611,751631611,741631611]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk131 : Good 8 1 0 w131 :=
  good_of_test 8 1 0 w131
    [2002891630042711293413970673492975007468301125316202711418336261603916337110271741927968,
     17464886741453181281710204809283837234670722155336515122760325990941437568175344248684728514626183937347500211353460072764438806852900136105571861187690733471966024688021203476604082249257,
     52780570583046857314624359703812365895155977146739106791028490465042708723594828708015543595664006352033516150508103558107133708067799197177958899150254855079779451322189624239790706115237233642507590550061,
     402653188,1831258198294502019246356623366553610,
     444849608935989800492650838808371850778168223036963646214926704017275160258861349834260338226639964045263701520482100364868973219307536669202323619945541114906271675222465657248998674136998871074,
     1230374041243138644952098708092529531673395886993454348755253569190215971417920109145150291368220459317413782815666348115243942134811586880907885606234249742229596944662558,
     22316738469775907249318496879197654611918864,
     890486421781366077469448989568944844083546546040343050909408199265901955721169455449324444089242551390406844165719209872698418899383595837385126018436583939802400679054709375343828246725949396395436396608541209257070438613237996739738355253,
     402653188]
    (by decide +kernel)

def w132 : List Hist :=
  List.map (weakDigits 6)
    [731631611,721631611,711631611,761621611]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk132 : Good 8 1 0 w132 :=
  good_of_test 8 1 0 w132
    [766733489077506347475012364574778917488029897873179528128994674024712248506454533367811310141696757204639384071226015276,
     1570397044835110547576224426286929474205616478944854410877270175336985868300562272603594373714946691932145881106683762163734,
     2272838212631118699585260315193981873736435503625937704983208571502751331790419915696855386204115895839930035710676112574690249117751110060439568410,
     402653188,
     122813082478104842235298303274826010692355966193919555969774332618797411455734079532773424597496165965142427020672071662290835336597486335554919957361211335431423068042956947501,
     6053416845861239470345720157832603585416959264543769938054003266521321570411164128491515904469310352476559399385119207095267006506938479959866853614028301900412337561883440886302418488441849397605723754495234390854213288230291107419036129310505562682359486372950585,
     22315377340308223495464643380767927539142672,4971104741146164218180993036,22315377340308223495464643380767927539142672,
     4971103855703574580029341708]
    (by decide +kernel)

def w133 : List Hist :=
  List.map (weakDigits 6)
    [751621611]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk133 : Good 8 1 0 w133 :=
  good_of_test 8 1 0 w133
    [65436396851116115389658368351796667336718070655365912705701571981523495952809553771250029759437745726206886651494928932006167578453141473546616205412369475074597585405719238866894022898048097311990514126915533102031772652089,
     253725645952127883701074514600662038232365850345940062350641813620687192138275243900103606738151899529567925532768866492818676374139379373174619329980688552674680507714008999147999112503108598590590585444580411742886438,
     374389905759856572159685342362113766195376563421200,402653188]
    (by decide +kernel)

def w134 : List Hist :=
  List.map (weakDigits 6)
    [741621611]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk134 : Good 8 1 0 w134 :=
  good_of_test 8 1 0 w134
    [666100765251818590057066853669075696082025982491287630033383227273517616559151192976232300361571971702120327713910207020,
     122893657378230767956724666232205152358500362,
     1137144821084065834679395207616431480210177590906074622760429661257287741921781345273323388159362746708694343531307511465389124251363282723032883928235512466833322934322715754342362762384050525300845924624250420078558159776538161,
     538395296783222157969671419035896285911734179956117786040903035746059534594200808159182937535559148449915096227259768383042948084975052786100109259180859644684819172844514972873013138089190752290,
     342193132164879280030673830080921206796,6332383337778889499296091908707306417236411469268824914896892919624692137998,
     402653188,342193132164879280030673830080921206796]
    (by decide +kernel)

def w135 : List Hist :=
  List.map (weakDigits 6)
    [731621611,721621611]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk135 : Good 8 1 0 w135 :=
  good_of_test 8 1 0 w135
    [2502157535823270658441368222445645463594930943720703275604626506883258645573261133359136,
     14743358236030930207162727857487498939496285059149035325765267050910072448083387238197186993017800295579233136198966048496116554135485198368798,
     720079271027856410842170004055973776216156690364673253253145934041531207642109853653148513281292057205371081136528990381906946960154827132737897920523811361726233652,
     1743572098393631182330571958505885084059705157734694700321736931250959820574811103337084928333227698626302740560036144788241470132649349105171019869206221692310399238537246,
     1304729380284905111490481774133260,
     807639019186051885872550354846903037095165703276497840749234652763510413091703239854152512887067893681533989368760153451726652384656998450065038618577196059677478428344350,
     4971104445995162546722619404,342026978665406165546560854198386163724,
     1175230813070109980774050743423014270271328851702472324351815946908566205299448656015291230004323267906566162699187834160936731561553057665384485,
     374389905759856572159685342362113766195376563490832]
    (by decide +kernel)

def w136 : List Hist :=
  List.map (weakDigits 6)
    [711621611,761612,751612,741612]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk136 : Good 8 1 0 w136 :=
  good_of_test 8 1 0 w136
    [1304729380284905111490481774133260,
     18491472575533105985265964321681373507602248592756032902419753471726023695240180334932447482137923448471585,
     22315377340308223495464643380767927539073040,281651070439440,
     4697407828774628182146219496829923859263558250543468486451970970299751883383049266528096286733559206183436321,
     6916809697456862499334784833819540291532065181057355707223644017884424341452661154672708717425327030706941875716126,
     1305363205585019226191230125735948,
     202732229382215507966561313037217226513903734823681094511058628002398130472720470489434336851850187982503292725805706970888205079365762747990053,
     1330059574578665591391188897583071248,6291460]
    (by decide +kernel)

def w137 : List Hist :=
  List.map (weakDigits 6)
    [731612,721612,711612,762541,761751541,752541,761741541,751741541,742541,761731541,751731541,741731541,732541,761721541,
     751721541,741721541,731721541,722541,761711541,751711541,741711541,731711541,721711541,712541,651541,641541,631541,621541,
     611541,762531,761751531,752531,761741531,751741531,742531,761731531,751731531,741731531,732531,761721531,751721531,
     741721531,731721531,722531,761711531,751711531,741711531,731711531]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk137 : Good 8 1 0 w137 :=
  good_of_test 8 1 0 w137
    [131247591631950137583294199569452745387789770193650863454402076153980966584509312925896900242512190517803970104936011544780077351235623783761991725,
     10110302951645853662403540751560845827116581529845774,1304729380284905111490481774133260,9444732965739290493446,
     10642492881060832840510143203010546159665333522676602197839391525870189600,
     145956718832325403271760986864633818696411707433027118531371127558855240020345849847964116655850086617328083302174422281650179860802757508660917892357293586761540649320288943192109,
     1298661879931502502116127141889976344003395376674324290950153185151745399988482932985712892385711951540390535526617668275376237623964640866539854373,
     22315377340308223495464643380767927539073040]
    (by decide +kernel)

def w138 : List Hist :=
  List.map (weakDigits 6)
    [721711531,712531,651531,641531,631531,621531]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk138 : Good 8 1 0 w138 :=
  good_of_test 8 1 0 w138
    [43987425328044971383190113549856183221051661239749752392666839048533718904348,
     2501479675764119501760437573122153445931438175730786626915325050096711273448293320273396429676608356059002163215389,
     77638643732927053157160962482573330698068050448743409566825585928232110935136313964547465307365401265451325752683701603876188551201,
     33404374445953835809959277986194873699375388261026251625192805963490780102333506721986671965257551050988519721117149937055834519073,
     34077496875591884015316510693692244622549752502624199112272933785435858513927584855070496092387600655642001364898474885291702055314461]
    (by decide +kernel)

def w139 : List Hist :=
  List.map (weakDigits 6)
    [611531,762521,761751521,752521,761741521,751741521,742521,761731521,751731521]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk139 : Good 8 1 0 w139 :=
  good_of_test 8 1 0 w139
    [12259970441256226419198906670899566590901203315167871000,174267107159385610601180720830994295294986,
     3213888348856451897351502198518685724693243390510481870436366,1330181269036287501413732581090787344,
     33315528523748426391047765866785868837860166251446134071213260895720413060799055004555064636314514763256583355793028537997647355937,
     4971104150852605400517183500]
    (by decide +kernel)

def w140 : List Hist :=
  List.map (weakDigits 6)
    [741731521,732521,761721521,751721521,741721521,731721521]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk140 : Good 8 1 0 w140 :=
  good_of_test 8 1 0 w140
    [120182645573614882518370641452919253278347562664741397874143806885067754211581978615414905970380836,
     5334893572549727073682981076707632806192577329365487798077006820963692093630788064494482364139993938569400935451592203921827951096201491003446009065262351115817455438170353087032,
     3623040782930484596033078481666661711941321543010848820127606380575059909342576936808460411883328722132709792181949806357456940329645232548250714647857466050463150844719141,
     2844296080924028362500790256570588261250508381972013518382717993831902434333518077874396886461061493775492376306062402013348081851176455649785579993504010988111681042469,
     6281220317152757840142627480843132872033330805854902943760,
     55708028081783760340955365421516372623639847329817574498275676774061878401201002485155705579521631930107711380035231855999330864463793960911956562392751531027635145155669063926171181816535593,
     2713877091499598330239944961141123014535587129200672250994714193767245545486,
     2097826076924158202242256855723634971469091575627299797884581579491845385823406271101884373959819554808769635013442392869718437956306526450586803237,
     2713877091499598330239944961141123014535587129200672250994714193767245545486,402653188]
    (by decide +kernel)

def w141 : List Hist :=
  List.map (weakDigits 6)
    [722521,761711521,751711521,741711521,731711521]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk141 : Good 8 1 0 w141 :=
  good_of_test 8 1 0 w141
    [10456488827380081305568854118574327599882461758627042285210404528353650230366976036,
     678469272876149579491164202351578276629660964275445255821794928286956560413,
     438832413515248198636447068457273413510898854646052129368916353557515354238376915709476398920875548673193384353644005766290699196177132485546464685159472469935255428535399029749039125869165142065,
     22315377340308223495464643380767927539073040,1304729380284905111490481774133260,
     14973844924087866169929430955239086279872830127977547439276625695527817348022862278162831642891631493869058846290000545441088318241138170319545076048151249723945,
     20605207797379886812302383357709183158651171785437987520297215305327561773078178290623521813120732687346877925551495543386780375910729657212853466285177900703644628687778182769145211163181098201489605529227821,
     22314696775574381618537716631554232233754640]
    (by decide +kernel)

def w142 : List Hist :=
  List.map (weakDigits 6)
    [721711521,712521,651521,641521,631521,621521]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk142 : Good 8 1 0 w142 :=
  good_of_test 8 1 0 w142
    [8241687276640715084746192061304529544494876311095238737851841065471614536550579398039538301457424602179596328,
     5557394358814185494177433151100368294725961850751629679652771854,342026978665406165546560854198386163724,
     822811518808230732877193291541356774843169898796587332069752852,4977147599353428312265326604,
     13525908087858526508545765892600752890792025219076221193375980974532906991930569932958747963005621428910077480,
     186471401778681618718110943558448308074682698174748629789476770371797982934821777737618168866648559265058230284922014155152929539438422471787862057136293874257038380740705259731501,
     1498450736336308776963648066972009857339198750332527203801135644097352181252839048302307169243788185944171004986565047282002400602794963115868196389,
     218822359356418187965207584431017308128779656660148096619193398377231827389031298325102270129904366523973184179570803936073403834703720178765277924853901079536041432603741611628589,
     342193132164879280030673830080921206796]
    (by decide +kernel)

def w143 : List Hist :=
  List.map (weakDigits 6)
    [611521,762511,761751511,752511,761741511,751741511,742511,761731511,751731511,741731511]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk143 : Good 8 1 0 w143 :=
  good_of_test 8 1 0 w143
    [11418076480428049990297594037112094261378359316,5624310740247125439929159461562267512503060721165973862744078,
     2243710084576861623271631623671602214837470754424827544173786182426644582102552684122016782713180368228145313716417757441354854241670313205931379768208817125182118681099443204130038142976080764023844407349,
     1305363205585019226191230125735948,6675182360583015021559394943999915960086903460791024691578954661094498324514364452,
     14178202767145242034295894854825383081507885079403110369418278026593333562424351929793494157604772347128061486827711563554027399468238332959871686215290487676465552458397010242404194749481,
     2246307923300549494054837468414528709097523443440840946420676002767051414872507290940614610596009050287116197553012763962122688239969093845286263470058379469184397656409376218197812664484905,
     22315377340308223495464643380767927539073040,374389905759856572159685342362113766195376563421200,
     1303145126521400533655494299009036]
    (by decide +kernel)

def w144 : List Hist :=
  List.map (weakDigits 6)
    [732511,761721511]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk144 : Good 8 1 0 w144 :=
  good_of_test 8 1 0 w144
    [6677035034010973838615416022554853148014881008018434141039423547954839652822703652,
     222876897294023584550081019838665473211820964733531926747901095270111812267486613757572957828321828,
     617064208995452265808113443542083189105120970636972144203927566,
     11222678432331296346491033905849368380170283780730712083522593648028787855536123804952628610344201181864139467603313765816165233185,
     617064208995452265808113443542083189105120970636972144203927566,
     9267482081906384681861051944813878249640204574078381256779138859026,6291460,
     617064208995452265808113443542083189105120970654986542713405454,6291460]
    (by decide +kernel)

def w145 : List Hist :=
  List.map (weakDigits 6)
    [751721511]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk145 : Good 8 1 0 w145 :=
  good_of_test 8 1 0 w145
    [7653404881575228021305762345488794376305612092681336660125986383303257990032758151184601451369636054643551784,
     20647883193423834153340296161304353768126178986597747297355152033498069497959194160185436517360860264514303697819630489690611097605559630807705372751681173249412580151430087427569781762644540878955503803374125,
     374389905759856572159685342362113766195376563421200,402653188]
    (by decide +kernel)

def w146 : List Hist :=
  List.map (weakDigits 6)
    [741721511]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk146 : Good 8 1 0 w146 :=
  good_of_test 8 1 0 w146
    [2010662304702465390947030250032901895993976612825435729997579436194560027493438542853664,
     308603920107364060034020727872321182300534746766187339632300800142329858252371375211787471127066848666087019216199359660058,
     4022207969575459050066832452332619032494351013186374686901766357346002996773528574806953169714216192741638169454116,
     2717410785629155098899111556142608851567242096994423488910984427759005073422,342193132164879280030673830080921206796,
     1673278900277262031317796614139049213862390569503936700013466577807848322182666852251085322383650517449366522581438975288074518947401149395813859354,
     402653188,342193132164879280030673830080921206796]
    (by decide +kernel)

def w147 : List Hist :=
  List.map (weakDigits 6)
    [731721511,722511,761711511,751711511]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk147 : Good 8 1 0 w147 :=
  good_of_test 8 1 0 w147
    [75557640855568563423869904447623081972842951863734233609129323821334490837951892694908560095602720033114192164849213273926505578916040449538285723600140402143343331698900581323218344416033470276496546396102328067392626834489,
     59836716547159326738868276832681832663216325217746873508058980417554,
     2717410785629155098899111556142608851567242096994423488910966413360495591438,
     2717410785629155098899111556142608851567242096994423488910966413360495591438,342193132164879280030673830080921206796,
     3242034874551088708651606479144394810766240561950701252245883644441039058456375820576723871847058056100094338042323608932390900317115910699611855876656587638321,
     1829960124079868312330217349785321482,22315377340308223495464643380767927539073040,
     4689517401683836121118551737808695891409390564032398353785257709390708482235941493427528466330162298902]
    (by decide +kernel)

def w148 : List Hist :=
  List.map (weakDigits 6)
    [741711511,731711511,721711511,712511,651511,641511]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk148 : Good 8 1 0 w148 :=
  good_of_test 8 1 0 w148
    [399786166341290902580906054522990343448295625567191847115346383114165719280377243709872839802246976076106004302488443184752347910723309402650050597,
     342193132164879280030673830080921206796,
     13203586903457676432453990246301190164112408077416969846264793326419671084054608405532679204687795018339716532491938950402045347385375843926691066803537515166761,
     5558197827836314989315204132146538876027222952248521076070416398,342193132164879280030673830080921206796,
     24438145176482222854631379381525677451668009673293053134329528571760581019662]
    (by decide +kernel)

def w149 : List Hist :=
  List.map (weakDigits 6)
    [631511,621511,611511,761431,751431,741431,731431,721431,711431,761421,751421,741421,731421,721421,711421,761411,751411]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk149 : Good 8 1 0 w149 :=
  good_of_test 8 1 0 w149
    [5724760892094923583455281730881847623162448797121449876672734903319476726071842340,
     7653404881575231150177107651684890297017470735007619291142497217789517490080071034997820891434444715961921064,
     100879121488507168883255343463417804064559681824096423336222957472632884054413142674670738406373126327885912996517659611949213847845635039951894053,
     191562268022103851462378409715703571775971867931705368,6291460,4971104150854857459102695436,
     10943062082595425404874200588199398773704070292631549395755654104561104172295162242393210346302665772,
     1159076178012562035970795682238170838643139905541203819103620936853340174809333739056644177751227791637530730195440070001970431353581778050953778164224935889502126091697831623604036386509014577,
     40333200217254196816354331399728929644108031539214727724558337750260041163584810766002555589790681191924658224032696614589150931991824626947095242009330353705,
     1305363205585019226191230125735948]
    (by decide +kernel)

def w150 : List Hist :=
  List.map (weakDigits 6)
    [741411,731411,721411,711411,321,311]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk150 : Good 8 1 0 w150 :=
  good_of_test 8 1 0 w150
    [2548459379700352050181445294074798093121834324382778051360007799418967157524631988054176381755486489764445850687095459491412416864496799186974,
     5597092861679847030242997063935331867263112345272204453168527357798124103763676194606228709032430728245966923595412661704277722713944292851742,
     622204788513158719128183274939954331311493943985308895775745395858750554794085336196634423136542011339239285424601303920782906946132894338709396258644025355720093723602532050905028901419569,
     4511230108863046164801617168999115893062228653180678281137071445356128577939677878886444469446281130941604657616113449127894014213129114896069662148133942044242985,
     374389905759856572159685342362113766195376563421200,
     2151918220658497743102697337994639505828645928691537775577378553719251484755963527831104205496797615197397089920577227964955254737858769323073573,
     4549119321969896755008665416616482245529927149784519593410571747545022971874781634637827170706287324898616825308399293957926409649451299766302,
     11092201849435352254656209059792710793078771191782599127915769249299706498936146327223963902902999973576456890467707688962489617441,
     32493325211589725960708140996157858578340618344363841904767632454510151455813803878426919338911419145173439275057738782608917248995138781018212813678129672394728009929364505522221,
     6291460]
    (by decide +kernel)

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma tier5 : Good 8 1 0 (weak 97 1) := by
  rw [show weak 97 1 =
    w104 ++ (w105 ++ (w106 ++ (w107 ++ (w108 ++ (w109 ++ (w110 ++ (w111 ++ (w112 ++ (w113 ++ (w114 ++ (w115 ++ (w116 ++ (w117
      ++ (w118 ++ (w119 ++ (w120 ++ (w121 ++ (w122 ++ (w123 ++ (w124 ++ (w125 ++ (w126 ++ (w127 ++ (w128 ++ (w129 ++ (w130 ++
      (w131 ++ (w132 ++ (w133 ++ (w134 ++ (w135 ++ (w136 ++ (w137 ++ (w138 ++ (w139 ++ (w140 ++ (w141 ++ (w142 ++ (w143 ++
      (w144 ++ (w145 ++ (w146 ++ (w147 ++ (w148 ++ (w149 ++ (w150)))))))))))))))))))))))))))))))))))))))) ))))))
    from by decide +kernel]
  exact good_add chk104 (good_add chk105 (good_add chk106 (good_add chk107 (good_add chk108 (good_add chk109 (good_add chk110
      (good_add chk111 (good_add chk112 (good_add chk113 (good_add chk114 (good_add chk115 (good_add chk116 (good_add chk117
      (good_add chk118 (good_add chk119 (good_add chk120 (good_add chk121 (good_add chk122 (good_add chk123 (good_add chk124
      (good_add chk125 (good_add chk126 (good_add chk127 (good_add chk128 (good_add chk129 (good_add chk130 (good_add chk131
      (good_add chk132 (good_add chk133 (good_add chk134 (good_add chk135 (good_add chk136 (good_add chk137 (good_add chk138
      (good_add chk139 (good_add chk140 (good_add chk141 (good_add chk142 (good_add chk143 (good_add chk144 (good_add chk145
      (good_add chk146 (good_add chk147 (good_add chk148 (good_add chk149 (chk150))))))))))))))))))))))))))))))))))))))))
      ))))))

def w151 : List Hist :=
  List.map (weakDigits 6)
    [766,765751,764752,763753,762754,761755,756,765741,764751741,763752741,762753741,761754741,755741,764742,763751742,
     762752742,761753742,754742,763743,762751743,761752743,753743,762744,761751744,752744,761745,751745,746,765731,764751731,
     763752731,762753731,761754731,755731,764741731,763751741731,762752741731,761753741731,754741731,763742731,762751742731,
     761752742731,753742731,762743731,761751743731,752743731,761744731,751744731]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk151 : Good 7 0 0 w151 :=
  good_of_test 7 0 0 w151
    []
    (by decide +kernel)

def w152 : List Hist :=
  List.map (weakDigits 6)
    [745731,764732,763751732,762752732,761753732,754732,763741732,762751741732,761752741732,753741732,762742732,761751742732,
     752742732,761743732,751743732,744732,763733,762751733,761752733,753733,762741733,761751741733,752741733,761742733,
     751742733,743733,762734,761751734,752734,761741734,751741734,742734,761735,751735,741735,736,765721,764751721,763752721,
     762753721,761754721,755721,764741721,763751741721,762752741721,761753741721,754741721,763742721]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk152 : Good 7 0 0 w152 :=
  good_of_test 7 0 0 w152
    []
    (by decide +kernel)

def w153 : List Hist :=
  List.map (weakDigits 6)
    [762751742721,761752742721,753742721,762743721,761751743721,752743721,761744721,751744721,745721,764731721,763751731721,
     762752731721,761753731721,754731721,763741731721,762751741731721,761752741731721,753741731721,762742731721,761751742731721,
     752742731721,761743731721,751743731721,744731721,763732721,762751732721,761752732721,753732721,762741732721,
     761751741732721,752741732721,761742732721,751742732721,743732721,762733721,761751733721,752733721,761741733721,
     751741733721,742733721,761734721,751734721,741734721,735721,764722,763751722,762752722,761753722]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk153 : Good 7 0 0 w153 :=
  good_of_test 7 0 0 w153
    [12131743882923995810950060333785933388915408916]
    (by decide +kernel)

def w154 : List Hist :=
  List.map (weakDigits 6)
    [754722,763741722,762751741722,761752741722,753741722,762742722,761751742722,752742722,761743722,751743722,744722,763731722,
     762751731722,761752731722,753731722,762741731722,761751741731722,752741731722,761742731722,751742731722,743731722,
     762732722,761751732722,752732722,761741732722,751741732722,742732722,761733722,751733722,741733722,734722,763723,762751723,
     761752723,753723,762741723,761751741723,752741723,761742723,751742723,743723,762731723,761751731723,752731723,761741731723,
     751741731723,742731723,761732723]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk154 : Good 7 0 0 w154 :=
  good_of_test 7 0 0 w154
    [4483679810781206952569997605672161017747773819958275620265300858372668532765064958902304,
     13215458829513512801581103061847064833375379426673505707432706076,178406050563443952985091988757459083136679960,
     222176026557721083380815046420358787430821055181460236877346004542622559564279621911173723507000612,
     11159017516174722091787210033825195457967726386974068563997744798611699628462082177490486383156514161596039208]
    (by decide +kernel)

def w155 : List Hist :=
  List.map (weakDigits 6)
    [751732723,741732723,733723,762724,761751724,752724,761741724,751741724,742724,761731724,751731724,741731724,732724,761725,
     751725,741725,731725,726,765711,764751711,763752711,762753711,761754711,755711,764741711,763751741711,762752741711,
     761753741711,754741711,763742711,762751742711,761752742711,753742711,762743711,761751743711,752743711,761744711,751744711,
     745711,764731711,763751731711,762752731711,761753731711,754731711,763741731711,762751741731711,761752741731711,
     753741731711]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk155 : Good 7 0 0 w155 :=
  good_of_test 7 0 0 w155
    [290794610091244617503596436896348229948437804739336987705154245298183490038246702334128549934530596,
     356860583554959664464846754931236526949924880,15901623612137638770620912211986497414500291893006812251470372216598495264,
     5719202872666216634082831454673640642184399533123322930376132924290762582645538852,
     1089465471330826437380789291824564959916840169728965776062634148657634223907985374549204578930563899561958043431337459756,
     21270548317131976155331537421419413520,79277728472868537389706903568,35076074293302543121567526268705186122743049879580]
    (by decide +kernel)

def w156 : List Hist :=
  List.map (weakDigits 6)
    [762742731711,761751742731711,752742731711,761743731711,751743731711,744731711,763732711,762751732711,761752732711,
     753732711,762741732711,761751741732711,752741732711,761742732711,751742732711,743732711,762733711,761751733711,752733711,
     761741733711,751741733711,742733711,761734711,751734711,741734711,735711,764721711,763751721711,762752721711,761753721711,
     754721711,763741721711,762751741721711,761752741721711,753741721711,762742721711,761751742721711,752742721711,761743721711,
     751743721711,744721711,763731721711,762751731721711,761752731721711,753731721711,762741731721711,761751741731721711,
     752741731721711]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk156 : Good 7 0 0 w156 :=
  good_of_test 7 0 0 w156
    [12348068397490544953379089205579563990868776747655474927607407180385451514541244452,
     12131743882923995810950060333785933388915408916]
    (by decide +kernel)

def w157 : List Hist :=
  List.map (weakDigits 6)
    [761742731721711,751742731721711,743731721711,762732721711,761751732721711,752732721711,761741732721711,751741732721711,
     742732721711,761733721711,751733721711,741733721711,734721711,763722711,762751722711,761752722711,753722711,762741722711,
     761751741722711,752741722711,761742722711,751742722711,743722711,762731722711,761751731722711,752731722711,761741731722711,
     751741731722711,742731722711,761732722711,751732722711,741732722711,733722711,762723711,761751723711,752723711,
     761741723711,751741723711,742723711,761731723711,751731723711,741731723711,732723711,761724711,751724711,741724711,
     731724711,725711]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk157 : Good 7 0 0 w157 :=
  good_of_test 7 0 0 w157
    [445601632830788967934374623441821644665973527719360552226054125232778066436159235739254812,
     356860583554959664464846754931236526949994512,342193132164879280030673830080921206796,
     21270548317131976155331537421419483152]
    (by decide +kernel)

def w158 : List Hist :=
  List.map (weakDigits 6)
    [764712,763751712,762752712,761753712,754712,763741712,762751741712,761752741712,753741712,762742712,761751742712,752742712,
     761743712,751743712,744712,763731712,762751731712,761752731712,753731712,762741731712,761751741731712,752741731712,
     761742731712,751742731712,743731712,762732712,761751732712,752732712,761741732712,751741732712,742732712,761733712,
     751733712,741733712,734712,763721712,762751721712,761752721712,753721712,762741721712,761751741721712,752741721712,
     761742721712,751742721712,743721712,762731721712,761751731721712,752731721712]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk158 : Good 7 0 0 w158 :=
  good_of_test 7 0 0 w158
    []
    (by decide +kernel)

def w159 : List Hist :=
  List.map (weakDigits 6)
    [761741731721712,751741731721712,742731721712,761732721712,751732721712,741732721712,733721712,762722712,761751722712,
     752722712,761741722712,751741722712,742722712,761731722712,751731722712,741731722712,732722712,761723712,751723712,
     741723712,731723712,724712,763713,762751713,761752713,753713,762741713,761751741713,752741713,761742713,751742713,743713,
     762731713,761751731713,752731713,761741731713,751741731713,742731713,761732713,751732713,741732713,733713,762721713,
     761751721713,752721713,761741721713,751741721713,742721713]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk159 : Good 7 0 0 w159 :=
  good_of_test 7 0 0 w159
    []
    (by decide +kernel)

def w160 : List Hist :=
  List.map (weakDigits 6)
    [761731721713,751731721713,741731721713,732721713,761722713,751722713,741722713,731722713,723713,762714,761751714,752714,
     761741714,751741714,742714,761731714,751731714,741731714,732714,761721714,751721714,741721714,731721714,722714,761715,
     751715,741715,731715,721715,716,764651,763751651,762752651,761753651,754651,763741651,762751741651,761752741651,753741651,
     762742651,761751742651,752742651,761743651,751743651,744651,763731651,762751731651,761752731651]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk160 : Good 7 0 0 w160 :=
  good_of_test 7 0 0 w160
    []
    (by decide +kernel)

def w161 : List Hist :=
  List.map (weakDigits 6)
    [753731651,762741731651,761751741731651,752741731651,761742731651,751742731651,743731651,762732651,761751732651,752732651,
     761741732651,751741732651,742732651,761733651,751733651,741733651,734651,763721651,762751721651,761752721651,753721651,
     762741721651,761751741721651,752741721651,761742721651,751742721651,743721651,762731721651,761751731721651,752731721651,
     761741731721651,751741731721651,742731721651,761732721651,751732721651,741732721651,733721651,762722651,761751722651,
     752722651,761741722651,751741722651,742722651,761731722651,751731722651,741731722651,732722651,761723651]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk161 : Good 7 0 0 w161 :=
  good_of_test 7 0 0 w161
    []
    (by decide +kernel)

def w162 : List Hist :=
  List.map (weakDigits 6)
    [751723651,741723651,731723651,724651,763711651,762751711651,761752711651,753711651,762741711651,761751741711651,
     752741711651,761742711651,751742711651,743711651,762731711651,761751731711651,752731711651,761741731711651,751741731711651,
     742731711651,761732711651,751732711651,741732711651,733711651,762721711651,761751721711651,752721711651,761741721711651,
     751741721711651,742721711651,761731721711651,751731721711651,741731721711651,732721711651,761722711651,751722711651,
     741722711651,731722711651,723711651,762712651,761751712651,752712651,761741712651,751741712651,742712651,761731712651,
     751731712651,741731712651]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk162 : Good 7 0 0 w162 :=
  good_of_test 7 0 0 w162
    []
    (by decide +kernel)

def w163 : List Hist :=
  List.map (weakDigits 6)
    [732712651,761721712651,751721712651,741721712651,731721712651,722712651,761713651,751713651,741713651,731713651,721713651,
     714651,762652,761751652,752652,761741652,751741652,742652,761731652,751731652,741731652,732652,761721652,751721652,
     741721652,731721652,722652,761711652,751711652,741711652,731711652,721711652,712652,653,764641,763751641,762752641,
     761753641,754641,763741641,762751741641,761752741641,753741641,762742641,761751742641,752742641,761743641,751743641]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk163 : Good 7 0 0 w163 :=
  good_of_test 7 0 0 w163
    []
    (by decide +kernel)

def w164 : List Hist :=
  List.map (weakDigits 6)
    [744641,763731641,762751731641,761752731641,753731641,762741731641,761751741731641,752741731641,761742731641,751742731641,
     743731641,762732641,761751732641,752732641,761741732641,751741732641,742732641,761733641,751733641,741733641,734641,
     763721641,762751721641,761752721641,753721641,762741721641,761751741721641,752741721641,761742721641,751742721641,
     743721641,762731721641,761751731721641,752731721641,761741731721641,751741731721641,742731721641,761732721641,751732721641,
     741732721641,733721641,762722641,761751722641,752722641,761741722641,751741722641,742722641,761731722641]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk164 : Good 7 0 0 w164 :=
  good_of_test 7 0 0 w164
    []
    (by decide +kernel)

def w165 : List Hist :=
  List.map (weakDigits 6)
    [751731722641,741731722641,732722641,761723641,751723641,741723641,731723641,724641,763711641,762751711641,761752711641,
     753711641,762741711641,761751741711641,752741711641,761742711641,751742711641,743711641,762731711641,761751731711641,
     752731711641,761741731711641,751741731711641,742731711641,761732711641,751732711641,741732711641,733711641,762721711641,
     761751721711641,752721711641,761741721711641,751741721711641,742721711641,761731721711641,751731721711641,741731721711641,
     732721711641,761722711641,751722711641,741722711641,731722711641,723711641,762712641,761751712641,752712641,761741712641,
     751741712641]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk165 : Good 7 0 0 w165 :=
  good_of_test 7 0 0 w165
    [222142651761787470703207826133539704663192045772299391398157963292603551271479243622622352327574052,
     1330100139397872894732036792085643280,342193132164879280030673830080921206796]
    (by decide +kernel)

def w166 : List Hist :=
  List.map (weakDigits 6)
    [742712641,761731712641,751731712641,741731712641,732712641,761721712641,751721712641,741721712641,731721712641,722712641,
     761713641,751713641,741713641,731713641,721713641,714641,762651641,761751651641,752651641,761741651641,751741651641,
     742651641,761731651641,751731651641,741731651641,732651641,761721651641,751721651641,741721651641,731721651641,722651641,
     761711651641,751711651641,741711651641,731711651641,721711651641,712651641,652641,762642,761751642,752642,761741642,
     751741642,742642,761731642,751731642,741731642,732642]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk166 : Good 7 0 0 w166 :=
  good_of_test 7 0 0 w166
    []
    (by decide +kernel)

def w167 : List Hist :=
  List.map (weakDigits 6)
    [761721642,751721642,741721642,731721642,722642,761711642,751711642,741711642,731711642,721711642,712642,651642,643,764631,
     763751631,762752631,761753631,754631,763741631,762751741631,761752741631,753741631,762742631,761751742631,752742631,
     761743631,751743631,744631,763731631,762751731631,761752731631,753731631,762741731631,761751741731631,752741731631,
     761742731631,751742731631,743731631,762732631,761751732631,752732631,761741732631,751741732631,742732631,761733631,
     751733631,741733631,734631]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk167 : Good 7 0 0 w167 :=
  good_of_test 7 0 0 w167
    []
    (by decide +kernel)

def w168 : List Hist :=
  List.map (weakDigits 6)
    [763721631,762751721631,761752721631,753721631,762741721631,761751741721631,752741721631,761742721631,751742721631,
     743721631,762731721631,761751731721631,752731721631,761741731721631,751741731721631,742731721631,761732721631,751732721631,
     741732721631,733721631,762722631,761751722631,752722631,761741722631,751741722631,742722631,761731722631,751731722631,
     741731722631,732722631,761723631,751723631,741723631,731723631,724631,763711631,762751711631,761752711631,753711631,
     762741711631,761751741711631,752741711631,761742711631,751742711631,743711631,762731711631,761751731711631,752731711631]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk168 : Good 7 0 0 w168 :=
  good_of_test 7 0 0 w168
    [402653188,
     3389116042369681162620506476529136402468939261826896919526624606139458156153048121250169528391240547724081427251236,
     25769803780,4485622479440039258673698788755906459269353847322727638083081330394771277265511690469408,
     20313588865095131843538623801402455506453088645951766452862421743372358225259696067881706930450673370403990924434374696080523816,
     12922717951878616230434327527787980729536850381357899158903187195611036098137220628662421164159988364242845736,
     256318444340028549371995614405639606595036785405201402996342321565688066722620048563293721402410532,
     17832519288102712444717729216442349524257012178525375131320116052632767457289558983368245288]
    (by decide +kernel)

def w169 : List Hist :=
  List.map (weakDigits 6)
    [761741731711631,751741731711631,742731711631,761732711631,751732711631,741732711631,733711631,762721711631,761751721711631,
     752721711631,761741721711631,751741721711631,742721711631,761731721711631,751731721711631,741731721711631,732721711631,
     761722711631,751722711631,741722711631,731722711631,723711631,762712631,761751712631,752712631,761741712631,751741712631,
     742712631,761731712631,751731712631,741731712631,732712631,761721712631,751721712631,741721712631,731721712631,722712631,
     761713631,751713631,741713631,731713631,721713631,714631,762651631,761751651631,752651631,761741651631,751741651631]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk169 : Good 7 0 0 w169 :=
  good_of_test 7 0 0 w169
    [171212710863086761714686565232197735609865768489669204516396341397664426719251593686921808292484644,
     18513351064515695140980372381037881863771328565345755149469148005371025188021849048811297161047047047890683974083019421754715615374736229495852158667802795624618500299090782345041732173865,
     19548273576124893347538580465257576397135882830033794090999889364135493439236730065767182991700178560930615475524519473035057699202546336764795432,
     93248442161177742971292564400508887592911267200134579736497564379549312313594919026712,
     319281528437218601235830677964097345400620400826383193357535938208275157837038383397863452]
    (by decide +kernel)

def w170 : List Hist :=
  List.map (weakDigits 6)
    [742651631,761731651631,751731651631,741731651631,732651631,761721651631,751721651631,741721651631,731721651631,722651631,
     761711651631,751711651631,741711651631,731711651631,721711651631,712651631,652631,762641631,761751641631,752641631,
     761741641631,751741641631,742641631,761731641631,751731641631,741731641631,732641631,761721641631,751721641631,
     741721641631,731721641631,722641631,761711641631,751711641631,741711641631,731711641631,721711641631,712641631,651641631,
     642631,762632,761751632,752632,761741632,751741632,742632,761731632,751731632]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk170 : Good 7 0 0 w170 :=
  good_of_test 7 0 0 w170
    []
    (by decide +kernel)

def w171 : List Hist :=
  List.map (weakDigits 6)
    [741731632,732632,761721632,751721632,741721632,731721632,722632,761711632,751711632,741711632,731711632,721711632,712632,
     651632,641632,633,764621,763751621,762752621,761753621,754621,763741621,762751741621,761752741621,753741621,762742621,
     761751742621,752742621,761743621,751743621,744621,763731621,762751731621,761752731621,753731621,762741731621,
     761751741731621,752741731621,761742731621,751742731621,743731621,762732621,761751732621,752732621,761741732621,
     751741732621,742732621,761733621]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk171 : Good 7 0 0 w171 :=
  good_of_test 7 0 0 w171
    []
    (by decide +kernel)

def w172 : List Hist :=
  List.map (weakDigits 6)
    [751733621,741733621,734621,763721621,762751721621,761752721621,753721621,762741721621,761751741721621,752741721621,
     761742721621,751742721621,743721621,762731721621,761751731721621,752731721621,761741731721621,751741731721621,742731721621,
     761732721621,751732721621,741732721621]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk172 : Good 7 0 0 w172 :=
  good_of_test 7 0 0 w172
    [13986948411005645257733977392666970246129362032997684613411242004,
     3487090667186881856483011769519053695962229441345055876118720400370365760730272667865632,
     307815756786213365189502104297270522688543167721661252586763507031834362730870192543915037793856548,
     12643211343656528210027221634437207111699003770331463700,
     3988299242100297427518982403030622336190107147820360252485077220214477406373122317949472,25769803780,
     191966774154499086551838909394062240197245125765954965986374074400033953004667152697100316,
     94368246278478420610115748188843133295337511134465733008340968679695302845046139265718943624233124040479851137262091015993902641188,
     23391473360295068940372640964899800350527306629927240496367775686726427226146218318964396617445963608076913207057551194166593221771245631480229472082905961536749450533025585590482233431454761,
     25769803780]
    (by decide +kernel)

def w173 : List Hist :=
  List.map (weakDigits 6)
    [733721621,762722621,761751722621,752722621,761741722621,751741722621,742722621,761731722621,751731722621,741731722621,
     732722621,761723621,751723621,741723621,731723621]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk173 : Good 7 0 0 w173 :=
  good_of_test 7 0 0 w173
    [11712956864007837242885109612271170818151252066098137305258057936050719358843158717786751016,402653188,
     2004834298730491594220012219226651644668280433453675949653759738747221074246333713940512,
     29852669763172542023205901928489900494608948646060065028468213226279438123032,
     4001766254780908166291395607767683435049274091430116300710503918860234762708316636543198532456349009866487461707812,
     57896046383270856910129712814658425794216766740921934339228404129159977926684,
     389561453206663305125117061237598950736219419608422625536146007920036586521945901999885779004060344338837543101044257449097491760334558089195658763336752,
     341858050182670438405215797048014421842081389457892943990581835425615472153716268364195254811099172,
     256552067927576269385178316899111909393839656231982531343103605119067735498938980682968603657895972,
     867474568420215912273820564384892028628654174964674829812990735554821440895810533873074424420153650503690596391259209772]
    (by decide +kernel)

def w174 : List Hist :=
  List.map (weakDigits 6)
    [724621,763711621,762751711621,761752711621,753711621,762741711621,761751741711621,752741711621,761742711621,751742711621,
     743711621,762731711621,761751731711621,752731711621,761741731711621,751741731711621,742731711621,761732711621,751732711621,
     741732711621,733711621,762721711621,761751721711621,752721711621,761741721711621,751741721711621,742721711621,
     761731721711621,751731721711621,741731721711621,732721711621,761722711621,751722711621,741722711621,731722711621,723711621,
     762712621,761751712621,752712621,761741712621,751741712621,742712621,761731712621,751731712621,741731712621,732712621,
     761721712621,751721712621]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk174 : Good 7 0 0 w174 :=
  good_of_test 7 0 0 w174
    [18995534709902410776588,383127076542313105115880803115004984975809732435591192,
     194453393723234932697319918883380625697667112662569193524355448641900214965959150069319708,
     89703876438230113984360960512733008831184908,
     187966859183050040132456364084170359623871761299917252662458037236409319521050354959179598291140644,
     13026360805151653715417876955709356942556532529696866324,
     8605386445808651693779853452653361309568995387387857832549526306979666872379628549459070539600911507066578870256006478562464500130531788643894312,
     1265324547183510241848610847680895754413757760336838734371631194581179373138032547366469509295957147680,
     1304729380284905111490481774133260,1305363205585019226191230125735948]
    (by decide +kernel)

def w175 : List Hist :=
  List.map (weakDigits 6)
    [741721712621,731721712621,722712621,761713621,751713621,741713621,731713621,721713621,714621,762651621,761751651621,
     752651621,761741651621,751741651621,742651621,761731651621,751731651621,741731651621,732651621,761721651621,751721651621,
     741721651621,731721651621,722651621,761711651621,751711651621,741711651621,731711651621,721711651621,712651621,652621,
     762641621,761751641621,752641621,761741641621,751741641621,742641621,761731641621,751731641621,741731641621,732641621,
     761721641621,751721641621,741721641621,731721641621,722641621,761711641621,751711641621]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk175 : Good 7 0 0 w175 :=
  good_of_test 7 0 0 w175
    []
    (by decide +kernel)

def w176 : List Hist :=
  List.map (weakDigits 6)
    [741711641621,731711641621,721711641621,712641621,651641621,642621,762631621,761751631621,752631621,761741631621,
     751741631621,742631621,761731631621,751731631621,741731631621,732631621,761721631621,751721631621,741721631621,
     731721631621,722631621,761711631621,751711631621,741711631621,731711631621,721711631621,712631621,651631621,641631621,
     632621,762622,761751622,752622,761741622,751741622,742622,761731622,751731622,741731622,732622,761721622,751721622,
     741721622,731721622,722622,761711622,751711622,741711622]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk176 : Good 7 0 0 w176 :=
  good_of_test 7 0 0 w176
    [43422034787137205807591613050900441587686781194045119058004753534677926117404,25769803780,
     10633912384908692902231518740547411988,6291460,
     4475909136123262092627775110095509824290905332002816738329530793295598669481949362061344,402653188,
     3481262661429304363787954700382812824261857522033318852623763374388506815900971346886688,
     1305363205585019226191230125735948,9873027644966829061772857709111897175735277831834567696330620956,
     678469949822310428045582334502362660711292762257910914648383924007870955548]
    (by decide +kernel)

def w177 : List Hist :=
  List.map (weakDigits 6)
    [731711622,721711622,712622,651622,641622,631622,623,764611,763751611,762752611,761753611,754611,763741611,762751741611,
     761752741611,753741611,762742611,761751742611,752742611,761743611,751743611,744611,763731611,762751731611,761752731611,
     753731611,762741731611,761751741731611,752741731611,761742731611,751742731611,743731611,762732611,761751732611,752732611,
     761741732611,751741732611,742732611,761733611,751733611,741733611,734611,763721611,762751721611,761752721611,753721611,
     762741721611,761751741721611]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk177 : Good 7 0 0 w177 :=
  good_of_test 7 0 0 w177
    [187966859183050040132456364084170359623871761299917252662458037236409319521050354959179700969275428,
     1305363205585019226191230125735948,10607984154195902099518271621916554919205685055007991808466080962212988960,
     14678391142443568350387634386230644085497944518490244236055941962942715709974570756578409927958408591807610920]
    (by decide +kernel)

def w178 : List Hist :=
  List.map (weakDigits 6)
    [752741721611,761742721611,751742721611,743721611,762731721611,761751731721611,752731721611,761741731721611,751741731721611,
     742731721611,761732721611,751732721611,741732721611,733721611,762722611,761751722611,752722611,761741722611,751741722611,
     742722611,761731722611,751731722611,741731722611,732722611,761723611,751723611,741723611]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk178 : Good 7 0 0 w178 :=
  good_of_test 7 0 0 w178
    [5233078948571430682438917766080221422445334144061497496023648686790174541362846071247138877651278529224823735189540,
     5727569121561112557049249176503366671058335199970077997580184277827259760497830445621044482783170316438938588671633717721915719880192957367504522910918618173577273247242430564706669287195946533,
     72370057979404508012667812578416786325821967106202895365870624125600580927516,
     13026360805151653715417876955709356942556532529696866324,
     585691121106728517747899092309831131217612745424609300981796807835677462240350218342137991433027354662372150987426634796,
     1305363205585019226191230125735948,374389905759856572159685342362113766195376563490832,
     2496329532131858258074673660903233021282391787873022469422263725445777349135495847149600,
     256318444340522958605067062453784210347271203910696857477680386938719412169853797373989876165902372,
     287343924405114403970517987160193560393018604491112472]
    (by decide +kernel)

def w179 : List Hist :=
  List.map (weakDigits 6)
    [731723611,724611,763711611,762751711611,761752711611,753711611,762741711611,761751741711611,752741711611,761742711611,
     751742711611,743711611,762731711611,761751731711611,752731711611,761741731711611,751741731711611,742731711611,761732711611,
     751732711611,741732711611,733711611,762721711611,761751721711611,752721711611,761741721711611,751741721711611,742721711611,
     761731721711611,751731721711611,741731721711611,732721711611,761722711611,751722711611,741722711611,731722711611,723711611,
     762712611,761751712611,752712611,761741712611,751741712611,742712611,761731712611,751731712611,741731712611,732712611,
     761721712611]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk179 : Good 7 0 0 w179 :=
  good_of_test 7 0 0 w179
    [4979565450992657570614757388,342193132164879280030673830080921225228,342026978665406165546560854198386163724,
     9909583906706643679656853516,13026360805151653715417876955709356942556532529696866324,4971103007152221035006328844,
     342026978665406165546560854198386163724]
    (by decide +kernel)

def w180 : List Hist :=
  List.map (weakDigits 6)
    [751721712611,741721712611,731721712611,722712611,761713611,751713611,741713611,731713611,721713611,714611,762651611,
     761751651611,752651611,761741651611,751741651611,742651611,761731651611,751731651611,741731651611,732651611,761721651611,
     751721651611,741721651611,731721651611,722651611,761711651611,751711651611,741711651611,731711651611,721711651611,
     712651611,652611,762641611,761751641611,752641611,761741641611,751741641611,742641611,761731641611,751731641611,
     741731641611,732641611,761721641611,751721641611,741721641611,731721641611,722641611,761711641611]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk180 : Good 7 0 0 w180 :=
  good_of_test 7 0 0 w180
    []
    (by decide +kernel)

def w181 : List Hist :=
  List.map (weakDigits 6)
    [751711641611,741711641611,731711641611,721711641611,712641611,651641611,642611,762631611,761751631611,752631611,
     761741631611,751741631611,742631611,761731631611,751731631611,741731631611,732631611,761721631611,751721631611,
     741721631611,731721631611,722631611,761711631611,751711631611,741711631611,731711631611,721711631611,712631611,651631611,
     641631611,632611,762621611,761751621611,752621611,761741621611,751741621611,742621611,761731621611,751731621611,
     741731621611,732621611,761721621611,751721621611,741721621611,731721621611,722621611,761711621611,751711621611]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk181 : Good 7 0 0 w181 :=
  good_of_test 7 0 0 w181
    [1069212840145847522409758125404148608150453638182190744772828060343274369659918562420636438822208897710461781811920371756,
     22314696775574381618537716631553064002719760,13164145915531159142485572847036871223545971627921241416724963348,
     979888326549489769414613540331432166076846794168477544180194105335424595266193906157033933859622158368,
     342193132164879280030673830080921225228,26328292223381176746638693433810581397569186430869991887787376664]
    (by decide +kernel)

def w182 : List Hist :=
  List.map (weakDigits 6)
    [741711621611,731711621611,721711621611,712621611,651621611,641621611,631621611,622611,762612,761751612,752612,761741612,
     751741612,742612,761731612,751731612,741731612,732612,761721612,751721612,741721612,731721612,722612,761711612,751711612,
     741711612,731711612,721711612,712612,651612,641612,631612,621612,613,763541,762751541,761752541,753541,762741541,
     761751741541,752741541,761742541,751742541,743541,762731541,761751731541,752731541,761741731541]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk182 : Good 7 0 0 w182 :=
  good_of_test 7 0 0 w182
    [342026978665406165546560854198386163724,342193132164879280030673830080921206796,
     12430045202170242021523039076494392076891874322539220048448496338123292704,1305363205585019226191230125754380,
     1305363205585019226191230125754380,18995534709902410795020]
    (by decide +kernel)

def w183 : List Hist :=
  List.map (weakDigits 6)
    [751741731541,742731541,761732541,751732541,741732541,733541,762721541,761751721541,752721541,761741721541,751741721541,
     742721541,761731721541,751731721541,741731721541,732721541,761722541,751722541,741722541,731722541,723541,762711541,
     761751711541,752711541,761741711541,751741711541,742711541,761731711541,751731711541,741731711541,732711541,761721711541,
     751721711541,741721711541,731721711541,722711541,761712541,751712541,741712541,731712541,721712541,713541,761651541,
     751651541,741651541,731651541,721651541,711651541]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk183 : Good 7 0 0 w183 :=
  good_of_test 7 0 0 w183
    []
    (by decide +kernel)

def w184 : List Hist :=
  List.map (weakDigits 6)
    [761641541,751641541,741641541,731641541,721641541,711641541,761631541,751631541,741631541,731631541,721631541,711631541,
     761621541,751621541,741621541,731621541,721621541,711621541,761611541,751611541,741611541,731611541,721611541,711611541,
     542,763531,762751531,761752531,753531,762741531,761751741531,752741531,761742531,751742531,743531,762731531,761751731531,
     752731531,761741731531,751741731531,742731531,761732531,751732531,741732531,733531,762721531,761751721531,752721531]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk184 : Good 7 0 0 w184 :=
  good_of_test 7 0 0 w184
    []
    (by decide +kernel)

def w185 : List Hist :=
  List.map (weakDigits 6)
    [761741721531,751741721531,742721531,761731721531,751731721531,741731721531,732721531,761722531,751722531,741722531,
     731722531,723531,762711531,761751711531,752711531,761741711531,751741711531,742711531,761731711531,751731711531,
     741731711531,732711531,761721711531,751721711531,741721711531,731721711531,722711531,761712531,751712531,741712531,
     731712531,721712531,713531,761651531,751651531,741651531,731651531,721651531,711651531,761641531,751641531,741641531,
     731641531,721641531,711641531,761631531,751631531,741631531]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk185 : Good 7 0 0 w185 :=
  good_of_test 7 0 0 w185
    [2496329529828681274499161839046522928269082153248211504877772097697769425308183795271712,
     21439118993053872340980191557331743412240]
    (by decide +kernel)

def w186 : List Hist :=
  List.map (weakDigits 6)
    [731631531,721631531,711631531,761621531,751621531,741621531,731621531,721621531,711621531,761611531,751611531,741611531,
     731611531,721611531,711611531,541531,532,763521,762751521,761752521,753521,762741521,761751741521,752741521,761742521,
     751742521,743521,762731521,761751731521,752731521,761741731521,751741731521,742731521,761732521,751732521,741732521,733521,
     762721521,761751721521,752721521,761741721521,751741721521,742721521,761731721521,751731721521,741731721521,732721521,
     761722521]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk186 : Good 7 0 0 w186 :=
  good_of_test 7 0 0 w186
    [2780073191571896254882190887721984067219365046260442120584727669470354627277757575184385463260977466588192969998884,
     6321545892991521589497086235903769446867039793779331096,342193132164879280030673830080921206796,
     10601082407810545022668618176437821580906059580128458084616471022394474528,402653188]
    (by decide +kernel)

def w187 : List Hist :=
  List.map (weakDigits 6)
    [751722521,741722521,731722521,723521,762711521,761751711521,752711521,761741711521,751741711521,742711521,761731711521,
     751731711521,741731711521,732711521,761721711521,751721711521]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk187 : Good 7 0 0 w187 :=
  good_of_test 7 0 0 w187
    [4475909136128689846810774330860084993820860346824034122869867709491218413787004741945376,
     19746125697663635769740709849166025396406288752150986763702140952,
     58009124384792141592151660277634619208703842299876997757348357736428920145436,
     92307791146861171661604942764268687358789720818208275766514822204446346079606167849444188492946354555652933908185220528139963020038913916972,
     10445372787363659405943879634919570670338534979406494891495690243960010046237442084,
     9873027644966829061772857709111897175735277831834567696872013852,4979565450992657570614738956,
     187966859183549306037758376455396661333925405658924351220094437093371035311566901546575076085596196,
     3395128311552030250031294907863373404583664146247901227687798695943453236856974608992739917863380584590673984234532]
    (by decide +kernel)

def w188 : List Hist :=
  List.map (weakDigits 6)
    [741721711521,731721711521,722711521,761712521,751712521,741712521,731712521,721712521,713521,761651521,751651521,741651521,
     731651521,721651521,711651521,761641521,751641521,741641521,731641521,721641521,711641521,761631521,751631521,741631521,
     731631521,721631521,711631521,761621521,751621521,741621521,731621521,721621521,711621521,761611521,751611521,741611521,
     731611521,721611521,711611521,541521,531521,522,763511,762751511,761752511,753511,762741511,761751741511]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk188 : Good 7 0 0 w188 :=
  good_of_test 7 0 0 w188
    [1356949788047559366936766856715852707341498539489699559256191366292150681624,
     1356943317666941319229314914046376401935338640026215575988019530286441201688,
     15030672738075040723100661477973828521573554192851819296116843017367006178411685481703706135032122543901313735204,
     1305363205585019226191230125735948,
     3481262661195006308221822711205430909283340583488844558837125880020985025628845549748256,
     342193132164879280030673830080921206796,1305363205585019226191234957574156]
    (by decide +kernel)

def w189 : List Hist :=
  List.map (weakDigits 6)
    [752741511,761742511,751742511,743511,762731511,761751731511,752731511,761741731511,751741731511,742731511,761732511,
     751732511,741732511]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk189 : Good 7 0 0 w189 :=
  good_of_test 7 0 0 w189
    [8537119156234522505844864210009587526511857228692526042833608089611613565280459812,402653188,
     3490976004523543601429164961138304675186218775188763179639264694982647999594103820983328,
     4620428736124630232846658537420905822384362052048093801615061630613970461435293370077159052229754249151582927216164,
     52786623344589362014470252165615900831917671043913215602805726607086737703345890924434737973482360530466344637608976681153162629282961192390000939909665,
     402653188]
    (by decide +kernel)

def w190 : List Hist :=
  List.map (weakDigits 6)
    [733511,762721511,761751721511,752721511,761741721511,751741721511,742721511,761731721511,751731721511]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk190 : Good 7 0 0 w190 :=
  good_of_test 7 0 0 w190
    [13241169789948052954731953339174114648775896167219228223875159580,178406050397290453511977504644483200606224408,
     290861359686112291168578307398539498746937262546222925764795282617764602802215915449411867433915428,
     12625459029614519362688939155712658482600274744451748361984938226865364781089039339606819604877158176327456816,6291460,
     6291460,434413325143963376707524830034204580578392941830470865857277972504,
     705388360794453147521563984019716587832268880317218267041929430036127068632086375867405949688000544800,
     22314696775574381618537716631553064002650128,4971104778036415140301160460]
    (by decide +kernel)

def w191 : List Hist :=
  List.map (weakDigits 6)
    [741731721511,732721511,761722511,751722511,741722511,731722511]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk191 : Good 7 0 0 w191 :=
  good_of_test 7 0 0 w191
    [29852656391038995116488756833677875759321511190385721293457151521041131065368,
     318286881012124886063831522252933856552825137454110373294326046388770092531877845185953820,
     10177692905616301627247584815875275995190444524362924371652951467412693456767698776648167108020511379715100328826162192958865762315082379784630312,
     25769803780,222142651760786024889265462797453762103557370368386215547968206734565288278245159946510120170946596,
     3693938081344541878487147579600067324669914828303839824451317770925342536651404517496747519966176314432354257862692,
     222142651761787470703207826133512744716524894364760376251110238437952935081510293035957868382257188,
     205088130270355742544840698991029942831316791921263095164971470449982443427324006522755797312733220,
     358845822076732336313983110008204986432370367826866264711675300733078924745554772892523513258049572,
     1305363205585019226191230125754380]
    (by decide +kernel)

def w192 : List Hist :=
  List.map (weakDigits 6)
    [723511,762711511,761751711511,752711511,761741711511,751741711511,742711511,761731711511,751731711511,741731711511,
     732711511,761721711511,751721711511,741721711511,731721711511,722711511,761712511,751712511,741712511,731712511,721712511,
     713511,761651511,751651511,741651511,731651511,721651511,711651511,761641511,751641511,741641511,731641511,721641511,
     711641511,761631511,751631511,741631511]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk192 : Good 7 0 0 w192 :=
  good_of_test 7 0 0 w192
    [4979565450992657570614738956,1330100139397872894732036792085712912,1305363205585019226191230125735948,
     4971104150847116642766340108,29852669978852115360410827226169647164420166935883162286989526588157965090840,
     342193132164879280030673830085753045004,
     3494861345074340420801017139357814239299387185895667096126794574943654610292971503550496,
     342026978665406165546560854198386163724,78804490682887204503560,342193132164879280030673830080921225228]
    (by decide +kernel)

def w193 : List Hist :=
  List.map (weakDigits 6)
    [731631511,721631511,711631511,761621511,751621511,741621511,731621511,721621511,711621511,761611511,751611511,741611511,
     731611511]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk193 : Good 7 0 0 w193 :=
  good_of_test 7 0 0 w193
    [12259970441256226419198906676238183010161779763714670616,402653188,
     4475909136355750896799574033719398442628661521989460379416012239509403894252983586193440,402653188,
     43422034788822202474288528038066753705550282989279216188706807440103236337692,402653188,
     43422034787137205807591613050900065262611566375640973317346597025237909733404,
     3187865335873978809258529126787142471332693039407016456940135233495927961216375823323825430452252099192891233124177194421171983683905235252716501453534494419096337514097043790715466281,
     3481262661428399738090788167606066175941477147753552794394898706749531048593918236360736,
     342193132164879280030673830085753063436]
    (by decide +kernel)

def w194 : List Hist :=
  List.map (weakDigits 6)
    [721611511,711611511,541511,531511,521511,512,762431,761751431,752431,761741431,751741431,742431,761731431,751731431,
     741731431,732431,761721431,751721431,741721431,731721431,722431,761711431,751711431,741711431,731711431,721711431,712431,
     651431,641431,631431,621431,611431,762421,761751421,752421,761741421,751741421,742421,761731421,751731421,741731421,732421,
     761721421,751721421,741721421,731721421,722421,761711421]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk194 : Good 7 0 0 w194 :=
  good_of_test 7 0 0 w194
    [43422034787979704140940070544483409484080929834192134076013667333892184375324,1305363205585019226191234957574156,
     19239377608126758920,11418075799863316148420667110371587529925828628,22314696775574381618537716631553064002719760,
     178406050563443952985091988679771989569126424,11418076480428049990297594037111434554394353684,
     79277728472868537389706973200,67208708]
    (by decide +kernel)

def w195 : List Hist :=
  List.map (weakDigits 6)
    [751711421,741711421,731711421,721711421,712421,651421,641421,631421,621421,611421,762411,761751411,752411,761741411,
     751741411,742411,761731411,751731411,741731411,732411,761721411,751721411,741721411,731721411,722411,761711411,751711411,
     741711411,731711411,721711411,712411,651411,641411,631411,621411,611411,761321,751321,741321,731321,721321,711321,761311,
     751311,741311,731311,721311,711311]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk195 : Good 7 0 0 w195 :=
  good_of_test 7 0 0 w195
    [43939712230515676477650318261455416879453043481202042798112,6291460,
     842498758229781207597844793070759398286051094887868072983611917848,402653188,
     3481262661429304363787954700382812824261857522033318852623763374388506815900950145597472,402653188,
     16455046075008569083824174884284759752356726728918388791747313692,
     22182035135334844193085905979664105171855453206281102220564768251185046510268265612538303032308688073591957491305230275826384127009,
     57896046383270856910129712814658425794216766740921934337071576224415192875036,342193132164879280030673830080921225228]
    (by decide +kernel)

def w196 : List Hist :=
  List.map (weakDigits 6)
    [211]

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma chk196 : Good 7 0 0 w196 :=
  good_of_test 7 0 0 w196
    []
    (by decide +kernel)

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
lemma tier6 : Good 7 0 0 (weak 97 0) := by
  rw [show weak 97 0 =
    w151 ++ (w152 ++ (w153 ++ (w154 ++ (w155 ++ (w156 ++ (w157 ++ (w158 ++ (w159 ++ (w160 ++ (w161 ++ (w162 ++ (w163 ++ (w164
      ++ (w165 ++ (w166 ++ (w167 ++ (w168 ++ (w169 ++ (w170 ++ (w171 ++ (w172 ++ (w173 ++ (w174 ++ (w175 ++ (w176 ++ (w177 ++
      (w178 ++ (w179 ++ (w180 ++ (w181 ++ (w182 ++ (w183 ++ (w184 ++ (w185 ++ (w186 ++ (w187 ++ (w188 ++ (w189 ++ (w190 ++
      (w191 ++ (w192 ++ (w193 ++ (w194 ++ (w195 ++ (w196)))))))))))))))))))))))))))))))))))))))) )))))
    from by decide +kernel]
  exact good_add chk151 (good_add chk152 (good_add chk153 (good_add chk154 (good_add chk155 (good_add chk156 (good_add chk157
      (good_add chk158 (good_add chk159 (good_add chk160 (good_add chk161 (good_add chk162 (good_add chk163 (good_add chk164
      (good_add chk165 (good_add chk166 (good_add chk167 (good_add chk168 (good_add chk169 (good_add chk170 (good_add chk171
      (good_add chk172 (good_add chk173 (good_add chk174 (good_add chk175 (good_add chk176 (good_add chk177 (good_add chk178
      (good_add chk179 (good_add chk180 (good_add chk181 (good_add chk182 (good_add chk183 (good_add chk184 (good_add chk185
      (good_add chk186 (good_add chk187 (good_add chk188 (good_add chk189 (good_add chk190 (good_add chk191 (good_add chk192
      (good_add chk193 (good_add chk194 (good_add chk195 (chk196)))))))))))))))))))))))))))))))))))))))) )))))

end Eight

open Eight

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H2_R1.H1 := by
  exact solve (no_frame tier0 tier1 tier2 tier3 tier4 tier5 tier6)
