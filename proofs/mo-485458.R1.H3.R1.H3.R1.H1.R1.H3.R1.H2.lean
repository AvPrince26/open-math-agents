import OMAReductions.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open scoped RealInnerProductSpace

open OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1

namespace OMA.P_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2

private theorem anchor_pos {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (q t : ℝ) (hq : q ≠ 0) (A U : Y)
    (hA : ‖A‖ = |q|) (hU : ‖U‖ = |t|) (hUA : ‖U - A‖ = |t - q|) :
    U = (t / q) • A := by
  have hA₂ : ‖A‖ ^ 2 = q ^ 2 := by rw [hA, sq_abs]
  have hU₂ : ‖U‖ ^ 2 = t ^ 2 := by rw [hU, sq_abs]
  have hUA₂ : ‖U - A‖ ^ 2 = (t - q) ^ 2 := by rw [hUA, sq_abs]
  have hInner : ⟪U, A⟫ = t * q := by
    rw [norm_sub_sq_real, hA₂, hU₂] at hUA₂
    nlinarith
  have hz : ‖U - (t / q) • A‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, real_inner_smul_right, hInner, hU₂, norm_smul,
      mul_pow, Real.norm_eq_abs, sq_abs, hA₂]
    field_simp [hq]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))

private theorem anchor_distance {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (xa xb xu xv : ℝ) (ya yb yu yv : Y) (hab : xa ≠ xb)
    (hAB : dist xa xb = dist ya yb)
    (hUA : dist xu xa = dist yu ya) (hUB : dist xu xb = dist yu yb)
    (hVA : dist xv xa = dist yv ya) (hVB : dist xv xb = dist yv yb) :
    dist xu xv = dist yu yv := by
  let q := xb - xa
  let A := yb - ya
  have hq : q ≠ 0 := sub_ne_zero.mpr hab.symm
  have hA : ‖A‖ = |q| := by
    rw [dist_comm xa xb, dist_comm ya yb, Real.dist_eq, dist_eq_norm] at hAB
    exact hAB.symm
  have hPoint (xw : ℝ) (yw : Y)
      (ha : dist xw xa = dist yw ya) (hb : dist xw xb = dist yw yb) :
      yw - ya = ((xw - xa) / q) • A := by
    apply anchor_pos q (xw - xa) hq A (yw - ya) hA
    · simpa only [dist_eq_norm, Real.norm_eq_abs] using ha.symm
    · have hvec : yw - ya - A = yw - yb := by dsimp [A]; abel
      have hreal : xw - xa - q = xw - xb := by dsimp [q]; ring
      rw [hvec, hreal]
      simpa only [dist_eq_norm, Real.norm_eq_abs] using hb.symm
  have hva : yu - yv = (yu - ya) - (yv - ya) := by abel
  rw [Real.dist_eq, dist_eq_norm, hva, hPoint xu yu hUA hUB, hPoint xv yv hVA hVB,
    ← sub_smul, norm_smul, Real.norm_eq_abs, ← sub_div, abs_div, hA]
  rw [show xu - xa - (xv - xa) = xu - xv by ring]
  exact (div_mul_cancel₀ _ (abs_ne_zero.mpr hq)).symm


theorem rigidity_of_core : H2 := by
  classical
  intro n G hCore hAbsorb X hX D _ y hy u v
  let x (a : Fin n) := X a 0
  have hx : Function.Injective x := by
    intro a b h
    have hpair : (a, (0 : Fin 1)) = (b, (0 : Fin 1)) := hX.injective h
    exact congrArg Prod.fst hpair
  have hCoord (a b : Fin n) : dist (X a) (X b) = dist (x a) (x b) := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.sqrt_sq dist_nonneg]
  let Linked (a b : Fin n) := dist (x a) (x b) = dist (y a) (y b)
  have hEdge (a b : Fin n) (hab : G.Adj a b) : Linked a b := (hCoord a b).symm.trans (hy a b hab)
  have hSwap {a b : Fin n} (h : Linked a b) : Linked b a := by
    simpa only [Linked, dist_comm (x b), dist_comm (y b)] using h
  have hAnchor {a b i j : Fin n} (hab : a ≠ b) (hAB : Linked a b)
      (hia : Linked i a) (hib : Linked i b) (hja : Linked j a) (hjb : Linked j b) : Linked i j :=
    anchor_distance (x a) (x b) (x i) (x j) (y a) (y b) (y i) (y j)
      (fun h => hab (hx h)) hAB hia hib hja hjb
  obtain ⟨U, W, hsize, ⟨a, ha, b, hb, hab⟩, ⟨c, hc, d, hd, hcd⟩, hCross⟩ := hCore x hx
  have hCross := hCross D y hEdge
  have hU (i : Fin n) (hi : i ∈ U) (j : Fin n) (hj : j ∈ U) : Linked i j :=
    hAnchor (G.ne_of_adj hcd) (hEdge c d hcd) (hCross i hi c hc) (hCross i hi d hd)
      (hCross j hj c hc) (hCross j hj d hd)
  have hW (i : Fin n) (hi : i ∈ W) (j : Fin n) (hj : j ∈ W) : Linked i j :=
    hAnchor (G.ne_of_adj hab) (hEdge a b hab) (hSwap (hCross a ha i hi)) (hSwap (hCross b hb i hi))
      (hSwap (hCross a ha j hj)) (hSwap (hCross b hb j hj))
  let IsClique (C : Finset (Fin n)) := ∀ i ∈ C, ∀ j ∈ C, Linked i j
  have hBase : IsClique (U ∪ W) := by
    intro i hi j hj
    rcases Finset.mem_union.mp hi with hi | hi <;>
      rcases Finset.mem_union.mp hj with hj | hj
    · exact hU i hi j hj
    · exact hCross i hi j hj
    · exact hSwap (hCross j hj i hi)
    · exact hW i hi j hj
  let candidates := Finset.univ.filter fun C : Finset (Fin n) => U ∪ W ⊆ C ∧ IsClique C
  have hmem (C : Finset (Fin n)) :
      C ∈ candidates ↔ U ∪ W ⊆ C ∧ IsClique C := by simp [candidates]
  obtain ⟨C, hC, hMax⟩ := candidates.exists_max_image Finset.card
    ⟨U ∪ W, (hmem (U ∪ W)).2 ⟨fun _ hi => hi, hBase⟩⟩
  obtain ⟨hSub, hClique⟩ := (hmem C).1 hC
  have hFull : C = Finset.univ := by
    by_contra hMissing
    have hCsize := hsize.trans (Nat.mul_le_mul_left 6 (Finset.card_le_card hSub))
    obtain ⟨z, hz, e, he, f, hf, hef, hze, hzf⟩ := hAbsorb C hCsize hMissing
    have hLinked (i : Fin n) (hi : i ∈ C) : Linked z i :=
      hAnchor hef (hClique e he f hf) (hEdge z e hze) (hEdge z f hzf)
        (hClique i hi e he) (hClique i hi f hf)
    have hC' : IsClique (insert z C) := by
      intro i hi j hj
      rcases Finset.mem_insert.mp hi with rfl | hi <;>
        rcases Finset.mem_insert.mp hj with hj | hj
      · subst j
        simp [Linked]
      · exact hLinked j hj
      · subst j
        exact hSwap (hLinked i hi)
      · exact hClique i hi j hj
    have hExtend : insert z C ∈ candidates := (hmem _).2
      ⟨hSub.trans (Finset.subset_insert _ _), hC'⟩
    exact (not_lt_of_ge (hMax _ hExtend)) (Finset.card_lt_card (Finset.ssubset_insert hz))
  rw [hFull] at hClique
  exact (hCoord u v).trans (hClique u (Finset.mem_univ u) v (Finset.mem_univ v))

end OMA.P_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 :=
  OMA.P_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2.rigidity_of_core
