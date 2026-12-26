import OMAReductions.R_mo_365710_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
A finite Taylor expansion reconstructs the Lie generators from the first Weyl pair
and its centralizer. Right fractions then give the whole division ring.
-/

open Matrix OMA.R_mo_365710_R1_H4_R1_H3_R1
open private Sp U rootMat gradeMat root grading image bracket posCoordinate diffCoordinate
  PairCentralizer from OMAReductions.R_mo_365710_R1_H4_R1_H3_R1

namespace OMA.P_mo_365710_R1_H4_R1_H3_R1_H3
theorem rootCube {K : Type} [Field K] {n : ℕ} (i : Fin n) (a : Sp K n) :
    ⁅root (K := K) i, ⁅root (K := K) i, ⁅root (K := K) i, a⁆⁆⁆ = 0 := by
  apply Subtype.ext
  let e := rootMat (K := K) i
  let A := a.val
  change e * (e * (e * A - A * e) - (e * A - A * e) * e) -
    (e * (e * A - A * e) - (e * A - A * e) * e) * e = 0
  have he : e * e = 0 := by
    simp [e, rootMat, fromBlocks_multiply, fromBlocks_zero]
  calc
    _ = e * e * e * A - e * e * A * e - e * e * A * e + e * A * (e * e)
        - e * e * A * e + e * A * (e * e) + e * A * (e * e) - A * (e * e) * e := by
      noncomm_ring
    _ = 0 := by simp [he]

theorem gradedDecomp {K : Type} [Field K] [CharZero K] {n : ℕ} (i : Fin n) (a : Sp K n) :
    ∃ b c d : Sp K n, a = b + c + d ∧ ⁅grading K n, b⁆ = b ∧ ⁅root (K := K) i, b⁆ = 0 ∧
      ⁅grading K n, c⁆ = 0 ∧ ⁅root (K := K) i, ⁅root (K := K) i, c⁆⁆ = 0 ∧
      ⁅grading K n, d⁆ = -d := by
  let A := a.val.toBlocks₁₁
  let B := a.val.toBlocks₁₂
  let C := a.val.toBlocks₂₁
  let D := a.val.toBlocks₂₂
  have ha : fromBlocks A B C D = a.val := fromBlocks_toBlocks a.val
  have hm : fromBlocks A B C D ∈ Sp K n := by rw [ha]; exact a.property
  obtain ⟨hB, hC, hD⟩ := blockMem.mp hm
  let b : Sp K n := ⟨fromBlocks 0 B 0 0, blockMem.mpr (by simp [hB])⟩
  let c : Sp K n := ⟨fromBlocks A 0 0 D, blockMem.mpr (by simp [hD])⟩
  let d : Sp K n := ⟨fromBlocks 0 0 C 0, blockMem.mpr (by simp [hC])⟩
  refine ⟨b, c, d, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Subtype.ext
    change a.val = fromBlocks 0 B 0 0 + fromBlocks A 0 0 D + fromBlocks 0 0 C 0
    simpa [fromBlocks_add] using ha.symm
  · apply Subtype.ext
    change gradeMat K n * fromBlocks 0 B 0 0 - fromBlocks 0 B 0 0 * gradeMat K n =
      fromBlocks 0 B 0 0
    simpa using gradeBlocks (K := K) 0 B 0 0
  · apply Subtype.ext
    change rootMat i * fromBlocks 0 B 0 0 - fromBlocks 0 B 0 0 * rootMat i = 0
    simp [rootMat, fromBlocks_multiply]
  · apply Subtype.ext
    change gradeMat K n * fromBlocks A 0 0 D - fromBlocks A 0 0 D * gradeMat K n = 0
    simpa [fromBlocks_zero] using gradeBlocks A 0 0 D
  · apply Subtype.ext

    let X := rootMat (K := K) i
    let Y := fromBlocks A 0 0 D
    change X * (X * Y - Y * X) - (X * Y - Y * X) * X = 0
    simp [X, Y, rootMat, sub_eq_add_neg, fromBlocks_multiply, fromBlocks_neg, fromBlocks_add]
  · apply Subtype.ext
    change gradeMat K n * fromBlocks 0 0 C 0 - fromBlocks 0 0 C 0 * gradeMat K n =
      -(fromBlocks 0 0 C 0)
    simpa [fromBlocks_neg] using gradeBlocks (K := K) 0 0 C 0

theorem image_mem {K D : Type} [Field K] [Ring D] [Algebra K D] {n : ℕ}
    (f : U K n →ₐ[K] D) (S : Subring D) (hZ : Subring.center D ≤ S)
    (hS : ∀ a, image f a ∈ S) (a : U K n) : f a ∈ S := by
  induction a using Quotient.inductionOn' with
  | h t =>
    induction t using TensorAlgebra.induction with
    | algebraMap r =>
      change f (UniversalEnvelopingAlgebra.mkAlgHom K (Sp K n) (algebraMap K _ r)) ∈ S
      rw [AlgHom.commutes, AlgHom.commutes]
      exact hZ (Set.algebraMap_mem_center r)
    | ι M =>
      exact hS M
    | mul a b ha hb =>
      change f (UniversalEnvelopingAlgebra.mkAlgHom K (Sp K n) (a * b)) ∈ S
      rw [map_mul, map_mul]
      exact S.mul_mem ha hb
    | add a b ha hb =>
      change f (UniversalEnvelopingAlgebra.mkAlgHom K (Sp K n) (a + b)) ∈ S
      rw [map_add, map_add]
      exact S.add_mem ha hb

theorem bracket_add {D : Type} [Ring D] (a b c : D) :
    bracket a (b + c) = bracket a b + bracket a c := by
  unfold bracket
  noncomm_ring

theorem bracket_swap {D : Type} [Ring D] (a b c : D) :
    bracket a (bracket b c) = bracket (bracket a b) c + bracket b (bracket a c) := by
  unfold bracket
  noncomm_ring

theorem taylor {D : Type} [DivisionRing D] [CharZero D] {x d : D} (hx : x ≠ 0)
    (hdx : d * x = x * d + 1) (S : Subring D) (hC : PairCentralizer x d ≤ S)
    (hxS : x ∈ S) (hdS : d ∈ S) (hi : ∀ z ∈ S, z⁻¹ ∈ S) :
    (∀ y, bracket (x * d) y = y → bracket x y = 0 → y ∈ S) ∧
    (∀ y, bracket (x * d) y = 0 → bracket x (bracket x y) = 0 → y ∈ S) ∧
    (∀ y, bracket (x * d) y = -y → bracket x (bracket x (bracket x y)) = 0 → y ∈ S) := by
  let h := x * d
  have bhx : bracket h x = x := by
    unfold h bracket
    rw [mul_assoc x d x, hdx]
    noncomm_ring
  have bxd : bracket x d = -1 := by
    unfold bracket
    rw [hdx]
    abel
  have bhd : bracket h d = -d := by
    unfold h bracket
    rw [← mul_assoc d x d, hdx]
    noncomm_ring
  have both (z : D) (hzx : bracket x z = 0) (hzh : bracket h z = 0) : z ∈ S := by
    have cx := bracket_zero.mp hzx
    have ch := bracket_zero.mp hzh
    apply hC
    apply joint_mem cx
    have hd : d = x⁻¹ * h := by dsimp [h]; rw [inv_mul_cancel_left₀ hx]
    rw [hd]
    exact cx.inv_left₀.mul_left ch
  have pos (y : D) (hhy : bracket h y = y) (hxy : bracket x y = 0) : y ∈ S := by
    let z := x⁻¹ * y
    have hy : x * z = y := by dsimp [z]; rw [mul_inv_cancel_left₀ hx]
    have hzx : bracket x z = 0 := by
      apply bracket_zero.mpr
      exact (Commute.refl x).inv_right₀.mul_right (bracket_zero.mp hxy)
    have hzh : bracket h z = 0 := by
      have he := bracket_mul h x z
      rw [hy, hhy, bhx, hy] at he
      have he0 : y + 0 = y + x * bracket h z := (add_zero y).trans he
      exact (mul_eq_zero.mp (add_left_cancel he0).symm).resolve_left hx
    rw [← hy]
    exact S.mul_mem hxS (both z hzx hzh)
  have mid (y : D) (hhy : bracket h y = 0) (hxy : bracket x (bracket x y) = 0) : y ∈ S := by
    let b := bracket x y
    let z := y + d * b
    have bhb : bracket h b = b := by
      dsimp [b]
      rw [bracket_swap, bhx, hhy]
      simp [bracket]
    have hxb : bracket x b = 0 := hxy
    have hz : z ∈ S := by
      apply both
      · change bracket x (y + d * b) = 0
        rw [bracket_add, bracket_mul, bxd, hxb]
        change b + ((-1 : D) * b + d * 0) = 0
        simp
      · change bracket h (y + d * b) = 0
        rw [bracket_add, bracket_mul, hhy, bhd, bhb]
        simp
    have he : y = z - d * b := by dsimp [z]; abel
    rw [he]
    exact S.sub_mem hz (S.mul_mem hdS (pos b bhb hxb))
  refine ⟨pos, mid, ?_⟩
  intro y hhy hxy
  change bracket h y = -y at hhy
  let b := bracket x y
  let c := bracket x b
  let z := (y + y) + (d * b + d * b) + d * d * c
  have bhb : bracket h b = 0 := by
    dsimp [b]
    rw [bracket_swap, bhx, hhy]
    simp [bracket]
  have bhc : bracket h c = c := by
    dsimp only [c]
    rw [bracket_swap, bhx, bhb]
    simp [bracket]
  have hxc : bracket x c = 0 := hxy
  have hzx : bracket x z = 0 := by
    dsimp only [z]
    simp only [bracket_add, bracket_mul, bxd, hxc]
    change (b + b) + ((-1 : D) * b + d * c + ((-1 : D) * b + d * c)) +
      (((-1 : D) * d + d * (-1 : D)) * c + d * d * 0) = 0
    noncomm_ring
  have hzh : bracket h z = -z := by
    dsimp only [z]
    simp only [bracket_add, bracket_mul, hhy, bhd, bhb, bhc]
    noncomm_ring
  have hxz : x * z ∈ S := by
    apply both
    · rw [bracket_mul, hzx]
      simp [bracket]
    · rw [bracket_mul, bhx, hzh]
      noncomm_ring
  have hz : z ∈ S := by
    have he : z = x⁻¹ * (x * z) := by rw [inv_mul_cancel_left₀ hx]
    rw [he]
    exact S.mul_mem (hi x hxS) hxz
  have hbS := mid b bhb hxc
  have hcS := pos c bhc hxc
  have hy2 : (2 : D) * y ∈ S := by
    have he : (2 : D) * y = z - (d * b + d * b) - d * d * c := by
      dsimp only [z]
      noncomm_ring
    rw [he]
    have hdb := S.mul_mem hdS hbS
    exact S.sub_mem (S.sub_mem hz (S.add_mem hdb hdb)) (S.mul_mem (S.mul_mem hdS hdS) hcS)
  have he : y = (2 : D)⁻¹ * ((2 : D) * y) := by
    rw [inv_mul_cancel_left₀ (by norm_num : (2 : D) ≠ 0)]
  rw [he]
  have htwo : (2 : D) ∈ S := by
    rw [← one_add_one_eq_two]
    exact S.add_mem S.one_mem S.one_mem
  exact S.mul_mem (hi _ htwo) hy2

theorem structural {K D : Type} [Field K] [CharZero K] [DivisionRing D] [Algebra K D]
    {n : ℕ} (f : U K n →ₐ[K] D) (hf : Function.Injective f)
    (hfraction : ∀ z : D, ∃ a b : U K n, b ≠ 0 ∧ z = f a * (f b)⁻¹)
    (i : Fin n) (S : Subring D)
    (hc : PairCentralizer (posCoordinate f i) (diffCoordinate f i) ≤ S)
    (hxS : posCoordinate f i ∈ S) (hdS : diffCoordinate f i ∈ S)
    (hinv : ∀ z ∈ S, z⁻¹ ∈ S) : S = ⊤ := by
  let _ : CharZero D := charZero_of_injective_algebraMap (algebraMap K D).injective
  let x := posCoordinate f i
  let d := diffCoordinate f i
  have hx : x ≠ 0 := image_nonzero f hf (rootNonzero i)
  have hh : x * d = image f (grading K n) := by
    change x * (x⁻¹ * image f (grading K n)) = _
    rw [mul_inv_cancel_left₀ hx]
  have hdx : d * x = x * d + 1 := by
    apply pair_of_bracket hx
    change bracket (image f (grading K n)) (image f (root i)) = image f (root i)
    rw [bracket_image, gradeRoot]
  obtain ⟨hp, hm, hn⟩ := taylor hx hdx S hc hxS hdS hinv
  have hgen (a : Sp K n) : image f a ∈ S := by
    obtain ⟨b, c, e, ha, hb, hbx, hcg, hcx, heg⟩ := gradedDecomp i a
    have h1 : image f b ∈ S := by
      apply hp
      · rw [hh, bracket_image, hb]
      · change bracket (image f (root i)) (image f b) = 0
        rw [bracket_image, hbx]
        simp [image]
    have h2 : image f c ∈ S := by
      apply hm
      · rw [hh, bracket_image, hcg]
        simp [image]
      · change bracket (image f (root i)) (bracket (image f (root i)) (image f c)) = 0
        rw [bracket_image, bracket_image, hcx]
        simp [image]
    have h3 : image f e ∈ S := by
      apply hn
      · rw [hh, bracket_image, heg]
        simp [image]
      · change bracket (image f (root i))
            (bracket (image f (root i)) (bracket (image f (root i)) (image f e))) = 0
        rw [bracket_image, bracket_image, bracket_image, rootCube i e]
        simp [image]
    rw [ha]
    simp only [image, map_add] at h1 h2 h3 ⊢
    exact S.add_mem (S.add_mem h1 h2) h3
  have hZ : Subring.center D ≤ S := (Subring.center_le_centralizer _).trans hc
  apply top_unique
  intro z _
  obtain ⟨a, b, _, rfl⟩ := hfraction z
  exact S.mul_mem (image_mem f S hZ hgen a) (hinv _ (image_mem f S hZ hgen b))

end OMA.P_mo_365710_R1_H4_R1_H3_R1_H3

theorem OMA.solution : OMA.R_mo_365710_R1_H4_R1_H3_R1.H3 := by
  intro K _ _ n i D _ _ f hf
  exact OMA.P_mo_365710_R1_H4_R1_H3_R1_H3.structural f hf.1 hf.2 i
