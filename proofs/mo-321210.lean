import OMAStatements.S_mo_321210
import Mathlib.LinearAlgebra.Matrix.SchurComplement

open Matrix

lemma OMA.det_scalar_sub_cycle {n : ℕ} (a b : Matrix (Fin n) (Fin n) (Polynomial ℤ)) :
    (Matrix.scalar (Fin n) Polynomial.X - a * b).det =
      (Matrix.scalar (Fin n) Polynomial.X - b * a).det := by
  let d : Matrix (Fin n) (Fin n) (Polynomial ℤ) := Matrix.scalar (Fin n) Polynomial.X
  change (d - a * b).det = (d - b * a).det
  have hd : d.det ≠ 0 := by
    change (Matrix.diagonal (fun _ : Fin n => (Polynomial.X : Polynomial ℤ))).det ≠ 0
    simp [Matrix.det_diagonal, Polynomial.X_ne_zero]
  have hc : d * b = b * d := by
    change Matrix.diagonal (fun _ : Fin n => (Polynomial.X : Polynomial ℤ)) * b =
      b * Matrix.diagonal (fun _ : Fin n => (Polynomial.X : Polynomial ℤ))
    apply Matrix.ext
    intro i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    exact mul_comm _ _
  have h : fromBlocks 1 0 (-b) d * fromBlocks d a b 1 =
      fromBlocks d a 0 (d - b * a) := by
    rw [fromBlocks_multiply]
    simp [hc, sub_eq_add_neg, add_comm]
  apply mul_left_cancel₀ hd
  have e := congrArg Matrix.det h
  rwa [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul,
    Matrix.det_fromBlocks_one₂₂, Matrix.det_fromBlocks_zero₂₁] at e

theorem OMA.solution : type_of% @OMA.S_mo_321210.main := by
  intro n A B
  simpa only [Matrix.charpoly, Matrix.charmatrix, map_mul] using
    OMA.det_scalar_sub_cycle (Polynomial.C.mapMatrix A) (Polynomial.C.mapMatrix B)
