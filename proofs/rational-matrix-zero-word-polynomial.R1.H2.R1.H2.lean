import OMAReductions.R_rational_matrix_zero_word_polynomial_R1_H2_R1

/-!
# Shortest Singular Word (`rational-matrix-zero-word-polynomial.R1.H2.R1.H2`)

Proves `OMA.R_rational_matrix_zero_word_polynomial_R1_H2_R1.H2` with universal
constants `c = 1`, `e = 0`: if a word `w` evaluates to the zero `d × d` matrix
(`d ≥ 2`), multiplicativity of the determinant forces at least one generator
letter `a` to have zero determinant, giving the length-1 singular word `[a]`.
-/

namespace ShortestSingularWord

open OMA.S_rational_matrix_zero_word_polynomial
open scoped BigOperators

private lemma fin_foldl_add_eq_sum :
    ∀ {d : ℕ} (f : Fin d → ℚ) (acc : ℚ),
      Fin.foldl d (fun s k => s + f k) acc = acc + ∑ k : Fin d, f k
  | 0, _, acc => by simp
  | d + 1, f, acc => by
    rw [Fin.foldl_succ, fin_foldl_add_eq_sum (fun k => f k.succ) (acc + f 0), Fin.sum_univ_succ]
    ring

private lemma mul_eq_matrix_mul {d : ℕ} (P Q : M d) :
    Matrix.of (mul P Q) = Matrix.of P * Matrix.of Q := by
  ext i j
  simp only [Matrix.of_apply, mul, Matrix.mul_apply, fin_foldl_add_eq_sum, zero_add]

private lemma one_eq_matrix_one (d : ℕ) :
    Matrix.of (one d) = (1 : Matrix (Fin d) (Fin d) ℚ) := by
  ext i j
  simp [one, Matrix.one_apply]

private lemma det_foldl_ne_zero {d m : ℕ} (A : Fin m → M d)
    (hall : ∀ a : Fin m, (Matrix.of (A a)).det ≠ 0) :
    ∀ (w : List (Fin m)) (P : M d),
      (Matrix.of P).det ≠ 0 →
      (Matrix.of (w.foldl (fun Q a => mul Q (A a)) P)).det ≠ 0
  | [], _, hP => hP
  | a :: w, P, hP => by
    simp only [List.foldl_cons]
    apply det_foldl_ne_zero A hall w (mul P (A a))
    rw [mul_eq_matrix_mul, Matrix.det_mul]
    exact mul_ne_zero hP (hall a)

end ShortestSingularWord

theorem OMA.solution : OMA.R_rational_matrix_zero_word_polynomial_R1_H2_R1.H2 := by
  refine ⟨1, 0, ?_⟩
  intro d m A hd _ _ ⟨w, hw⟩
  have hex : ∃ a : Fin m, (Matrix.of (A a)).det = 0 := by
    by_contra h
    have hall : ∀ a : Fin m, (Matrix.of (A a)).det ≠ 0 := fun a ha => h ⟨a, ha⟩
    have hdet : (Matrix.of (OMA.S_rational_matrix_zero_word_polynomial.word A w)).det ≠ 0 := by
      unfold OMA.S_rational_matrix_zero_word_polynomial.word
      apply ShortestSingularWord.det_foldl_ne_zero A hall w
      rw [ShortestSingularWord.one_eq_matrix_one, Matrix.det_one]
      exact one_ne_zero
    have hzero : Matrix.of (OMA.S_rational_matrix_zero_word_polynomial.word A w) =
        (0 : Matrix (Fin d) (Fin d) ℚ) := by
      ext i j
      exact hw i j
    have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    rw [hzero, Matrix.det_zero] at hdet
    exact hdet rfl
  obtain ⟨a, ha⟩ := hex
  refine ⟨[a], by simp, ?_⟩
  unfold OMA.S_rational_matrix_zero_word_polynomial.word
  simp only [List.foldl_cons, List.foldl_nil]
  rw [ShortestSingularWord.mul_eq_matrix_mul, ShortestSingularWord.one_eq_matrix_one,
    Matrix.one_mul, ha]
