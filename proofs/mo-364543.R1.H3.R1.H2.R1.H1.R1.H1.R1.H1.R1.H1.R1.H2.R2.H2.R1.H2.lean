import OMAReductions.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2

private def intNormSq (v : Fin 3 → ℤ) : ℤ := v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2

private def parityStatement : Prop :=
  ∀ (N : ℕ), 0 < N → ∀ (a p q s : Fin 3 → ℤ),
    intNormSq a = (N : ℤ) ^ 2 → intNormSq p = (N : ℤ) ^ 2 →
    intNormSq q = (N : ℤ) ^ 2 → intNormSq s = (N : ℤ) ^ 2 →
    (∀ j, 2 * a j + p j + q j = s j) → False
private lemma square_mod_four (x : ℤ) : x ^ 2 % 4 = x % 2 := by
  let k := x / 2
  let r := x % 2
  have hx : x = 2 * k + r := by dsimp [k, r]; omega
  have he : x ^ 2 = r ^ 2 + 4 * (k * k + k * r) := by rw [hx]; ring
  change x ^ 2 % 4 = r
  have hr : r = 0 ∨ r = 1 := by dsimp [r]; omega
  rcases hr with hr | hr <;> rw [he, hr] <;> norm_num

private lemma norm_mod_four (v : Fin 3 → ℤ) :
    intNormSq v % 4 = v 0 % 2 + v 1 % 2 + v 2 % 2 := by
  unfold intNormSq
  rw [Int.add_emod, Int.add_emod (v 0 ^ 2) (v 1 ^ 2)]
  simp only [square_mod_four]
  omega

private lemma half_coordinates {v : Fin 3 → ℤ} {N : ℕ} (hN : N % 2 = 0)
    (h : intNormSq v = (N : ℤ) ^ 2) (j : Fin 3) : v j = 2 * (v j / 2) := by
  have ht := norm_mod_four v
  rw [h, square_mod_four] at ht
  have hn : (N : ℤ) % 2 = 0 := by exact_mod_cast hN
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> decide
  rcases hj with rfl | rfl | rfl <;> omega

private lemma half_norm {v : Fin 3 → ℤ} {N : ℕ} (hN : N % 2 = 0)
    (h : intNormSq v = (N : ℤ) ^ 2) : intNormSq (fun j => v j / 2) = ((N / 2 : ℕ) : ℤ) ^ 2 := by
  have hn : (N : ℤ) = 2 * ((N / 2 : ℕ) : ℤ) := by
    exact_mod_cast (show N = 2 * (N / 2) by omega)
  unfold intNormSq at h ⊢
  change (v 0 / 2) ^ 2 + (v 1 / 2) ^ 2 + (v 2 / 2) ^ 2 = _
  calc
    _ = (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) / 4 := by
      conv_rhs =>
        rw [half_coordinates hN h 0, half_coordinates hN h 1, half_coordinates hN h 2]
      have he : (2 * (v 0 / 2)) ^ 2 + (2 * (v 1 / 2)) ^ 2 + (2 * (v 2 / 2)) ^ 2 =
          4 * ((v 0 / 2) ^ 2 + (v 1 / 2) ^ 2 + (v 2 / 2) ^ 2) := by ring
      rw [he]
      omega
    _ = _ := by
      rw [h, hn]
      have he : (2 * ((N / 2 : ℕ) : ℤ)) ^ 2 = 4 * (((N / 2 : ℕ) : ℤ) ^ 2) := by ring
      rw [he]
      omega

private lemma odd_coordinate_sum {v : Fin 3 → ℤ} {N : ℕ} (hN : N % 2 = 1)
    (h : intNormSq v = (N : ℤ) ^ 2) :
    (v 0 + v 1 + v 2) % 2 = 1 := by
  have ht := norm_mod_four v
  rw [h, square_mod_four] at ht
  have hn : (N : ℤ) % 2 = 1 := by exact_mod_cast hN
  omega

theorem no_integral_head : parityStatement := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hN a p q s ha hp hq hs hforce
    by_cases hn : N % 2 = 0
    · apply ih (N / 2) (by omega) (by omega)
        (fun j => a j / 2) (fun j => p j / 2) (fun j => q j / 2) (fun j => s j / 2)
        (half_norm hn ha) (half_norm hn hp) (half_norm hn hq) (half_norm hn hs)
      intro j
      have hj := hforce j
      calc
        _ = (2 * a j + p j + q j) / 2 := by
          conv_rhs =>
            rw [half_coordinates hn ha j, half_coordinates hn hp j,
              half_coordinates hn hq j]
          omega
        _ = _ := by rw [hj]
    · have hNodd : N % 2 = 1 := by omega
      have hp' := odd_coordinate_sum hNodd hp
      have hq' := odd_coordinate_sum hNodd hq
      have hs' := odd_coordinate_sum hNodd hs
      have hsum := congrArg₂ (· + ·) (congrArg₂ (· + ·) (hforce 0) (hforce 1)) (hforce 2)
      omega

end OMA.P_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2

theorem OMA.solution : OMA.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.H2 :=
  OMA.P_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2.no_integral_head
