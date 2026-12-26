import OMAStatements.S_mo_191916
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace OMA.P_mo_191916
open OMA.S_mo_191916

lemma vv : v * vinv = 1 := by
  simp only [v, vinv, ← LaurentPolynomial.T_add]
  norm_num [LaurentPolynomial.T_zero]

lemma coeff_v (d : ℤ) (hd : d ≤ 0) : v.coeff d = 0 := by
  simp only [v, LaurentPolynomial.T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs <;> first | (exfalso; omega) | rfl

lemma bar_zero (f : L) (hb : bar f = f) (h : ∀ d : ℤ, d ≤ 0 → f.coeff d = 0) : f = 0 := by
  refine LaurentPolynomial.ext fun d => ?_
  have : f.coeff d = 0 := by
    rcases le_or_gt d 0 with hd | hd
    · exact h d hd
    · rw [← hb]
      simp only [bar, LaurentPolynomial.invert_apply]
      exact h _ (by omega)
  simpa using this

lemma eig0 (x : ℤ → L) :
    (C0 x = fun m => (v + vinv) * x m) ↔ (∀ m : ℤ, m % 2 = 0 → x (m - 1) = v * x m) := by
  constructor
  · intro h m hm
    have := congrFun h m
    simp only [C0, hm, if_true] at this
    linear_combination this
  · intro h
    funext m
    simp only [C0]
    split_ifs with hm
    · linear_combination h m hm
    · have H := h (m + 1) (by omega)
      rw [add_sub_cancel_right] at H
      linear_combination (-vinv) * H - x (m + 1) * vv

lemma eig1 (x : ℤ → L) :
    (C1 x = fun m => (v + vinv) * x m) ↔ (∀ m : ℤ, m % 2 = 1 → x (m - 1) = v * x m) := by
  constructor
  · intro h m hm
    have := congrFun h m
    have hm' : ¬ m % 2 = 0 := by omega
    simp only [C1, hm', if_false] at this
    linear_combination this
  · intro h
    funext m
    simp only [C1]
    split_ifs with hm
    · have H := h (m + 1) (by omega)
      rw [add_sub_cancel_right] at H
      linear_combination (-vinv) * H - x (m + 1) * vv
    · linear_combination h m (by omega)

lemma uniq (n : ℤ) (x : ℤ → L) (r : ℤ) (hn : n % 2 = r) (h1 : x n = 1)
    (hgt : ∀ m : ℤ, m > n → x m = 0)
    (hx : ∀ m : ℤ, m % 2 = r → x (m - 1) = v * x m)
    (hz : ∀ m : ℤ, m < n → m % 2 = r → x m = 0) : x = P n := by
  funext m
  simp only [P, p]
  split_ifs with e1 e2
  · subst e1; exact h1
  · subst e2; rw [hx n hn, h1, mul_one]
  · rcases lt_or_gt_of_ne e1 with hlt | hgt'
    · by_cases hm : m % 2 = r
      · exact hz m hlt hm
      · have H := hx (m + 1) (by omega)
        rw [add_sub_cancel_right] at H
        rw [H, hz (m + 1) (by omega) (by omega), mul_zero]
    · exact hgt m hgt'

end OMA.P_mo_191916

open OMA.S_mo_191916 OMA.P_mo_191916

/-- Direct case analysis on parities using v * v⁻¹ = 1; bar-invariant polynomials in vℤ[v] vanish. -/
theorem OMA.solution : type_of% @OMA.S_mo_191916.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, eig0, eig1, ?_, ?_⟩
  · intro x
    funext n
    simp only [C0]
    split_ifs <;> (try (exfalso; omega)) <;>
      simp only [sub_add_cancel, add_sub_cancel_right] <;> linear_combination (-x n) * vv
  · intro x
    funext n
    simp only [C1]
    split_ifs <;> (try (exfalso; omega)) <;>
      simp only [sub_add_cancel, add_sub_cancel_right] <;> linear_combination (-x n) * vv
  · intro n; simp [p]
  · intro m n h
    simp only [p]
    split_ifs <;> first | (exfalso; omega) | rfl
  · intro m n h d hd
    simp only [p]
    split_ifs
    · exfalso; omega
    · exact coeff_v d hd
    · simp
  · intro n hn; funext m; simp only [C0, P, p]
    split_ifs <;> first | (exfalso; omega) | ring1 | linear_combination vv | linear_combination (-1 : L) * vv
  · intro n hn; funext m; simp only [C1, P, p]
    split_ifs <;> first | (exfalso; omega) | ring1 | linear_combination vv | linear_combination (-1 : L) * vv
  · intro n hn; funext m; simp only [C1, P, p]
    split_ifs <;> first | (exfalso; omega) | ring1 | linear_combination vv | linear_combination (-1 : L) * vv
  · intro n hn; funext m; simp only [C0, P, p]
    split_ifs <;> first | (exfalso; omega) | ring1 | linear_combination vv | linear_combination (-1 : L) * vv
  · intro n x hn h1 hgt heig hbar
    exact uniq n x 0 hn h1 hgt ((eig0 x).1 heig)
      (fun m hm hm2 => bar_zero _ (hbar m hm hm2).1 (hbar m hm hm2).2)
  · intro n x hn h1 hgt heig hbar
    exact uniq n x 1 hn h1 hgt ((eig1 x).1 heig)
      (fun m hm hm2 => bar_zero _ (hbar m hm hm2).1 (hbar m hm hm2).2)
