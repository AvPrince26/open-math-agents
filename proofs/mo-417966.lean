import OMAStatements.S_mo_417966
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_417966

theorem key {Λ : WeightLattice} (A : WeylAction Λ) (ρ : Λ.carrier) (w : A.W) (wt : Λ.carrier) :
    Λ.add (dotAct A ρ w wt) ρ = A.act w (Λ.add wt ρ) := by
  unfold dotAct
  rw [Λ.add_assoc, Λ.add_left_neg, Λ.add_zero]

theorem coh (i : Nat) (wt : Int) (h0 : i = 0 → wt < 0) (h1 : i = 1 → -2 < wt) :
    cohomDimP1 i wt = 0 := by
  match i with
  | 0 => have := h0 rfl; simp only [cohomDimP1]; rw [if_neg (by omega)]
  | 1 => have := h1 rfl; simp only [cohomDimP1]; rw [if_neg (by omega)]
  | (n + 2) => rfl

end OMA_Helpers

open OMA.S_mo_417966 in
theorem OMA.solution : type_of% @OMA.S_mo_417966.main := by
  refine ⟨?_, ?_⟩
  · intro Λ A ρ
    refine ⟨?_, ?_, OMA_Helpers.key A ρ⟩
    · intro wt
      unfold dotAct
      rw [A.act_one, Λ.add_assoc, Λ.add_comm ρ, Λ.add_left_neg, Λ.add_zero]
    · intro w₁ w₂ wt
      conv_rhs => unfold dotAct
      have h := OMA_Helpers.key A ρ w₂ wt
      unfold dotAct at h ⊢
      rw [h, A.act_mul]
  · intro wt
    refine ⟨?_, ?_, ?_⟩
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · intro w
        cases w <;> simp [dotA1] <;> omega
      · simp [cohomDimP1, lenA1, dotA1, h]
      · intro i hi
        simp only [lenA1] at hi
        exact OMA_Helpers.coh i wt (by omega) (by omega)
    · intro h
      refine ⟨by simp only [dotA1]; omega, ?_⟩
      intro i
      exact OMA_Helpers.coh i wt (by omega) (by omega)
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · intro w
        cases w <;> simp [dotA1] <;> omega
      · simp only [cohomDimP1, lenA1, dotA1]
        rw [if_pos h]
        omega
      · intro i hi
        simp only [lenA1] at hi
        exact OMA_Helpers.coh i wt (by omega) (by omega)
