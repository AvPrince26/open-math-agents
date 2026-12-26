import OMAReductions.R_mo_487119_R2_H2_R1
import Mathlib

open OMA.S_mo_487119 (finalB)

private theorem finite : ∀ j : Fin 150,
    let k := 2*j.val+1
    k ≠ 1 → k ≠ 5 → finalB k = k →
    k.Prime ∧ (2*k-1).Prime ∧ (3*k-2).Prime := by
  decide +kernel

theorem OMA.solution : OMA.R_mo_487119_R2_H2_R1.H1 := by
  intro k hk ho
  let j : Fin 150 := ⟨k / 2, by omega⟩
  have h : 2*j.val+1 = k := by dsimp [j]; omega
  have h' := finite j
  dsimp only at h'
  rw [h] at h'
  exact h'
