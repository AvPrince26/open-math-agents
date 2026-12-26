import OMAReductions.R_mse_5097283_R1_H2_R1_H2_R1

private theorem checked : ∀ i : Fin 1001,
    let a := 3 ^ (i.val + 5002)
    let b := 2 ^ (i.val + 5002)
    let r := a % b
    b ≤ 3 * r → 3 * r < 2 * b → a ≤ (2 * b - 3 * r) * b := by
  decide +kernel

theorem OMA.solution : OMA.R_mse_5097283_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  have h := checked ⟨n - 5001, by omega⟩
  dsimp only at h
  rw [show n - 5001 + 5002 = n + 1 by omega] at h
  exact h
