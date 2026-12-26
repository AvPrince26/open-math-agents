import OMAReductions.R_OeisA108866_conjecture_R1_H1_R1_H3_R1

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem certificate : ∀ p : Fin 301, 17 < p.val → p.val.Prime →
    ¬ p.val ^ 3 ∣ (harmonic (p.val - 1)).num.natAbs := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA108866_conjecture_R1_H1_R1_H3_R1.H1 := by
  intro p e h hp hl _ hv
  simp only [one_div, padicValRat_def, padicValInt] at hv
  change 3 ≤ (padicValNat p (harmonic (p - 1)).num.natAbs : ℤ) - padicValNat p (harmonic (p - 1)).den at hv
  exfalso
  apply certificate ⟨p, by omega⟩ hl hp
  change p ^ 3 ∣ (harmonic (p - 1)).num.natAbs
  exact (padicValNat_dvd_iff_of_ne_one hp.ne_one 3 _).2 (.inr (by omega))
