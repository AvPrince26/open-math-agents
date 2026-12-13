import OMAReductions.R_Erdos640_erdos_640_R2

namespace OMA.R_Erdos640_erdos_640_R2_H2_R1

/-- A clique of odd order 2k+1 has a Hamilton cycle and already suffices. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), ∀ t : Finset (Fin n),
    G.IsNClique (2 * k + 1) t → Erdos640.HasHighChromaticOddCycle G (k + 1)

/-- Local case of lifting. For each fixed neighborhood bound b, only sets
whose internal open neighborhoods have chromatic number below b need be treated.
The resulting threshold may depend arbitrarily on b. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    (∃ N : ℕ, ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
      (N : ℕ∞) ≤ G.chromaticNumber → Erdos640.HasHighChromaticOddCycle G k) →
    ∀ b : ℕ, ∃ N : ℕ, ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), ∀ s : Set (Fin n),
      (∀ v ∈ s, (G.induce (s ∩ G.neighborSet v)).chromaticNumber < (b : ℕ∞)) →
      (N : ℕ∞) ≤ (G.induce s).chromaticNumber →
      Erdos640.HasHighChromaticOddCycle G (k + 1)

theorem main : H1 → H2 → OMA.R_Erdos640_erdos_640_R2.H2 := by
  intro hc hl k hk ih
  have bound : ∀ r : ℕ, ∃ N : ℕ, ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
      ∀ s : Set (Fin n), G.CliqueFreeOn s r →
      ¬ Erdos640.HasHighChromaticOddCycle G (k + 1) →
      (G.induce s).chromaticNumber < (N : ℕ∞) := by
    intro r
    induction r with
    | zero =>
      refine ⟨1, ?_⟩
      intro n G s hf _
      exact False.elim (hf (t := ∅) (by simp) (by simp))
    | succ r hr =>
      obtain ⟨b, hb⟩ := hr
      obtain ⟨N, hN⟩ := hl k hk ih b
      refine ⟨N, ?_⟩
      intro n G s hf hbad
      exact lt_of_not_ge fun h => hbad (hN n G s
        (fun v hv => hb n G _ (SimpleGraph.CliqueFreeOn.of_succ G hf hv) hbad) h)
  obtain ⟨N, hN⟩ := bound (2 * k + 1)
  refine ⟨N, ?_⟩
  intro n G hG
  by_contra hbad
  have hf : G.CliqueFreeOn Set.univ (2 * k + 1) :=
    fun t _ ht => hbad (hc k hk n G t ht)
  exact (hN n G Set.univ hf hbad).not_ge
    (hG.trans (SimpleGraph.chromaticNumber_mono_of_hom
      (SimpleGraph.induceUnivIso G).symm.toHom))

end OMA.R_Erdos640_erdos_640_R2_H2_R1
