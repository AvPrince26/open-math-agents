import OMAReductions.R_Erdos931_erdos_931_R1_H2_R2
import Mathlib

-- Reduction Erdos931.erdos_931.R1.H2.R2.H1.R1
-- Discharge D = 0 vacuously and split D = 1 from D >= 2.

namespace OMA.R_Erdos931_erdos_931_R1_H2_R2_H1_R1

def H1 : Prop :=
  ∀ B D : ℕ, D = 1 → ∃ M : ℕ, ∀ u v : ℕ, 0 < u → 0 < v → u ≠ v →
    u ≤ v + D → v ≤ u + D → (∀ p : ℕ, p.Prime → p ∣ u * v → p ≤ B) → u ≤ M

def H2 : Prop :=
  ∀ B D : ℕ, 2 ≤ D → ∃ M : ℕ, ∀ u v : ℕ, 0 < u → 0 < v → u ≠ v →
    u ≤ v + D → v ≤ u + D → (∀ p : ℕ, p.Prime → p ∣ u * v → p ≤ B) → u ≤ M

theorem main : H1 → H2 → OMA.R_Erdos931_erdos_931_R1_H2_R2.H1 := by
  intro h1 h2 B D
  by_cases hD0 : D = 0
  · subst D
    refine ⟨0, fun u v hu hv hne h1le h2le hp => ?_⟩
    omega
  · by_cases hD1 : D = 1
    · exact h1 B D hD1
    · have hge2 : 2 ≤ D := by omega
      exact h2 B D hge2

end OMA.R_Erdos931_erdos_931_R1_H2_R2_H1_R1
