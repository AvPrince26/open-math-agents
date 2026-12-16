import OMAReductions.R_Erdos931_erdos_931_variants_additional_condition_R2
import Mathlib

open Finset

-- Reduction Erdos931.erdos_931.variants.additional_condition.R2.H2.R1
-- Split the two boundary-strip conclusions according to which distance to the endpoints is smaller.

namespace OMA.R_Erdos931_erdos_931_variants_additional_condition_R2_H2_R1

private def Prem (k l x y : ℕ) : Prop :=
  3 ≤ l ∧ l ≤ k ∧ x + k ≤ y ∧ y ≤ 2 * (x + k) ∧
    (∏ i ∈ Icc 1 k, (x + i)).primeFactors =
      (∏ j ∈ Icc 1 l, (y + j)).primeFactors

def H1 : Prop :=
  ∀ k l : ℕ, 3 ≤ l → l ≤ k → ∃ D : ℕ,
    ∀ x y : ℕ, Prem k l x y →
      y - (x + k) ≤ 2 * (x + k) - y →
      y - (x + k) ≤ D

def H2 : Prop :=
  ∀ k l : ℕ, 3 ≤ l → l ≤ k → ∃ D : ℕ,
    ∀ x y : ℕ, Prem k l x y →
      2 * (x + k) - y ≤ y - (x + k) →
      2 * (x + k) - y ≤ D

theorem main : H1 → H2 →
    OMA.R_Erdos931_erdos_931_variants_additional_condition_R2.H2 := by
  intro h1 h2 k l hl hk
  obtain ⟨D1, hD1⟩ := h1 k l hl hk
  obtain ⟨D2, hD2⟩ := h2 k l hl hk
  refine ⟨max D1 D2, fun x y hsep hy heq => ?_⟩
  have hprem : Prem k l x y := ⟨hl, hk, hsep, hy, heq⟩
  rcases le_total (y - (x + k)) (2 * (x + k) - y) with hle | hle
  · have hb := hD1 x y hprem hle
    left
    omega
  · have hb := hD2 x y hprem hle
    right
    omega

end OMA.R_Erdos931_erdos_931_variants_additional_condition_R2_H2_R1
