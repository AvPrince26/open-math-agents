import OMAReductions.R_Erdos931_erdos_931_R1_H2_R1
import Mathlib

open Finset

-- Reduction Erdos931.erdos_931.R1.H2.R1.H1.R1
-- Split the equal-length block case k1 = k2 out of the finiteness leaf.

namespace OMA.R_Erdos931_erdos_931_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ k₁ k₂ : ℕ, 3 ≤ k₂ → k₂ ≤ k₁ → k₁ = k₂ → ∃ B : ℕ,
    ∀ n₁ n₂ : ℕ, n₁ + k₁ ≤ n₂ →
      (∏ i ∈ Icc 1 k₁, (n₁ + i)).primeFactors =
        (∏ j ∈ Icc 1 k₂, (n₂ + j)).primeFactors →
      4 ≤ (∏ j ∈ Icc 1 k₂, (n₂ + j)).primeFactors.card → n₁ ≤ B

def H2 : Prop :=
  ∀ k₁ k₂ : ℕ, 3 ≤ k₂ → k₂ ≤ k₁ → k₂ < k₁ → ∃ B : ℕ,
    ∀ n₁ n₂ : ℕ, n₁ + k₁ ≤ n₂ →
      (∏ i ∈ Icc 1 k₁, (n₁ + i)).primeFactors =
        (∏ j ∈ Icc 1 k₂, (n₂ + j)).primeFactors →
      4 ≤ (∏ j ∈ Icc 1 k₂, (n₂ + j)).primeFactors.card → n₁ ≤ B

theorem main : H1 → H2 → OMA.R_Erdos931_erdos_931_R1_H2_R1.H1 := by
  intro h1 h2 k₁ k₂ hk₂ hk₁
  by_cases heq : k₁ = k₂
  · exact h1 k₁ k₂ hk₂ hk₁ heq
  · have hlt : k₂ < k₁ := by omega
    exact h2 k₁ k₂ hk₂ hk₁ hlt

end OMA.R_Erdos931_erdos_931_R1_H2_R1_H1_R1
