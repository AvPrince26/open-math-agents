import OMAReductions.R_Erdos931_erdos_931_variants_additional_condition_R1
import Mathlib

open Finset

-- Reduction Erdos931.erdos_931.variants.additional_condition.R1.H2.R1
-- Split the eventual distinguishing-prime bound at block length k2 = 3 versus k2 >= 4.

namespace OMA.R_Erdos931_erdos_931_variants_additional_condition_R1_H2_R1

def H1 : Prop :=
  ∀ k₁ k₂ : ℕ, 3 ≤ k₂ → k₂ = 3 → k₂ ≤ k₁ →
    ∃ N : ℕ, ∀ n₁ n₂ : ℕ, N < n₁ → n₁ + k₁ ≤ n₂ → n₂ ≤ 2 * (n₁ + k₁) →
      ∃ p : ℕ, p.Prime ∧
        ¬ ((∃ i ∈ Icc 1 k₁, p ∣ n₁ + i) ↔
           (∃ j ∈ Icc 1 k₂, p ∣ n₂ + j))

def H2 : Prop :=
  ∀ k₁ k₂ : ℕ, 3 ≤ k₂ → 4 ≤ k₂ → k₂ ≤ k₁ →
    ∃ N : ℕ, ∀ n₁ n₂ : ℕ, N < n₁ → n₁ + k₁ ≤ n₂ → n₂ ≤ 2 * (n₁ + k₁) →
      ∃ p : ℕ, p.Prime ∧
        ¬ ((∃ i ∈ Icc 1 k₁, p ∣ n₁ + i) ↔
           (∃ j ∈ Icc 1 k₂, p ∣ n₂ + j))

theorem main : H1 → H2 →
    OMA.R_Erdos931_erdos_931_variants_additional_condition_R1.H2 := by
  intro h1 h2 k₁ k₂ hk₂ hk21
  by_cases h3 : k₂ = 3
  · exact h1 k₁ k₂ hk₂ h3 hk21
  · have h4 : 4 ≤ k₂ := by omega
    exact h2 k₁ k₂ hk₂ h4 hk21

end OMA.R_Erdos931_erdos_931_variants_additional_condition_R1_H2_R1
