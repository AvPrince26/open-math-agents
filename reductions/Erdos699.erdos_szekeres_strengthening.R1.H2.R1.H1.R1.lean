import OMAReductions.R_Erdos699_erdos_szekeres_strengthening_R1_H2_R1
import Mathlib

open Finset Filter

-- Reduction Erdos699.erdos_szekeres_strengthening.R1.H2.R1.H1.R1
-- Split the width-power prime-gap leaf at width = n versus width < n.

namespace OMA.R_Erdos699_erdos_szekeres_strengthening_R1_H2_R1_H1_R1

private def Core (start : ℕ) : Prop :=
  ∀ n width : ℕ, start ≤ n → width ≤ n → n ^ 2 ≤ width ^ 3 →
    ∃ prime ∈ Nat.primesLE n, n - width < prime

def H1 : Prop := ∃ start : ℕ, ∀ n width : ℕ, start ≤ n → width ≤ n →
  n ^ 2 ≤ width ^ 3 → width = n →
    ∃ prime ∈ Nat.primesLE n, n - width < prime

def H2 : Prop := ∃ start : ℕ, ∀ n width : ℕ, start ≤ n → width ≤ n →
  n ^ 2 ≤ width ^ 3 → width < n →
    ∃ prime ∈ Nat.primesLE n, n - width < prime

theorem main : H1 → H2 →
    OMA.R_Erdos699_erdos_szekeres_strengthening_R1_H2_R1.H1 := by
  intro h1 h2
  obtain ⟨s1, hs1⟩ := h1
  obtain ⟨s2, hs2⟩ := h2
  refine ⟨max s1 s2, fun n width hn hwn hpow => ?_⟩
  by_cases hweq : width = n
  · exact hs1 n width (by omega) hwn hpow hweq
  · have hwlt : width < n := by omega
    exact hs2 n width (by omega) hwn hpow hwlt

end OMA.R_Erdos699_erdos_szekeres_strengthening_R1_H2_R1_H1_R1
