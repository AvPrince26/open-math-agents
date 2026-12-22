import OMAReductions.R_oeis_a144743_R1_H2_R1_H2_R1
import Mathlib

open OMA.S_oeis_a144743

private lemma a_mod_seven : ∀ n : ℕ, 1 ≤ n → a n % 7 = 5
  | 0, h => by omega
  | 1, _ => by decide
  | n + 2, _ => by
      have ih := a_mod_seven (n + 1) (by omega)
      have hq : a (n + 1) = 7 * (a (n + 1) / 7) + 5 := by omega
      change (a (n + 1) ^ 2 - a (n + 1) - 1) % 7 = 5
      rw [hq]
      ring_nf
      omega

private lemma sq_mod_seven_ne (s : ℤ) : s ^ 2 % 7 ≠ 3 ∧ s ^ 2 % 7 ≠ 5 := by
  have hr : s % 7 = 0 ∨ s % 7 = 1 ∨ s % 7 = 2 ∨ s % 7 = 3 ∨
      s % 7 = 4 ∨ s % 7 = 5 ∨ s % 7 = 6 := by omega
  rcases hr with h | h | h | h | h | h | h <;>
    (have hsq : s = 7 * (s / 7) + (s % 7) := by omega;
     rw [h] at hsq; rw [hsq]; ring_nf; omega)

theorem OMA.solution : OMA.R_oeis_a144743_R1_H2_R1_H2_R1.H1 := by
  intro n hn c _ _ hcm ⟨s, hs⟩
  have ha7 : a n % 7 = 5 := a_mod_seven n (by omega)
  have haq : a n = 7 * (a n / 7) + 5 := by omega
  have hsq_ne := sq_mod_seven_ne s
  have hrhs_mod : ((a n ^ 2 - 1) * (c ^ 2 - 1) + 1) % 7 = 3 ∨
      ((a n ^ 2 - 1) * (c ^ 2 - 1) + 1) % 7 = 5 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcm
    rcases hcm with hc | hc | hc <;>
      (have hcq : c = 7 * (c / 7) + (c % 7) := by omega;
       rw [hc] at hcq; rw [haq, hcq]; ring_nf; omega)
  rw [hs] at hsq_ne
  rcases hrhs_mod with h3 | h5
  · exact hsq_ne.1 h3
  · exact hsq_ne.2 h5
