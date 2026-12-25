import OMAReductions.R_oeis_a401314_R2_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
-- Source: https://oeis.org/A401314 (Miquel Cerda)
/-!
For starts 54 i + 17, 0 ≤ i < 1024, the optimal uniform bound on the
first time to reach 1 is 221 moves. We work with doubled states, so the
stopping state is 2. This only concerns a finite progression of starts.
-/

open OMA.S_oeis_a401314

namespace FirstVisit

private def hits : ℕ → ℕ → Bool
  | 0, y => y == 2
  | k+1, y => (y == 2) || hits k (step y)

private theorem hits_iff (k y : ℕ) :
    hits k y = true ↔ ∃ t ≤ k, step^[t] y = 2 := by
  induction k generalizing y with
  | zero => simp [hits]
  | succ k ih =>
    rw [hits, Bool.or_eq_true, beq_iff_eq, ih]
    constructor
    · rintro (h | ⟨t, ht, h⟩)
      · exact ⟨0, Nat.zero_le _, h⟩
      · exact ⟨t+1, Nat.succ_le_succ ht, h⟩
    · rintro ⟨_ | t, ht, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨t, Nat.le_of_succ_le_succ ht, h⟩

private def allBefore (f : ℕ → Bool) : ℕ → Bool :=
  Nat.rec true (fun i ok => ok && f i)

private theorem of_allBefore {f : ℕ → Bool} {n : ℕ} (h : allBefore f n = true)
    (i : ℕ) (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (allBefore f n && f n) = true at h
    obtain ⟨h, hf⟩ := Bool.and_eq_true_iff.mp h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · exact ih h hlt
    · exact hf

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked :
    allBefore (fun i => hits 221 (2 * (54 * i + 17))) 1024 = true := by decide +kernel

theorem bounded (i : ℕ) (hi : i < 1024) :
    ∃ t ≤ 221, step^[t] (2 * (54 * i + 17)) = 2 :=
  (hits_iff _ _).mp (of_allBefore checked i hi)

-- No smaller bound works: even allowing a visit at time zero, this
-- particular trajectory avoids 2 during the entire shorter interval.
theorem sharp (t : ℕ) (ht : t < 221) : step^[t] (2 * (54 * 735 + 17)) ≠ 2 := by
  intro h
  have absent : hits 220 (2 * (54 * 735 + 17)) = false := by decide +kernel
  have seen := (hits_iff _ _).mpr ⟨t, Nat.le_of_lt_succ ht, h⟩
  exact Bool.false_ne_true (absent.symm.trans seen)

end FirstVisit

theorem OMA.solution : OMA.R_oeis_a401314_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro i _ hi
  obtain ⟨t, _, h⟩ := FirstVisit.bounded i (by omega)
  exact ⟨t, h⟩
