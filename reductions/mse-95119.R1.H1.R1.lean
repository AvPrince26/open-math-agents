import OMAReductions.R_mse_95119_R1

/-!
# Reduction of mse-95119.R1.H1 via composite settlement at `k = 1` and modulo-72 stabilization

For `k = 1`, `36 ^ 2 ^ (2 * 1) + 1 = 36 ^ 4 + 1 = 1679617 = 17 * 98801`, which is composite.
Moreover, for every `k ≥ 2`, `2 ^ (2 * k) ≥ 2`, and since `72 ∣ 36 ^ 2 = 1296`, every higher
generalized Fermat candidate satisfies `(36 ^ 2 ^ (2 * k) + 1) % 72 = 1`.
-/

namespace OMA.R_mse_95119_R1_H1_R1

/-- Composite settlement at `k = 1` and `1 (mod 72)` congruence for all `k ≥ 2`. -/
def H1 : Prop :=
  ¬ (36 ^ 2 ^ (2 * 1) + 1).Prime ∧
    ∀ k : ℕ, 2 ≤ k → (36 ^ 2 ^ (2 * k) + 1) % 72 = 1

/-- Finiteness of generalized Fermat primes `36 ^ 2 ^ (2 * k) + 1` in the `1 (mod 72)` tail `k ≥ 2`. -/
def H2 : Prop :=
  (∀ k : ℕ, 2 ≤ k → (36 ^ 2 ^ (2 * k) + 1) % 72 = 1) →
    {k : ℕ | 2 ≤ k ∧ (36 ^ 2 ^ (2 * k) + 1).Prime}.Finite

theorem main : H1 → H2 → OMA.R_mse_95119_R1.H1 := by
  rintro ⟨hk1, hmod⟩ htail
  refine ((htail hmod).insert 0).subset ?_
  intro k hk
  simp only [Set.mem_setOf_eq] at hk
  rcases k with _ | _ | k
  · exact Set.mem_insert 0 _
  · exact (hk1 hk).elim
  · exact Set.mem_insert_of_mem 0 ⟨by omega, hk⟩

end OMA.R_mse_95119_R1_H1_R1
