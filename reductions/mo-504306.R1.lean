import OMAStatements.S_mo_504306

/-!
# Necessity of `2 ≤ k` and Sign-of-`y` Discharge of `D ≤ 1` for Elliptic Integral Points (mo-504306)

1. For `k = 1`, the minimal curve `y^2 = x^3 + x + m^2` (`m = max H 1`, `A = 1`, `B = m^2`) has two
   distinct integral points `(0, m)` and `(0, -m)` with horizontal separation `0 < 1`, refuting `k = 1`.
2. For every `2 ≤ k`, coloring `P : IntegralPoints A B` by `0 ≤ P.val.2` vs `P.val.2 < 0` forces
   `P.val.1 ≠ Q.val.1` whenever `P ≠ Q` and `color P = color Q`, discharging `D ≤ 1` (`D = 0, 1`)
   unconditionally for all `(A, B)` and reducing `mo-504306` strictly to `2 ≤ k` and `2 ≤ D`.
-/

namespace OMA.R_mo_504306_R1

open OMA.S_mo_504306

/-- Refutation of `k = 1` and unconditional `2`-coloring solution of `D ≤ 1` for all `2 ≤ k`. -/
def H1 : Prop :=
  (¬ ∀ D : ℕ, ∃ H : ℕ,
    ∀ A B : ℤ, H ≤ max A.natAbs B.natAbs →
      4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
      (∀ p : ℕ, p.Prime → ((p : ℤ) ^ 4 ∣ A) → ¬ ((p : ℤ) ^ 6 ∣ B)) →
      ∃ color : IntegralPoints A B → Fin 1,
        ∀ (P Q : IntegralPoints A B), P ≠ Q → color P = color Q →
          D ≤ (P.val.1 - Q.val.1).natAbs) ∧
  ∀ k : ℕ, 2 ≤ k → ∀ D : ℕ, D ≤ 1 → ∀ A B : ℤ,
    ∃ color : IntegralPoints A B → Fin k,
      ∀ (P Q : IntegralPoints A B), P ≠ Q → color P = color Q →
        D ≤ (P.val.1 - Q.val.1).natAbs

/-- Uniform horizontal-separation coloring conjecture restricted to `2 ≤ k` and `2 ≤ D`. -/
def H2 : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧
    ∀ D : ℕ, 2 ≤ D → ∃ H : ℕ,
      ∀ A B : ℤ, H ≤ max A.natAbs B.natAbs →
        4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
        (∀ p : ℕ, p.Prime → ((p : ℤ) ^ 4 ∣ A) → ¬ ((p : ℤ) ^ 6 ∣ B)) →
        ∃ color : IntegralPoints A B → Fin k,
          ∀ (P Q : IntegralPoints A B), P ≠ Q → color P = color Q →
            D ≤ (P.val.1 - Q.val.1).natAbs

theorem main : H1 → H2 → type_of% @OMA.S_mo_504306.main := by
  rintro ⟨_, hle1⟩ ⟨k, hk2, hge2⟩
  refine ⟨k, by omega, fun D => ?_⟩
  by_cases hD : D ≤ 1
  · exact ⟨0, fun A B _ _ _ => hle1 k hk2 D hD A B⟩
  · exact hge2 D (by omega)

end OMA.R_mo_504306_R1
