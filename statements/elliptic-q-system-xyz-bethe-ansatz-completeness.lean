import Mathlib

/-!
# Completeness of the elliptic Q-system for the XYZ spin chain

Source: problem `elliptic-q-system-xyz-bethe-ansatz-completeness` of Left to Solve.

For the periodic spin one-half XYZ chain of even length, does the elliptic Q-system produce ALL
and ONLY the eigenvalues of the transfer matrix? That is, is every solution of the system
physical, and does every eigenvalue come from a solution for one of the four choices of the two
parities? The conjecture is supported numerically for lengths up to twelve and is open.

Encoding of the theta functions. The four Jacobi theta functions are written out as their series
in the nome, so the normalization the entry fixes - simple zeros of the first exactly at the
period lattice, with its two quasi-periodicity relations - holds by construction rather than by
assumption, and the entry's index shift, with the fifth function equal to the first, is kept.

Encoding of the transfer matrix. The quantum space is the configurations of spins on the sites,
and the transfer matrix element between two configurations is the TRACE over the auxiliary space
of the ordered product, over the sites, of the two-by-two auxiliary blocks of the R-matrix at the
site's pair of spins. That is exactly the trace of the monodromy matrix, written without any
tensor-product machinery. An eigenvalue is a function of the spectral parameter for which some
NON-ZERO vector, INDEPENDENT of that parameter, is an eigenvector for every value of it, as the
entry insists.

Encoding of the Q-system. The two seed functions are the entry's: a power of the first theta
function, and the Bethe polynomial built from the roots with its exponential prefactor, the roots
satisfying the sum rule modulo the integers. The four remaining functions are quantified over,
constrained by the entry's two difference relations and two bilinear relations and required to be
ENTIRE, which is the analyticity condition that makes the system a finite set of equations rather
than a tautology. The associated function is the entry's combination, equivalent to Baxter's
relation.

`main` asserts both halves of the conjecture; a proof of its negation is a solution that is not
physical or an eigenvalue that no solution produces.
-/

namespace OMA.S_elliptic_q_system_xyz_bethe_ansatz_completeness

/-- The first Jacobi theta function. -/
noncomputable def th1 (tau u : ℂ) : ℂ :=
  -Complex.I * ∑' n : ℤ, (-1 : ℂ) ^ n *
    Complex.exp (Real.pi * Complex.I * tau * ((n : ℂ) + 1 / 2) ^ 2 +
      (2 * (n : ℂ) + 1) * Real.pi * Complex.I * u)

/-- The second Jacobi theta function. -/
noncomputable def th2 (tau u : ℂ) : ℂ :=
  ∑' n : ℤ, Complex.exp (Real.pi * Complex.I * tau * ((n : ℂ) + 1 / 2) ^ 2 +
    (2 * (n : ℂ) + 1) * Real.pi * Complex.I * u)

/-- The third Jacobi theta function. -/
noncomputable def th3 (tau u : ℂ) : ℂ :=
  ∑' n : ℤ, Complex.exp (Real.pi * Complex.I * tau * (n : ℂ) ^ 2 +
    2 * (n : ℂ) * Real.pi * Complex.I * u)

/-- The fourth Jacobi theta function. -/
noncomputable def th4 (tau u : ℂ) : ℂ :=
  ∑' n : ℤ, (-1 : ℂ) ^ n * Complex.exp (Real.pi * Complex.I * tau * (n : ℂ) ^ 2 +
    2 * (n : ℂ) * Real.pi * Complex.I * u)

/-- The theta functions as indexed in the entry, the fifth being the first. -/
noncomputable def thi (a : ℕ) (tau u : ℂ) : ℂ :=
  if a = 2 then th2 tau u else if a = 3 then th3 tau u else if a = 4 then th4 tau u
  else th1 tau u

/-- The identity and the three Pauli matrices. -/
noncomputable def sg (a : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  if a = 1 then Matrix.of ![![0, 1], ![1, 0]]
  else if a = 2 then Matrix.of ![![0, -Complex.I], ![Complex.I, 0]]
  else if a = 3 then Matrix.of ![![1, 0], ![0, -1]]
  else Matrix.of ![![1, 0], ![0, 1]]

/-- The weights of the R-matrix. -/
noncomputable def wt (tau eta : ℂ) (a : Fin 4) (u : ℂ) : ℂ :=
  th1 tau eta * thi (5 - a.val) tau (u + eta / 2) / (2 * thi (5 - a.val) tau (eta / 2))

/-- The auxiliary block of the R-matrix at a pair of site spins. -/
noncomputable def blk (tau eta u : ℂ) (s s2 : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ a : Fin 4, (wt tau eta a u * sg a s s2) • sg a

/-- The transfer matrix, as the trace of the monodromy matrix. -/
noncomputable def tm (L : ℕ) (tau eta u : ℂ) (s s2 : Fin L → Fin 2) : ℂ :=
  Matrix.trace (List.prod (List.ofFn fun k : Fin L => blk tau eta u (s k) (s2 k)))

/-- The function is an eigenvalue of the transfer matrix. -/
def IsEig (L : ℕ) (tau eta : ℂ) (T : ℂ → ℂ) : Prop :=
  ∃ v : (Fin L → Fin 2) → ℂ, v ≠ 0 ∧
    ∀ (u : ℂ) (s : Fin L → Fin 2), (∑ s2 : Fin L → Fin 2, tm L tau eta u s s2 * v s2) = T u * v s

/-- The vacuum function of the Q-system. -/
noncomputable def Q00 (L : ℕ) (tau eta u : ℂ) : ℂ := th1 tau (u + eta / 2) ^ L

/-- The Bethe function of the Q-system. -/
noncomputable def Q10 (M n3 : ℕ) (tau : ℂ) (rts : Fin M → ℂ) (u : ℂ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * ((M : ℂ) + (n3 : ℂ)) * u) * ∏ j : Fin M, th1 tau (u - rts j)

/-- The data solve the elliptic Q-system. -/
def IsQSol (L M : ℕ) (tau eta : ℂ) (n1 n3 : ℕ) (rts : Fin M → ℂ)
    (Q11 Q12 Q01 Q02 : ℂ → ℂ) : Prop :=
  (∃ m : ℤ, (∑ j : Fin M, rts j) =
    -((M : ℂ) * eta) / 2 + ((M : ℂ) + (n1 : ℂ)) / 2 - ((M : ℂ) + (n3 : ℂ)) / 2 * tau + (m : ℂ)) ∧
  (∀ u : ℂ, Q11 u = Q10 M n3 tau rts (u + eta / 2) - Q10 M n3 tau rts (u - eta / 2)) ∧
  (∀ u : ℂ, Q12 u = Q11 (u + eta / 2) - Q11 (u - eta / 2)) ∧
  (∀ u : ℂ, Q10 M n3 tau rts u * Q01 u =
    Q11 (u + eta / 2) * Q00 L tau eta (u - eta / 2) -
      Q11 (u - eta / 2) * Q00 L tau eta (u + eta / 2)) ∧
  (∀ u : ℂ, Q11 u * Q02 u =
    Q12 (u + eta / 2) * Q01 (u - eta / 2) - Q12 (u - eta / 2) * Q01 (u + eta / 2)) ∧
  Differentiable ℂ Q11 ∧ Differentiable ℂ Q12 ∧ Differentiable ℂ Q01 ∧ Differentiable ℂ Q02

/-- The elliptic Q-system yields all and only the eigenvalues of the XYZ transfer matrix. -/
theorem main :
    ∀ (M : ℕ) (tau eta : ℂ), 1 ≤ M → 0 < tau.im →
      (∀ k : ℕ, 1 ≤ k → ∀ m n : ℤ, (k : ℂ) * eta ≠ (m : ℂ) + (n : ℂ) * tau) →
      (∀ (n1 n3 : ℕ) (rts : Fin M → ℂ) (Q11 Q12 Q01 Q02 : ℂ → ℂ), n1 ≤ 1 → n3 ≤ 1 →
        IsQSol (2 * M) M tau eta n1 n3 rts Q11 Q12 Q01 Q02 →
          IsEig (2 * M) tau eta
            (fun u => Q01 u + th1 tau (u + eta) ^ (2 * M) + th1 tau u ^ (2 * M))) ∧
      (∀ T : ℂ → ℂ, IsEig (2 * M) tau eta T →
        ∃ (n1 n3 : ℕ) (rts : Fin M → ℂ) (Q11 Q12 Q01 Q02 : ℂ → ℂ), n1 ≤ 1 ∧ n3 ≤ 1 ∧
          IsQSol (2 * M) M tau eta n1 n3 rts Q11 Q12 Q01 Q02 ∧
          ∀ u : ℂ, T u = Q01 u + th1 tau (u + eta) ^ (2 * M) + th1 tau u ^ (2 * M)) := by
  sorry

end OMA.S_elliptic_q_system_xyz_bethe_ansatz_completeness
