import OMAReductions.R_Erdos67_erdos_67_R2

/-! Averaging over positive dilations removes the choice of common difference.
Only the restriction of the linear map to bounded sequences is constrained.
The remaining discrepancy problem concerns a single stationary Gram matrix. -/
namespace OMA.R_Erdos67_erdos_67_R2_H2_R1

/-- Multiplicative invariant mean, with an algebraic extension to all sequences. -/
def H1 : Prop :=
  ∃ L : (ℕ → ℝ) →ₗ[ℝ] ℝ,
    (∀ (f : ℕ → ℝ) (a b : ℝ), (∀ d : ℕ, 0 < d → a ≤ f d ∧ f d ≤ b) →
      a ≤ L f ∧ L f ≤ b) ∧
    ∀ (f : ℕ → ℝ) (r : ℕ), 0 < r → (∀ d : ℕ, |f d| ≤ 1) →
      L (fun d => f (r*d)) = L f

/-- Unbounded square-block sums for normalized dilation-invariant
positive semidefinite kernels. -/
def H2 : Prop :=
  ∀ K : ℕ → ℕ → ℝ, K 1 1 = 1 →
    (∀ i j : ℕ, K i j = K j i) →
    (∀ i j r : ℕ, 0 < r → K (i*r) (j*r) = K i j) →
    (∀ (s : Finset ℕ) (a : ℕ → ℝ),
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, (a i * a j) * K i j) →
    ∀ B : ℝ, ∃ m : ℕ, 0 < m ∧ B < ∑ i ∈ Finset.Icc 1 m, ∑ j ∈ Finset.Icc 1 m, K i j

theorem main : H1 → H2 → OMA.R_Erdos67_erdos_67_R2.H2 := by
  intro mean growth g _ _ C hC
  obtain ⟨L, bounds, inv⟩ := mean
  let x : ℕ → ℕ → ℝ := fun i d => if g (i*d) then 1 else -1
  have unit (i d : ℕ) : |x i d| = 1 := by unfold x; split <;> norm_num
  let K : ℕ → ℕ → ℝ := fun i j => L (fun d => x i d * x j d)
  have diag : K 1 1 = 1 := by
    have h := bounds (fun d => x 1 d * x 1 d) 1 1 (by
      intro d _
      simp [x, apply_ite (fun t : ℝ => t * t)]
      <;> split <;> norm_num)
    exact le_antisymm h.2 h.1
  have symm (i j : ℕ) : K i j = K j i := by
    unfold K
    simp only [mul_comm (x i _) (x j _)]
  have scale (i j r : ℕ) (hr : 0 < r) : K (i*r) (j*r) = K i j := by
    simpa only [K, x, Nat.mul_assoc] using
      inv (fun d => x i d * x j d) r hr (by intro d; simp [abs_mul, unit])
  have energy (s : Finset ℕ) (a : ℕ → ℝ) :
      L (fun d => (∑ i ∈ s, a i * x i d)^2) =
        ∑ i ∈ s, ∑ j ∈ s, (a i * a j) * K i j := by
    have expand : (fun d => (∑ i ∈ s, a i * x i d)^2) =
        ∑ i ∈ s, ∑ j ∈ s, (a i * a j) • (fun d => x i d * x j d) := by
      funext d
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, pow_two,
        Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [expand]
    simp only [map_sum, map_smul, smul_eq_mul, K]
  have psd (s : Finset ℕ) (a : ℕ → ℝ) :
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, (a i * a j) * K i j := by
    rw [← energy]
    refine (bounds _ 0 ((∑ i ∈ s, |a i|)^2) ?_).1
    intro d _
    refine ⟨sq_nonneg _, ?_⟩
    rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    simpa only [abs_mul, unit, mul_one] using
      Finset.abs_sum_le_sum_abs (fun i => a i * x i d) s
  obtain ⟨m, hm, large⟩ := growth K diag symm scale psd (C^2)
  by_contra! small
  have cap := bounds (fun d => (∑ i ∈ Finset.Icc 1 m, (1 : ℝ) * x i d)^2) 0 (C^2)
    (by
      intro d hd
      refine ⟨sq_nonneg _, ?_⟩
      simp only [one_mul]
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (small d m hd hm) 2)
  apply (not_le_of_gt large)
  have upper := cap.2
  rw [energy _ (fun _ => 1)] at upper
  simpa only [one_mul] using upper

end OMA.R_Erdos67_erdos_67_R2_H2_R1
