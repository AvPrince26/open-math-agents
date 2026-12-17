import OMAStatements.S_mo_345785
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

-- Problem: Lower bound on the intersection of $\ell_1$ $n$-balls
-- Upstream: formal-conjectures statements/mo-345785.lean:0 (declaration OMA.S_mo_345785.main)

theorem OMA.solution : type_of% @OMA.S_mo_345785.main := by
  intro E _ _ a b R h
  have hleft : dist (midpoint ℝ a b) a = dist a b / 2 := by
    rw [dist_midpoint_left (𝕜 := ℝ)]
    simp [Real.norm_eq_abs, div_eq_mul_inv, mul_comm]
  have hright : dist (midpoint ℝ a b) b = dist a b / 2 := by
    rw [dist_midpoint_right (𝕜 := ℝ)]
    simp [Real.norm_eq_abs, div_eq_mul_inv, mul_comm]
  refine ⟨⟨Metric.mem_closedBall.mpr ?_, Metric.mem_closedBall.mpr ?_⟩, ?_⟩
  · linarith only [h, hleft]
  · linarith only [h, hright]
  · intro x hx
    have hx' := Metric.mem_closedBall.mp hx
    refine ⟨Metric.mem_closedBall.mpr ?_, Metric.mem_closedBall.mpr ?_⟩
    · linarith only [dist_triangle x (midpoint ℝ a b) a, hx', hleft]
    · linarith only [dist_triangle x (midpoint ℝ a b) b, hx', hright]
