import OMAReductions.R_wp_grunbaum_nash_williams_conjecture_R2_H2_R1

/-!
Adapted under the Apache License, Version 2.0 from
fireflySentinel-experiments/wp-open-math-problem-llm-experiment
(https://github.com/fireflySentinel-experiments/wp-open-math-problem-llm-experiment/tree/e82b1d1a946eb6dc9b2e9f09ea427e180d38e438/grunbaum-nash-williams/lean).
Original license: Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
Statement wp-grunbaum-nash-williams-conjecture credited to @Folqr.
Ported from Lean 4.35 to Lean 4.33.1 and partitioned into a closed atomic R2 reduction tree
(each file <= 524,288 B) proving OMA.S_wp_grunbaum_nash_williams_conjecture.main.
-/

section
namespace GNW.CMap
open Equiv Function
variable {D : Type*} [DecidableEq D] (M : CMap D)

private theorem _proof_2 [Fintype D] (cs : List (D × D)) (h : M.PairsAtVertices cs)
    (F : Finset D) (v : M.Vertex) : (F.filter fun d => M.vert d = v).card =
      ∑ u ∈ Finset.univ.filter (fun u => M.splitProj cs h u = v),
        (F.filter fun d => (M.splitCorners cs).vert d = u).card := by

  have H : ∀ d ∈ F.filter (fun d => M.vert d = v),
      (M.splitCorners cs).vert d ∈ Finset.univ.filter (fun u => M.splitProj cs h u = v) := by
    intro d hd
    rw [Finset.mem_filter] at hd
    rw [Finset.mem_filter, splitProj_vert]
    exact ⟨Finset.mem_univ _, hd.2⟩
  rw [Finset.card_eq_sum_card_fiberwise H]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Finset.mem_filter] at hu
  congr 1
  ext d
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨hd, -⟩, h2⟩; exact ⟨hd, h2⟩
  · rintro ⟨hd, h2⟩
    refine ⟨⟨hd, ?_⟩, h2⟩
    rw [← hu.2, ← h2, splitProj_vert]

end GNW.CMap
end

theorem OMA.solution : OMA.R_wp_grunbaum_nash_williams_conjecture_R2_H2_R1.H1 := by
  exact @GNW.CMap._proof_2
