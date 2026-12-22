import OMAReductions.R_oeis_a014689_R1

open OMA.S_oeis_a014689

theorem OMA.solution : OMA.R_oeis_a014689_R1.H1 := by
  intro r
  refine ⟨?_, ?_⟩
  · refine Set.infinite_of_forall_exists_gt (fun k => ?_)
    exact ⟨k + 1, ⟨by omega, Int.modEq_one⟩, by omega⟩
  · refine Set.infinite_of_forall_exists_gt (fun k => ?_)
    exact ⟨k + 1, ⟨by omega, Int.modEq_one⟩, by omega⟩
