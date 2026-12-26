import OMAReductions.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1

-- Step mo-198749.R1.H2.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H2: induction on a bound d ≥ td i. Vertex 0 is reached by the empty word; any other
-- vertex i has a parent of smaller depth, reached by some word w, and then i is reached by
-- false :: w or true :: w according to whether i = ta (tpar i) or i = tc (tpar i).

theorem OMA.solution : OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro n ta tc td tpar h0 hpar
  suffices key : ∀ d, ∀ i < n, td i ≤ d →
      ∃ w : List Bool, w.foldr (fun bit acc => if bit then tc acc else ta acc) 0 = i by
    intro i hi
    exact key (td i) i hi le_rfl
  intro d
  induction d with
  | zero =>
    intro i hi hd
    by_cases h : i = 0
    · exact ⟨[], by simp [h]⟩
    · have := (hpar i hi h).2.1
      omega
  | succ d ih =>
    intro i hi hd
    by_cases h : i = 0
    · exact ⟨[], by simp [h]⟩
    · obtain ⟨hp, hlt, hc⟩ := hpar i hi h
      obtain ⟨w, hw⟩ := ih (tpar i) hp (by omega)
      rcases hc with hc | hc
      · exact ⟨false :: w, by simp [hw, hc]⟩
      · exact ⟨true :: w, by simp [hw, hc]⟩
