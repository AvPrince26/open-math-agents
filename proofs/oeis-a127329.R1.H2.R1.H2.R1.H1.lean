import OMAReductions.R_oeis_a127329_R1_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a127329_R1_H2_R1_H2_R1.H1 := by
  intro q hq _ hgt hle hmod
  rcases (by omega : q = 24005 ∨ q = 24011 ∨ q = 24017 ∨ q = 24023 ∨ q = 24029 ∨ q = 24035 ∨ q = 24041 ∨ q = 24047 ∨ q = 24053 ∨ q = 24059 ∨ q = 24065 ∨ q = 24071 ∨ q = 24077 ∨ q = 24083 ∨ q = 24089 ∨ q = 24095 ∨ q = 24101 ∨ q = 24107 ∨ q = 24113 ∨ q = 24119 ∨ q = 24125 ∨ q = 24131 ∨ q = 24137 ∨ q = 24143 ∨ q = 24149 ∨ q = 24155 ∨ q = 24161 ∨ q = 24167 ∨ q = 24173 ∨ q = 24179 ∨ q = 24185 ∨ q = 24191 ∨ q = 24197) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact ⟨114, by omega, by omega, by norm_num, by norm_num⟩
  · exact ⟨48, by omega, by omega, by norm_num, by norm_num⟩
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact ⟨42, by omega, by omega, by norm_num, by norm_num⟩
  · exact ⟨6, by omega, by omega, by norm_num, by norm_num⟩
  · exact ⟨54, by omega, by omega, by norm_num, by norm_num⟩
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact ⟨30, by omega, by omega, by norm_num, by norm_num⟩
  · exact ⟨84, by omega, by omega, by norm_num, by norm_num⟩
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact ⟨60, by omega, by omega, by norm_num, by norm_num⟩
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact ⟨72, by omega, by omega, by norm_num, by norm_num⟩
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact ⟨84, by omega, by omega, by norm_num, by norm_num⟩
