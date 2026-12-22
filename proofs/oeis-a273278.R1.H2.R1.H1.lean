import OMAReductions.R_oeis_a273278_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a273278_R1_H2_R1.H1 := by
  intro m hle hmod
  set q := m / 8
  have hq : q ≤ 20 := by omega
  have hm_eq : m = 8 * q + 7 := by omega
  rw [hm_eq]
  interval_cases q
  · exact ⟨2, 1, 1, 1, by norm_num, ⟨3, by norm_num⟩⟩
  · exact ⟨1, 1, 3, 2, by norm_num, ⟨10, by norm_num⟩⟩
  · exact ⟨1, 3, 3, 2, by norm_num, ⟨18, by norm_num⟩⟩
  · exact ⟨2, 3, 3, 3, by norm_num, ⟨21, by norm_num⟩⟩
  · exact ⟨2, 1, 5, 3, by norm_num, ⟨23, by norm_num⟩⟩
  · exact ⟨1, 1, 3, 6, by norm_num, ⟨26, by norm_num⟩⟩
  · exact ⟨1, 3, 3, 6, by norm_num, ⟨30, by norm_num⟩⟩
  · exact ⟨1, 7, 3, 2, by norm_num, ⟨38, by norm_num⟩⟩
  · exact ⟨2, 7, 3, 3, by norm_num, ⟨41, by norm_num⟩⟩
  · exact ⟨2, 1, 7, 5, by norm_num, ⟨51, by norm_num⟩⟩
  · exact ⟨2, 1, 1, 9, by norm_num, ⟨13, by norm_num⟩⟩
  · exact ⟨2, 3, 1, 9, by norm_num, ⟨15, by norm_num⟩⟩
  · exact ⟨2, 7, 1, 7, by norm_num, ⟨21, by norm_num⟩⟩
  · exact ⟨2, 7, 3, 7, by norm_num, ⟨49, by norm_num⟩⟩
  · exact ⟨2, 3, 5, 9, by norm_num, ⟨69, by norm_num⟩⟩
  · exact ⟨1, 9, 3, 6, by norm_num, ⟨54, by norm_num⟩⟩
  · exact ⟨1, 5, 3, 10, by norm_num, ⟨50, by norm_num⟩⟩
  · exact ⟨3, 7, 9, 2, by norm_num, ⟨114, by norm_num⟩⟩
  · exact ⟨5, 5, 1, 10, by norm_num, ⟨30, by norm_num⟩⟩
  · exact ⟨2, 7, 5, 9, by norm_num, ⟨89, by norm_num⟩⟩
  · exact ⟨2, 9, 1, 9, by norm_num, ⟨27, by norm_num⟩⟩
