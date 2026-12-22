import OMAReductions.R_oeis_a260625_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a260625_R1_H2_R1.H1 := by
  intro m hle hmod
  set q := m / 8
  have hq : q ≤ 20 := by omega
  have hm_eq : m = 8 * q + 7 := by omega
  rw [hm_eq]
  interval_cases q
  · exact ⟨2, 1, 1, 1, by decide, by decide, by norm_num, ⟨6, by norm_num⟩⟩
  · exact ⟨2, 1, 1, 3, by decide, by decide, by norm_num, ⟨6, by norm_num⟩⟩
  · exact ⟨1, 3, 3, 2, by decide, by decide, by norm_num, ⟨21, by norm_num⟩⟩
  · exact ⟨2, 1, 1, 5, by decide, by decide, by norm_num, ⟨6, by norm_num⟩⟩
  · exact ⟨2, 3, 1, 5, by decide, by decide, by norm_num, ⟨12, by norm_num⟩⟩
  · exact ⟨2, 3, 3, 5, by decide, by decide, by norm_num, ⟨30, by norm_num⟩⟩
  · exact ⟨1, 3, 3, 6, by decide, by decide, by norm_num, ⟨21, by norm_num⟩⟩
  · exact ⟨2, 3, 1, 7, by decide, by decide, by norm_num, ⟨12, by norm_num⟩⟩
  · exact ⟨2, 3, 3, 7, by decide, by decide, by norm_num, ⟨30, by norm_num⟩⟩
  · exact ⟨6, 3, 3, 5, by decide, by decide, by norm_num, ⟨54, by norm_num⟩⟩
  · exact ⟨1, 5, 5, 6, by decide, by decide, by norm_num, ⟨45, by norm_num⟩⟩
  · exact ⟨2, 3, 1, 9, by decide, by decide, by norm_num, ⟨12, by norm_num⟩⟩
  · exact ⟨2, 3, 3, 9, by decide, by decide, by norm_num, ⟨30, by norm_num⟩⟩
  · exact ⟨5, 9, 1, 2, by decide, by decide, by norm_num, ⟨45, by norm_num⟩⟩
  · exact ⟨1, 3, 3, 10, by decide, by decide, by norm_num, ⟨21, by norm_num⟩⟩
  · exact ⟨2, 1, 1, 11, by decide, by decide, by norm_num, ⟨6, by norm_num⟩⟩
  · exact ⟨2, 3, 1, 11, by decide, by decide, by norm_num, ⟨12, by norm_num⟩⟩
  · exact ⟨2, 3, 3, 11, by decide, by decide, by norm_num, ⟨30, by norm_num⟩⟩
  · exact ⟨1, 5, 5, 10, by decide, by decide, by norm_num, ⟨45, by norm_num⟩⟩
  · exact ⟨9, 7, 2, 5, by decide, by decide, by norm_num, ⟨84, by norm_num⟩⟩
  · exact ⟨3, 7, 3, 10, by decide, by decide, by norm_num, ⟨63, by norm_num⟩⟩
