import OMAReductions.R_oeis_a144559_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a144559_R1_H2_R1.H1 := by
  have hp773 : Nat.Prime 773 := by norm_num
  have hp863 : Nat.Prime 863 := by norm_num
  have hp953 : Nat.Prime 953 := by norm_num
  have hp991 : Nat.Prime 991 := by norm_num
  have hp997 : Nat.Prime 997 := by norm_num
  have hp1009 : Nat.Prime 1009 := by norm_num
  have hp1013 : Nat.Prime 1013 := by norm_num
  have hp1019 : Nat.Prime 1019 := by norm_num
  have hp1021 : Nat.Prime 1021 := by norm_num
  have hodd_1 : Odd (Nat.fib 1) := ⟨0, by decide⟩
  have hodd_4 : Odd (Nat.fib 4) := ⟨1, by decide⟩
  intro n _ hgt hle
  rcases (by omega : n = 1005 ∨ n = 1006 ∨ n = 1007 ∨ n = 1008 ∨ n = 1009 ∨ n = 1010 ∨ n = 1011 ∨ n = 1012 ∨ n = 1013 ∨ n = 1014 ∨ n = 1015 ∨ n = 1016 ∨ n = 1017 ∨ n = 1018 ∨ n = 1019 ∨ n = 1020 ∨ n = 1021 ∨ n = 1022 ∨ n = 1023 ∨ n = 1024 ∨ n = 1025 ∨ n = 1026 ∨ n = 1027 ∨ n = 1028 ∨ n = 1029 ∨ n = 1030) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨991, 1, 7, hp991, by omega, hodd_1, by decide, by decide⟩
  · exact ⟨997, 1, 6, hp997, by omega, hodd_1, by decide, by decide⟩
  · exact ⟨773, 1, 13, hp773, by omega, hodd_1, by decide, by decide⟩
  · exact ⟨863, 1, 12, hp863, by omega, hodd_1, by decide, by decide⟩
  · exact ⟨953, 1, 10, hp953, by omega, hodd_1, by decide, by decide⟩
  · exact ⟨863, 4, 12, hp863, by omega, hodd_4, by decide, by decide⟩
  · exact ⟨1009, 1, 1, hp1009, by omega, hodd_1, by decide, by decide⟩
  · exact ⟨1009, 1, 3, hp1009, by omega, hodd_1, by decide, by decide⟩
  · exact ⟨1009, 1, 4, hp1009, by omega, hodd_1, by decide, by decide⟩
  · exact ⟨1009, 4, 3, hp1009, by omega, hodd_4, by decide, by decide⟩
  · exact ⟨1013, 1, 1, hp1013, by omega, hodd_1, by decide, by decide⟩
  · exact ⟨1013, 1, 3, hp1013, by omega, hodd_1, by decide, by decide⟩
  · exact ⟨1013, 1, 4, hp1013, by omega, hodd_1, by decide, by decide⟩
  · exact ⟨1009, 1, 6, hp1009, by omega, hodd_1, by decide, by decide⟩
  · exact ⟨1013, 1, 5, hp1013, by omega, hodd_1, by decide, by decide⟩
  · exact ⟨1009, 4, 6, hp1009, by omega, hodd_4, by decide, by decide⟩
  · exact ⟨1019, 1, 1, hp1019, by omega, hodd_1, by decide, by decide⟩
  · exact ⟨1019, 1, 3, hp1019, by omega, hodd_1, by decide, by decide⟩
  · exact ⟨1021, 1, 1, hp1021, by omega, hodd_1, by decide, by decide⟩
  · exact ⟨1021, 1, 3, hp1021, by omega, hodd_1, by decide, by decide⟩
  · exact ⟨1021, 1, 4, hp1021, by omega, hodd_1, by decide, by decide⟩
  · exact ⟨991, 1, 9, hp991, by omega, hodd_1, by decide, by decide⟩
  · exact ⟨1021, 1, 5, hp1021, by omega, hodd_1, by decide, by decide⟩
  · exact ⟨1019, 1, 6, hp1019, by omega, hodd_1, by decide, by decide⟩
  · exact ⟨1021, 4, 5, hp1021, by omega, hodd_4, by decide, by decide⟩
  · exact ⟨1021, 1, 6, hp1021, by omega, hodd_1, by decide, by decide⟩
