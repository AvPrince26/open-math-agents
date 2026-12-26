import OMAReductions.R_oeis_a078611_R3_H2_R1_H1_R1

-- Step oeis-a078611.R3.H2.R1.H1.R1.H1: Goldbach check for even 6 <= n <= 300: an explicit prime q with n - q prime for each n.

theorem OMA.solution : OMA.R_oeis_a078611_R3_H2_R1_H1_R1.H1 := by
  intro n hn he h6 _
  interval_cases n
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
