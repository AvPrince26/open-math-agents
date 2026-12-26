import OMAReductions.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step mo-239499.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2: if n ≥ 2 s + 2, then (n s - 1)^2 < k^2 < (n s + 1)^2, so k = n s, which is excluded.

theorem OMA.solution : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro n s k e z hn hs hk hne he hz h
  by_contra hlt
  have hm : 2 * s + 2 ≤ n := by omega
  have hns : 0 < n * s := by positivity
  have p1 : 0 ≤ (n - 2 * s - 2) * (2 * s - 1) := mul_nonneg (by omega) (by omega)
  have p2 : 0 ≤ (n - 9) * (s - 1) := mul_nonneg (by omega) (by omega)
  have p3 : 0 ≤ n * (2 * s - 1) := mul_nonneg (by omega) (by omega)
  have hup : k ^ 2 < (n * s + 1) ^ 2 := by
    rcases he with rfl | rfl <;> rcases hz with rfl | rfl <;> nlinarith
  have hlo : (n * s - 1) ^ 2 < k ^ 2 := by
    rcases he with rfl | rfl <;> rcases hz with rfl | rfl <;> nlinarith
  have h1 : k < n * s + 1 := by
    by_contra hc
    replace hc := not_lt.mp hc
    nlinarith
  have h2 : n * s - 1 < k := by
    by_contra hc
    replace hc := not_lt.mp hc
    nlinarith
  have h3 : k = n * s := by
    have a1 : k ≤ n * s := Int.lt_add_one_iff.mp h1
    have a2 : n * s ≤ k := Int.sub_one_lt_iff.mp h2
    exact le_antisymm a1 a2
  exact hne (by rw [h3, mul_comm])
