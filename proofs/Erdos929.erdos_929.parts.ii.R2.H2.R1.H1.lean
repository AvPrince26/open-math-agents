import OMAReductions.R_Erdos929_erdos_929_parts_ii_R2_H2_R1

/-! Positive density of periodic sets and attainment of the cutoff in Erdős 929. -/
open Filter Erdos929
open scoped Topology Classical

private theorem periodic_density (A : Set ℕ) (d : ℕ) (hd : 1 < d)
    (ha : 1 ∈ A) (hp : ∀ n, n + d ∈ A ↔ n ∈ A) : A.HasPosDensity := by
  let f := fun n : ℕ => if n ∈ A then (1 : ℝ) else 0
  let C := fun n => ∑ i ∈ Finset.range n, f i
  have hc : 0 < C d := by
    apply Finset.sum_pos' (fun i _ => by simp [f]; split <;> norm_num)
    exact ⟨1, Finset.mem_range.mpr hd, by simp [f, ha]⟩
  let a := C d / d
  have hd' : (d : ℝ) ≠ 0 := by positivity
  refine ⟨a, div_pos hc (by positivity), ?_⟩
  let E := fun n : ℕ => C n - a * n
  have he : Function.Periodic E d := by
    intro n
    have h : C (n + d) = C d + C n := by
      unfold C
      rw [Nat.add_comm n d, Finset.sum_range_add]
      simp only [f, Nat.add_comm d, hp]
    have had : a * d = C d := div_mul_cancel₀ _ hd'
    simp only [E, h, Nat.cast_add, mul_add, had]
    ring
  obtain ⟨B, hB⟩ := ((Set.finite_Iio d).image (fun i => |E i|)).bddAbove
  have bound (n : ℕ) : |E n| ≤ B := by
    have h := he.nat_mul (n / d) (n % d)
    rw [Nat.cast_id, Nat.mul_comm, Nat.mod_add_div] at h
    rw [h]
    exact hB ⟨_, Nat.mod_lt n (by omega), rfl⟩
  have hz : Tendsto (fun n : ℕ => E n / n) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (tendsto_const_div_atTop_nhds_zero_nat B)
    filter_upwards with n
    rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact div_le_div_of_nonneg_right (bound n) (Nat.cast_nonneg _)
  have ht : Tendsto (fun n : ℕ => E n / n + a) atTop (𝓝 a) := by
    simpa using hz.add_const a
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hs : A ∩ Set.Iio n = ↑((Finset.range n).filter fun i => i ∈ A) := by
    ext i
    simp [and_comm]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, hs, Set.ncard_coe_finset]
  simp [E, C, f, sub_div, hn']

theorem OMA.solution : OMA.R_Erdos929_erdos_929_parts_ii_R2_H2_R1.H1 := by
  intro k
  have h : {n : ℕ | AllHaveSmallPrimeFactor (k + 1) k n}.HasPosDensity := by
    apply periodic_density _ (k + 2).factorial (by
      rw [Nat.factorial_succ]
      exact lt_of_lt_of_le (by omega : 1 < k + 2)
        (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)))
    · intro i hi
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hi
      obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (by omega : 1 + i ≠ 1)
      exact ⟨p, hp, (Nat.le_of_dvd (by omega) hd).trans (by omega), hd⟩
    · intro n
      change AllHaveSmallPrimeFactor _ _ _ ↔ AllHaveSmallPrimeFactor _ _ _
      constructor
      · intro h i hi
        obtain ⟨p, hp, hl, hd⟩ := h i hi
        rw [Nat.add_right_comm] at hd
        exact ⟨p, hp, hl, (Nat.dvd_add_left (Nat.dvd_factorial hp.pos (by omega))).mp hd⟩
      · intro h i hi
        obtain ⟨p, hp, hl, hd⟩ := h i hi
        rw [Nat.add_right_comm]
        exact ⟨p, hp, hl, dvd_add hd (Nat.dvd_factorial hp.pos (by omega))⟩
  have hs : {n : ℕ | AllHaveSmallPrimeFactor (S k) k n}.HasPosDensity :=
    Nat.sInf_mem (s := {x : ℕ | {n : ℕ | AllHaveSmallPrimeFactor x k n}.HasPosDensity})
      ⟨k + 1, h⟩
  obtain ⟨a, ha, hd⟩ := hs
  exact (Nat.infinite_of_hasDensity_pos hd ha.ne').nonempty
