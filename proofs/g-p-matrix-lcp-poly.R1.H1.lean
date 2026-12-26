import OMAReductions.R_g_p_matrix_lcp_poly_R1

/-!
Proof of `OMA.R_g_p_matrix_lcp_poly_R1.H1`:
For a fixed support candidate `S : Finset (Fin n)` with `0 < det (M[S, S])`, a vector `z` solves
`LCP(M, q)` with positive support exactly `S` if and only if `z` equals the zero-padded Cramer
solution `c / det A` (where `c = A.cramer (-q[S])`), every entry of `c` is strictly positive, and
every residual outside `S` satisfies `0 ≤ ∑_{j ∈ S} M i j * c j + det A * q i`.
-/

theorem OMA.solution : OMA.R_g_p_matrix_lcp_poly_R1.H1 := by
  intro n M q S A c hdet z
  have hdet_ne : A.det ≠ 0 := ne_of_gt hdet
  have hmulVec_eq : ∀ (v : Fin n → ℚ), (∀ i, i ∉ S → v i = 0) →
      ∀ i : Fin n, M.mulVec v i = ∑ j : S, M i j.1 * v j.1 := by
    intro v hv i
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · rw [Finset.sum_coe_sort S (fun j => M i j * v j)]
    · intro j _ hj
      simp [hv j hj]
  have hA_mulVec_sub : ∀ (v : Fin n → ℚ), (∀ i, i ∉ S → v i = 0) →
      ∀ i : S, A.mulVec (fun j : S => v j.1) i = M.mulVec v i.1 := by
    intro v hv i
    rw [hmulVec_eq v hv i.1]
    simp only [A, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  have hA_mulVec_c : A.mulVec c = A.det • (fun i : S => -q i.1) := by
    exact Matrix.mulVec_cramer A (fun i : S => -q i.1)
  have hA_cramer_mulVec : ∀ x : S → ℚ, A.cramer (A.mulVec x) = A.det • x := by
    intro x
    ext j
    have h1 : A.mulVec (A.cramer (A.mulVec x)) = A.mulVec (A.det • x) := by
      rw [Matrix.mulVec_cramer, Matrix.mulVec_smul]
    have hdetU : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet_ne
    have hinv := congrArg (fun y => A⁻¹.mulVec y) h1
    simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdetU, Matrix.one_mulVec] at hinv
    exact congrFun hinv j
  let z₀ : Fin n → ℚ := fun i => if h : i ∈ S then c ⟨i, h⟩ / A.det else 0
  have hz₀_out : ∀ i, i ∉ S → z₀ i = 0 := by
    intro i hi
    simp [z₀, hi]
  have hres_z₀_in : ∀ i : S, (M.mulVec z₀ + q) i.1 = 0 := by
    intro i
    have hmul : M.mulVec z₀ i.1 = A.mulVec (fun j : S => z₀ j.1) i := (hA_mulVec_sub z₀ hz₀_out i).symm
    have hzsub : (fun j : S => z₀ j.1) = A.det⁻¹ • c := by
      ext j
      simp [z₀, j.2, div_eq_inv_mul]
    simp only [Pi.add_apply, hmul, hzsub, Matrix.mulVec_smul, hA_mulVec_c, Pi.smul_apply, smul_eq_mul]
    field_simp [hdet_ne]
    ring
  have hres_z₀_out : ∀ i, i ∉ S →
      (M.mulVec z₀ + q) i = ((∑ j : S, M i j.1 * c j) + A.det * q i) / A.det := by
    intro i _
    rw [Pi.add_apply, hmulVec_eq z₀ hz₀_out i]
    have hsum : (∑ j : S, M i j.1 * z₀ j.1) = (∑ j : S, M i j.1 * c j) / A.det := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [z₀, j.2, mul_div_assoc]
    rw [hsum]
    field_simp [hdet_ne]
  constructor
  · rintro ⟨⟨hz_nn, hw_nn, hdot⟩, hsupp⟩
    have hz_out : ∀ i, i ∉ S → z i = 0 := by
      intro i hi
      have hnp : ¬ 0 < z i := fun hp => hi ((hsupp i).mpr hp)
      linarith [hz_nn i]
    have hterm_zero : ∀ i : Fin n, z i * (M.mulVec z + q) i = 0 := by
      have hsum0 : ∑ i : Fin n, z i * (M.mulVec z + q) i = 0 := by
        simpa [dotProduct] using hdot
      intro i
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_nonneg (hz_nn k) (hw_nn k))).mp hsum0 i
        (Finset.mem_univ i)
    have hw_in : ∀ i : S, (M.mulVec z + q) i.1 = 0 := by
      intro i
      have hpos : 0 < z i.1 := (hsupp i.1).mp i.2
      have hprod := hterm_zero i.1
      exact (mul_eq_zero.mp hprod).resolve_left (ne_of_gt hpos)
    have hAz : A.mulVec (fun j : S => z j.1) = fun i : S => -q i.1 := by
      ext i
      rw [hA_mulVec_sub z hz_out i]
      have hi := hw_in i
      simp only [Pi.add_apply] at hi
      linarith
    have hc_eq : A.det • (fun j : S => z j.1) = c := by
      have := hA_cramer_mulVec (fun j : S => z j.1)
      simpa only [hAz] using this.symm
    have hz_eq : z = z₀ := by
      ext i
      by_cases hi : i ∈ S
      · have hj := congrFun hc_eq ⟨i, hi⟩
        simp only [Pi.smul_apply, smul_eq_mul] at hj
        simp only [z₀, dif_pos hi]
        field_simp [hdet_ne]
        linarith
      · simp [z₀, hi, hz_out i hi]
    refine ⟨hz_eq, ?_, ?_⟩
    · intro i
      have hpos : 0 < z i.1 := (hsupp i.1).mp i.2
      rw [hz_eq] at hpos
      simp only [z₀, dif_pos i.2] at hpos
      exact (div_pos_iff_of_pos_right hdet).mp hpos
    · intro i hi
      have hnn := hw_nn i
      rw [hz_eq, hres_z₀_out i hi] at hnn
      exact (div_nonneg_iff.mp hnn).resolve_right (by intro ⟨_, hle⟩; linarith) |>.1
  · rintro ⟨hz_eq, hc_pos, hres_nn⟩
    rw [hz_eq]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro i
      by_cases hi : i ∈ S
      · simp only [z₀, dif_pos hi]
        exact le_of_lt (div_pos (hc_pos ⟨i, hi⟩) hdet)
      · simp [z₀, hi]
    · intro i
      by_cases hi : i ∈ S
      · rw [hres_z₀_in ⟨i, hi⟩]
      · rw [hres_z₀_out i hi]
        exact div_nonneg (hres_nn i hi) (le_of_lt hdet)
    · simp only [dotProduct]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : i ∈ S
      · rw [hres_z₀_in ⟨i, hi⟩, mul_zero]
      · simp [z₀, hi]
    · intro i
      by_cases hi : i ∈ S
      · simp only [z₀, dif_pos hi, hi, true_iff]
        exact div_pos (hc_pos ⟨i, hi⟩) hdet
      · simp [z₀, hi]
