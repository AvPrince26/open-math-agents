import OMAReductions.R_atomic_ionization_energies_convexity_R1

-- Step atomic-ionization-energies-convexity.R1.H1: hypothesis H1 of reduction atomic-ionization-energies-convexity.R1
-- Credit: @leonardofz
-- H1 := ∀ Z : ℕ, 1 ≤ Z → 2 * atomEnergy 1 Z ≤ atomEnergy 2 Z

namespace AtomicIonizationR1H1

open OMA.S_atomic_ionization_energies_convexity
open BigOperators MeasureTheory Finset

/-! ### Part 1: Local integrability of `1 / ‖x‖` in 3D -/

private lemma lintegral_inv_norm_closedBall_lt_top (R : ℝ) (hR : 0 < R) :
    ∫⁻ x in Metric.closedBall (0 : E3) R, ENNReal.ofReal (‖x‖⁻¹) < ⊤ := by
  let A : ℕ → Set E3 := fun k =>
    {x : E3 | R / (2 : ℝ) ^ (k + 1) < ‖x‖ ∧ ‖x‖ ≤ R / (2 : ℝ) ^ k}
  have hcover : Metric.closedBall (0 : E3) R ⊆ ({0} : Set E3) ∪ ⋃ k : ℕ, A k := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    by_cases hx0 : x = 0
    · left; exact hx0
    · right
      have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hex : ∃ k : ℕ, R / (2 : ℝ) ^ (k + 1) < ‖x‖ := by
        obtain ⟨k, hk⟩ := exists_nat_gt (R / ‖x‖)
        refine ⟨k, ?_⟩
        have h2k : (k : ℝ) < (2 : ℝ) ^ (k + 1) := by
          have : k < 2 ^ (k + 1) := lt_trans (Nat.lt_two_pow_self (n := k))
            (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self k))
          exact_mod_cast this
        rw [div_lt_iff₀ (by positivity)]
        have h1 : R < (k : ℝ) * ‖x‖ := (div_lt_iff₀ hpos).mp hk
        nlinarith
      classical
      have hk_lo : R / (2 : ℝ) ^ (Nat.find hex + 1) < ‖x‖ := Nat.find_spec hex
      have hk_hi : ‖x‖ ≤ R / (2 : ℝ) ^ (Nat.find hex) := by
        cases hfind : Nat.find hex with
        | zero => simpa using hx
        | succ m =>
          have hlt : m < Nat.find hex := by omega
          have hnot := Nat.find_min hex hlt
          push Not at hnot
          exact hnot
      exact Set.mem_iUnion.mpr ⟨Nat.find hex, hk_lo, hk_hi⟩
  have hvol0 : (volume : Measure E3) ({0} : Set E3) = 0 := measure_singleton 0
  have hle1 : ∫⁻ x in Metric.closedBall (0 : E3) R, ENNReal.ofReal (‖x‖⁻¹) ≤
      ∑' k : ℕ, ∫⁻ x in A k, ENNReal.ofReal (‖x‖⁻¹) := by
    calc ∫⁻ x in Metric.closedBall (0 : E3) R, ENNReal.ofReal (‖x‖⁻¹)
        ≤ ∫⁻ x in ({0} : Set E3) ∪ ⋃ k : ℕ, A k, ENNReal.ofReal (‖x‖⁻¹) :=
          lintegral_mono_set hcover
      _ ≤ (∫⁻ x in ({0} : Set E3), ENNReal.ofReal (‖x‖⁻¹)) +
          ∫⁻ x in ⋃ k : ℕ, A k, ENNReal.ofReal (‖x‖⁻¹) :=
          lintegral_union_le _ _ _
      _ = ∫⁻ x in ⋃ k : ℕ, A k, ENNReal.ofReal (‖x‖⁻¹) := by
          rw [setLIntegral_measure_zero _ _ hvol0, zero_add]
      _ ≤ ∑' k : ℕ, ∫⁻ x in A k, ENNReal.ofReal (‖x‖⁻¹) :=
          lintegral_iUnion_le _ _
  let c3 : ENNReal := ENNReal.ofReal (√Real.pi ^ 3 / Real.Gamma ((3 : ℝ) / 2 + 1))
  have hc3_lt : c3 < ⊤ := ENNReal.ofReal_lt_top
  have hterm : ∀ k : ℕ,
      ∫⁻ x in A k, ENNReal.ofReal (‖x‖⁻¹) ≤
        ENNReal.ofReal (2 * R ^ 2) * c3 * ((1 / 4 : ENNReal) ^ k) := by
    intro k
    have hpt : ∀ x ∈ A k, ENNReal.ofReal (‖x‖⁻¹) ≤ ENNReal.ofReal ((2 : ℝ) ^ (k + 1) / R) := by
      intro x hx
      apply ENNReal.ofReal_le_ofReal
      rw [inv_eq_one_div, div_le_div_iff₀ (lt_trans (by positivity) hx.1) hR]
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k + 1))).mp hx.1
      linarith
    have hsub : A k ⊆ Metric.closedBall (0 : E3) (R / (2 : ℝ) ^ k) := by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hx.2
    have hvol : volume (A k) ≤ ENNReal.ofReal (R / (2 : ℝ) ^ k) ^ 3 * c3 := by
      calc volume (A k) ≤ volume (Metric.closedBall (0 : E3) (R / (2 : ℝ) ^ k)) := measure_mono hsub
        _ = ENNReal.ofReal (R / (2 : ℝ) ^ k) ^ 3 * c3 := by
            rw [EuclideanSpace.volume_closedBall]
            simp [c3]
    have hA_meas : MeasurableSet (A k) :=
      (measurableSet_lt measurable_const continuous_norm.measurable).inter
        (measurableSet_le continuous_norm.measurable measurable_const)
    calc ∫⁻ x in A k, ENNReal.ofReal (‖x‖⁻¹)
        ≤ ∫⁻ _ in A k, ENNReal.ofReal ((2 : ℝ) ^ (k + 1) / R) := setLIntegral_mono' hA_meas hpt
      _ = ENNReal.ofReal ((2 : ℝ) ^ (k + 1) / R) * volume (A k) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (k + 1) / R) *
            (ENNReal.ofReal (R / (2 : ℝ) ^ k) ^ 3 * c3) := by gcongr
      _ = ENNReal.ofReal (2 * R ^ 2) * c3 * ((1 / 4 : ENNReal) ^ k) := by
            have h1 : ENNReal.ofReal ((2 : ℝ) ^ (k + 1) / R) * ENNReal.ofReal (R / (2 : ℝ) ^ k) ^ 3 =
                ENNReal.ofReal (2 * R ^ 2) * (1 / 4 : ENNReal) ^ k := by
              rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
              have h4 : (1 / 4 : ENNReal) ^ k = ENNReal.ofReal ((1 / 4 : ℝ) ^ k) := by
                rw [ENNReal.ofReal_pow (by norm_num)]
                congr 1
                rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one,
                  ENNReal.ofReal_ofNat]
              rw [h4, ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
              have hRne : R ≠ 0 := ne_of_gt hR
              rw [pow_succ, div_pow, one_div_pow, show (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 by
                rw [← pow_mul, mul_comm, pow_mul]; norm_num]
              field_simp [h2k, hRne]
            calc ENNReal.ofReal ((2 : ℝ) ^ (k + 1) / R) *
                  (ENNReal.ofReal (R / (2 : ℝ) ^ k) ^ 3 * c3)
                = (ENNReal.ofReal ((2 : ℝ) ^ (k + 1) / R) *
                    ENNReal.ofReal (R / (2 : ℝ) ^ k) ^ 3) * c3 := by ring
              _ = (ENNReal.ofReal (2 * R ^ 2) * (1 / 4 : ENNReal) ^ k) * c3 := by rw [h1]
              _ = ENNReal.ofReal (2 * R ^ 2) * c3 * (1 / 4 : ENNReal) ^ k := by ring
  have hsum_lt : (∑' k : ℕ, ENNReal.ofReal (2 * R ^ 2) * c3 * ((1 / 4 : ENNReal) ^ k)) < ⊤ := by
    rw [ENNReal.tsum_mul_left]
    apply ENNReal.mul_lt_top
    · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hc3_lt
    · rw [ENNReal.tsum_geometric]
      have hne : (1 - (1 / 4 : ENNReal)) ≠ 0 := by
        intro h
        have hle : (1 : ENNReal) ≤ 1 / 4 := tsub_eq_zero_iff_le.mp h
        have hlt : (1 / 4 : ENNReal) < 1 := by
          rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]
          norm_num
        exact not_le_of_gt hlt hle
      exact ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hne)
  exact lt_of_le_of_lt (le_trans hle1 (ENNReal.tsum_le_tsum hterm)) hsum_lt

private lemma integrable_inv_dist_mul_of_compactSupport
    {g : E3 → ℝ} (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) (y : E3) :
    Integrable (fun x : E3 => (1 / dist x y) * g x) := by
  obtain ⟨R0, hR0⟩ := (hg_supp.isBounded).subset_closedBall y
  let R : ℝ := max R0 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R0 1)
  have hsupp_ball : Function.support g ⊆ Metric.closedBall y R := by
    intro x hx
    exact Metric.closedBall_subset_closedBall (le_max_left R0 1)
      (hR0 (subset_tsupport g hx))
  obtain ⟨C0, hC0⟩ := (hg_supp.isCompact.image hg_cont.norm).isBounded.subset_closedBall 0
  let C : ℝ := max C0 0
  have hC_nn : 0 ≤ C := le_max_right C0 0
  have hC : ∀ x : E3, ‖g x‖ ≤ C := by
    intro x
    by_cases hx : x ∈ tsupport g
    · have hmem := hC0 ⟨x, hx, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hmem
      exact le_trans hmem (le_max_left C0 0)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
      exact hC_nn
  have hmeas : AEStronglyMeasurable (fun x : E3 => (1 / dist x y) * g x) volume :=
    ((continuous_id.dist continuous_const).measurable.const_div 1).mul hg_cont.measurable
      |>.aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [HasFiniteIntegral]
  have hpt : ∀ x : E3, ‖(1 / dist x y) * g x‖ₑ ≤
      Set.indicator (Metric.closedBall y R) (fun x => ENNReal.ofReal C * ENNReal.ofReal (dist x y)⁻¹) x := by
    intro x
    by_cases hx : x ∈ Metric.closedBall y R
    · rw [Set.indicator_of_mem hx, Real.enorm_eq_ofReal_abs, abs_mul, one_div,
        abs_of_nonneg (inv_nonneg.mpr dist_nonneg), ← Real.norm_eq_abs (g x),
        ← ENNReal.ofReal_mul hC_nn]
      apply ENNReal.ofReal_le_ofReal
      rw [mul_comm C]
      exact mul_le_mul_of_nonneg_left (hC x) (inv_nonneg.mpr dist_nonneg)
    · rw [Set.indicator_of_notMem hx]
      have hg0 : g x = 0 := by
        by_contra hne
        exact hx (hsupp_ball hne)
      simp [hg0]
  calc ∫⁻ x, ‖(1 / dist x y) * g x‖ₑ
      ≤ ∫⁻ x, Set.indicator (Metric.closedBall y R)
          (fun x => ENNReal.ofReal C * ENNReal.ofReal (dist x y)⁻¹) x := lintegral_mono hpt
    _ = ∫⁻ x in Metric.closedBall y R, ENNReal.ofReal C * ENNReal.ofReal (dist x y)⁻¹ :=
          lintegral_indicator measurableSet_closedBall _
    _ = ENNReal.ofReal C * ∫⁻ x in Metric.closedBall y R, ENNReal.ofReal (dist x y)⁻¹ :=
          lintegral_const_mul _ (continuous_id.dist continuous_const).measurable.inv.ennreal_ofReal
    _ = ENNReal.ofReal C * ∫⁻ x in Metric.closedBall (0 : E3) R, ENNReal.ofReal (‖x‖⁻¹) := by
          congr 1
          have hmp : MeasurePreserving (fun x : E3 => x - y) volume volume :=
            MeasureTheory.measurePreserving_sub_right volume y
          have hpre : (fun x : E3 => x - y) ⁻¹' Metric.closedBall (0 : E3) R =
              Metric.closedBall y R := by
            ext x; simp [Metric.mem_closedBall, dist_eq_norm]
          rw [← hmp.setLIntegral_comp_preimage_emb (Homeomorph.subRight y).measurableEmbedding
            (fun z : E3 => ENNReal.ofReal (‖z‖⁻¹)) (Metric.closedBall (0 : E3) R), hpre]
          refine setLIntegral_congr_fun measurableSet_closedBall (fun x _ => ?_)
          simp [dist_eq_norm]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_inv_norm_closedBall_lt_top R hR)

private lemma integrable_two_electron_inv_dist
    {g : (Fin 2 → E3) → ℝ} (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) :
    Integrable (fun x : Fin 2 → E3 => (1 / dist (x 0) 0) * g x) ∧
    Integrable (fun x : Fin 2 → E3 => (1 / dist (x 1) 0) * g x) ∧
    Integrable (fun x : Fin 2 → E3 => (1 / dist (x 0) (x 1)) * g x) := by
  -- Pull back to E3 × E3 via volume_preserving_finTwoArrow
  let e := MeasurableEquiv.finTwoArrow (α := E3)
  have he : MeasurePreserving e volume volume := MeasureTheory.volume_preserving_finTwoArrow E3
  obtain ⟨R0, hR0⟩ := (hg_supp.isBounded).subset_closedBall 0
  let R : ℝ := max R0 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R0 1)
  obtain ⟨C0, hC0⟩ := (hg_supp.isCompact.image hg_cont.norm).isBounded.subset_closedBall 0
  let C : ℝ := max C0 0
  have hC_nn : 0 ≤ C := le_max_right C0 0
  have hC : ∀ x : Fin 2 → E3, ‖g x‖ ≤ C := by
    intro x
    by_cases hx : x ∈ tsupport g
    · have hmem := hC0 ⟨x, hx, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hmem
      exact le_trans hmem (le_max_left C0 0)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
      exact hC_nn
  have hsupp_box : ∀ x : Fin 2 → E3, g x ≠ 0 →
      x 0 ∈ Metric.closedBall (0 : E3) R ∧ x 1 ∈ Metric.closedBall (0 : E3) R := by
    intro x hx
    have hmem : x ∈ Metric.closedBall (0 : Fin 2 → E3) R :=
      Metric.closedBall_subset_closedBall (le_max_left R0 1) (hR0 (subset_tsupport g hx))
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_of_lt hR)] at hmem
    exact ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hmem 0,
           by rw [Metric.mem_closedBall, dist_zero_right]; exact hmem 1⟩
  have hvolR : (volume : Measure E3) (Metric.closedBall (0 : E3) R) < ⊤ :=
    measure_closedBall_lt_top
  have hfin_int : ∀ (K : E3 × E3 → ℝ),
      AEStronglyMeasurable K (volume.prod volume) →
      (∫⁻ x : E3, ∫⁻ y : E3, ‖K (x, y)‖ₑ < ⊤) →
      Integrable (fun x : Fin 2 → E3 => K (x 0, x 1)) volume := by
    intro K hKmeas hKfin
    have hIntK : Integrable K (volume.prod volume) := by
      refine ⟨hKmeas, ?_⟩
      rw [HasFiniteIntegral, lintegral_prod _ hKmeas.enorm]
      exact hKfin
    exact (he.integrable_comp_emb e.measurableEmbedding).mpr hIntK
  let I2R : ENNReal := ∫⁻ z in Metric.closedBall (0 : E3) (2 * R), ENNReal.ofReal (‖z‖⁻¹)
  have hI2R : I2R < ⊤ := lintegral_inv_norm_closedBall_lt_top (2 * R) (by linarith)
  have hIR : ∫⁻ z in Metric.closedBall (0 : E3) R, ENNReal.ofReal (‖z‖⁻¹) < ⊤ :=
    lintegral_inv_norm_closedBall_lt_top R hR
  have hpair_cont : Continuous (fun p : E3 × E3 => g ![p.1, p.2]) :=
    hg_cont.comp (continuous_pi fun i => by fin_cases i; exact continuous_fst; exact continuous_snd)
  refine ⟨?_, ?_, ?_⟩
  · -- 1 / dist (x 0) 0
    refine (hfin_int (fun p => (1 / dist p.1 0) * g ![p.1, p.2]) ?_ ?_).congr
      (Filter.Eventually.of_forall fun x => by
        dsimp only
        rw [show ![x 0, x 1] = x by ext i; fin_cases i <;> rfl])
    · exact ((continuous_fst.dist continuous_const).measurable.const_div 1).mul
        hpair_cont.measurable |>.aestronglyMeasurable
    · calc ∫⁻ x : E3, ∫⁻ y : E3, ‖(1 / dist x 0) * g ![x, y]‖ₑ
          ≤ ∫⁻ x : E3, Set.indicator (Metric.closedBall (0 : E3) R)
              (fun x => ENNReal.ofReal C * ENNReal.ofReal (‖x‖⁻¹) *
                volume (Metric.closedBall (0 : E3) R)) x := by
            refine lintegral_mono fun x => ?_
            by_cases hx : x ∈ Metric.closedBall (0 : E3) R
            · rw [Set.indicator_of_mem hx]
              calc ∫⁻ y : E3, ‖(1 / dist x 0) * g ![x, y]‖ₑ
                  ≤ ∫⁻ y : E3, Set.indicator (Metric.closedBall (0 : E3) R)
                      (fun _ => ENNReal.ofReal C * ENNReal.ofReal (‖x‖⁻¹)) y := by
                    refine lintegral_mono fun y => ?_
                    by_cases hy : y ∈ Metric.closedBall (0 : E3) R
                    · rw [Set.indicator_of_mem hy, Real.enorm_eq_ofReal_abs, abs_mul, one_div,
                        dist_zero_right, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
                        ← Real.norm_eq_abs, ← ENNReal.ofReal_mul hC_nn]
                      apply ENNReal.ofReal_le_ofReal
                      rw [mul_comm C]
                      exact mul_le_mul_of_nonneg_left (hC ![x, y]) (inv_nonneg.mpr (norm_nonneg x))
                    · rw [Set.indicator_of_notMem hy]
                      have hg0 : g ![x, y] = 0 := by
                        by_contra hne; exact hy (hsupp_box ![x, y] hne).2
                      simp [hg0]
                _ = ENNReal.ofReal C * ENNReal.ofReal (‖x‖⁻¹) *
                      volume (Metric.closedBall (0 : E3) R) := by
                    rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const]
            · rw [Set.indicator_of_notMem hx]
              have h0 : ∀ y : E3, ‖(1 / dist x 0) * g ![x, y]‖ₑ = 0 := fun y => by
                have hg0 : g ![x, y] = 0 := by
                  by_contra hne; exact hx (hsupp_box ![x, y] hne).1
                simp [hg0]
              simp_rw [h0]; simp
        _ = ENNReal.ofReal C * volume (Metric.closedBall (0 : E3) R) *
              ∫⁻ x in Metric.closedBall (0 : E3) R, ENNReal.ofReal (‖x‖⁻¹) := by
            rw [lintegral_indicator measurableSet_closedBall]
            have : ∀ x : E3, ENNReal.ofReal C * ENNReal.ofReal (‖x‖⁻¹) *
                volume (Metric.closedBall (0 : E3) R) =
                (ENNReal.ofReal C * volume (Metric.closedBall (0 : E3) R)) *
                  ENNReal.ofReal (‖x‖⁻¹) := fun x => by ring
            simp_rw [this]
            rw [lintegral_const_mul _ (by fun_prop)]
        _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvolR) hIR
  · -- 1 / dist (x 1) 0
    refine (hfin_int (fun p => (1 / dist p.2 0) * g ![p.1, p.2]) ?_ ?_).congr
      (Filter.Eventually.of_forall fun x => by
        dsimp only
        rw [show ![x 0, x 1] = x by ext i; fin_cases i <;> rfl])
    · exact ((continuous_snd.dist continuous_const).measurable.const_div 1).mul
        hpair_cont.measurable |>.aestronglyMeasurable
    · calc ∫⁻ x : E3, ∫⁻ y : E3, ‖(1 / dist y 0) * g ![x, y]‖ₑ
          ≤ ∫⁻ x : E3, Set.indicator (Metric.closedBall (0 : E3) R)
              (fun _ => ENNReal.ofReal C *
                ∫⁻ y in Metric.closedBall (0 : E3) R, ENNReal.ofReal (‖y‖⁻¹)) x := by
            refine lintegral_mono fun x => ?_
            by_cases hx : x ∈ Metric.closedBall (0 : E3) R
            · rw [Set.indicator_of_mem hx]
              calc ∫⁻ y : E3, ‖(1 / dist y 0) * g ![x, y]‖ₑ
                  ≤ ∫⁻ y : E3, Set.indicator (Metric.closedBall (0 : E3) R)
                      (fun y => ENNReal.ofReal C * ENNReal.ofReal (‖y‖⁻¹)) y := by
                    refine lintegral_mono fun y => ?_
                    by_cases hy : y ∈ Metric.closedBall (0 : E3) R
                    · rw [Set.indicator_of_mem hy, Real.enorm_eq_ofReal_abs, abs_mul, one_div,
                        dist_zero_right, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg y)),
                        ← Real.norm_eq_abs, ← ENNReal.ofReal_mul hC_nn]
                      apply ENNReal.ofReal_le_ofReal
                      rw [mul_comm C]
                      exact mul_le_mul_of_nonneg_left (hC ![x, y]) (inv_nonneg.mpr (norm_nonneg y))
                    · rw [Set.indicator_of_notMem hy]
                      have hg0 : g ![x, y] = 0 := by
                        by_contra hne; exact hy (hsupp_box ![x, y] hne).2
                      simp [hg0]
                _ = ENNReal.ofReal C *
                      ∫⁻ y in Metric.closedBall (0 : E3) R, ENNReal.ofReal (‖y‖⁻¹) := by
                    rw [lintegral_indicator measurableSet_closedBall,
                      lintegral_const_mul _ (by fun_prop)]
            · rw [Set.indicator_of_notMem hx]
              have h0 : ∀ y : E3, ‖(1 / dist y 0) * g ![x, y]‖ₑ = 0 := fun y => by
                have hg0 : g ![x, y] = 0 := by
                  by_contra hne; exact hx (hsupp_box ![x, y] hne).1
                simp [hg0]
              simp_rw [h0]; simp
        _ = ENNReal.ofReal C *
              (∫⁻ y in Metric.closedBall (0 : E3) R, ENNReal.ofReal (‖y‖⁻¹)) *
              volume (Metric.closedBall (0 : E3) R) := by
            rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const]
        _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hIR) hvolR
  · -- 1 / dist (x 0) (x 1)
    refine (hfin_int (fun p => (1 / dist p.1 p.2) * g ![p.1, p.2]) ?_ ?_).congr
      (Filter.Eventually.of_forall fun x => by
        dsimp only
        rw [show ![x 0, x 1] = x by ext i; fin_cases i <;> rfl])
    · exact ((continuous_fst.dist continuous_snd).measurable.const_div 1).mul
        hpair_cont.measurable |>.aestronglyMeasurable
    · calc ∫⁻ x : E3, ∫⁻ y : E3, ‖(1 / dist x y) * g ![x, y]‖ₑ
          ≤ ∫⁻ x : E3, Set.indicator (Metric.closedBall (0 : E3) R)
              (fun _ => ENNReal.ofReal C * I2R) x := by
            refine lintegral_mono fun x => ?_
            by_cases hx : x ∈ Metric.closedBall (0 : E3) R
            · rw [Set.indicator_of_mem hx]
              calc ∫⁻ y : E3, ‖(1 / dist x y) * g ![x, y]‖ₑ
                  ≤ ∫⁻ y : E3, Set.indicator (Metric.closedBall x (2 * R))
                      (fun y => ENNReal.ofReal C * ENNReal.ofReal (dist x y)⁻¹) y := by
                    refine lintegral_mono fun y => ?_
                    by_cases hy : y ∈ Metric.closedBall (0 : E3) R
                    · have hyx : y ∈ Metric.closedBall x (2 * R) := by
                        rw [Metric.mem_closedBall] at hx hy ⊢
                        calc dist y x ≤ dist y 0 + dist 0 x := dist_triangle y 0 x
                          _ = dist y 0 + dist x 0 := by rw [dist_comm 0 x]
                          _ ≤ R + R := add_le_add hy hx
                          _ = 2 * R := by ring
                      rw [Set.indicator_of_mem hyx, Real.enorm_eq_ofReal_abs, abs_mul, one_div,
                        abs_of_nonneg (inv_nonneg.mpr dist_nonneg), ← Real.norm_eq_abs,
                        ← ENNReal.ofReal_mul hC_nn]
                      apply ENNReal.ofReal_le_ofReal
                      rw [mul_comm C]
                      exact mul_le_mul_of_nonneg_left (hC ![x, y]) (inv_nonneg.mpr dist_nonneg)
                    · have hg0 : g ![x, y] = 0 := by
                        by_contra hne; exact hy (hsupp_box ![x, y] hne).2
                      simp [hg0]
                _ = ENNReal.ofReal C *
                      ∫⁻ y in Metric.closedBall x (2 * R), ENNReal.ofReal (dist x y)⁻¹ := by
                    rw [lintegral_indicator measurableSet_closedBall,
                      lintegral_const_mul _ (by fun_prop)]
                _ = ENNReal.ofReal C * I2R := by
                    congr 1
                    have hmp : MeasurePreserving (fun y : E3 => y - x) volume volume :=
                      MeasureTheory.measurePreserving_sub_right volume x
                    have hpre : (fun y : E3 => y - x) ⁻¹' Metric.closedBall (0 : E3) (2 * R) =
                        Metric.closedBall x (2 * R) := by
                      ext y; simp [Metric.mem_closedBall, dist_eq_norm]
                    dsimp only [I2R]
                    rw [← hmp.setLIntegral_comp_preimage_emb (Homeomorph.subRight x).measurableEmbedding
                      (fun z : E3 => ENNReal.ofReal (‖z‖⁻¹)) (Metric.closedBall (0 : E3) (2 * R)), hpre]
                    refine setLIntegral_congr_fun measurableSet_closedBall (fun y _ => ?_)
                    rw [dist_comm, dist_eq_norm]
            · rw [Set.indicator_of_notMem hx]
              have h0 : ∀ y : E3, ‖(1 / dist x y) * g ![x, y]‖ₑ = 0 := fun y => by
                have hg0 : g ![x, y] = 0 := by
                  by_contra hne; exact hx (hsupp_box ![x, y] hne).1
                simp [hg0]
              simp_rw [h0]; simp
        _ = ENNReal.ofReal C * I2R * volume (Metric.closedBall (0 : E3) R) := by
            rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const]
        _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI2R) hvolR

/-! ### Part 2: 3D Hardy inequality and lower bound on `atomEnergy 1 Z` -/

private lemma integral_deriv_eq_zero_of_compactSupport_real
    {h : ℝ → ℝ} (hh_diff : ContDiff ℝ 1 h) (hh_supp : HasCompactSupport h) :
    ∫ t : ℝ, deriv h t = 0 := by
  obtain ⟨R0, hR0⟩ := (hh_supp.isBounded).subset_closedBall 0
  let R : ℝ := max R0 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R0 1)
  have hzero : ∀ t : ℝ, R < |t| → h t = 0 := by
    intro t ht
    by_contra hne
    have hmem := hR0 (subset_tsupport h hne)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    linarith [le_max_left R0 1]
  have hdzero : ∀ t : ℝ, R + 1 < |t| → deriv h t = 0 := by
    intro t ht
    have hev : h =ᶠ[nhds t] 0 := by
      filter_upwards [Metric.ball_mem_nhds t (by norm_num : (0 : ℝ) < 1)] with s hs
      rw [Metric.mem_ball, Real.dist_eq] at hs
      have : R < |s| := by
        have h1 := abs_sub_abs_le_abs_sub t s
        rw [abs_sub_comm] at h1
        linarith
      exact hzero s this
    rw [Filter.EventuallyEq.deriv_eq hev]; simp
  let B : ℝ := R + 2
  have hB : 0 < B := by linarith
  have hcont : Continuous (deriv h) := hh_diff.continuous_deriv (by norm_num)
  have hsupp_d : Function.support (deriv h) ⊆ Set.Ioc (-B) B := by
    intro t ht
    by_contra hnot
    have hgt : R + 1 < |t| := by
      simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hnot
      rcases hnot with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    exact ht (hdzero t hgt)
  have hint_eq : ∫ t : ℝ, deriv h t = ∫ t in (-B)..B, deriv h t := by
    rw [intervalIntegral.integral_of_le (by linarith : -B ≤ B)]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
    by_contra hne
    exact ht (hsupp_d hne)
  rw [hint_eq, intervalIntegral.integral_deriv_eq_sub
    (fun t _ => (hh_diff.differentiable (by norm_num)) t)
    (hcont.intervalIntegrable (-B) B)]
  have hB1 : h B = 0 := hzero B (by rw [abs_of_pos hB]; linarith)
  have hB2 : h (-B) = 0 := hzero (-B) (by rw [abs_neg, abs_of_pos hB]; linarith)
  rw [hB1, hB2, sub_self]

private lemma integral_partial_eq_zero_of_compactSupport
    {F : E3 → ℝ} (hF_diff : ContDiff ℝ 1 F) (hF_supp : HasCompactSupport F) (a : Fin 3) :
    ∫ x : E3, fderiv ℝ F x (EuclideanSpace.single a (1 : ℝ)) = 0 := by
  let toE3 := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  have hmp1 : MeasurePreserving (WithLp.toLp 2 : (Fin 3 → ℝ) → E3) volume volume :=
    PiLp.volume_preserving_toLp (Fin 3)
  let e_split := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) a
  have hmp2 : MeasurePreserving e_split volume volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) a
  let g : E3 → ℝ := fun x => fderiv ℝ F x (EuclideanSpace.single a (1 : ℝ))
  have hg_cont : Continuous g :=
    (hF_diff.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hg_supp : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact hF_supp.isCompact fun x hx => ?_
    by_contra hnot
    have hev : F =ᶠ[nhds x] 0 := by
      have hopen : IsOpen (tsupport F)ᶜ := (isClosed_tsupport F).isOpen_compl
      filter_upwards [hopen.mem_nhds hnot] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hfd : fderiv ℝ F x = 0 := by
      rw [hev.fderiv_eq]; simp
    exact hx (by simp [g, hfd])
  have hg_int : Integrable g volume := hg_cont.integrable_of_hasCompactSupport hg_supp
  -- Pull back to Fin 3 → ℝ, then split off coordinate a
  have h1 : ∫ x : E3, g x = ∫ p : ℝ × (Fin 2 → ℝ), g (WithLp.toLp 2 (e_split.symm p)) := by
    rw [← hmp1.integral_comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toHomeomorph.measurableEmbedding g]
    rw [← hmp2.symm.integral_comp e_split.symm.measurableEmbedding (fun v : Fin 3 → ℝ => g (WithLp.toLp 2 v))]
  rw [h1]
  have hint_prod : Integrable (fun p : ℝ × (Fin 2 → ℝ) => g (WithLp.toLp 2 (e_split.symm p)))
      (volume.prod volume) := by
    have h1' : Integrable (fun v : Fin 3 → ℝ => g (WithLp.toLp 2 v)) volume :=
      (hmp1.integrable_comp_emb (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toHomeomorph.measurableEmbedding).mpr hg_int
    exact (hmp2.symm.integrable_comp_emb e_split.symm.measurableEmbedding).mpr h1'
  rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_symm _ hint_prod]
  refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
  -- For fixed y : Fin 2 → ℝ, the slice t ↦ F (toLp (a.insertNth t y)) is C¹ with compact support
  let slice : ℝ → E3 := fun t => WithLp.toLp 2 (a.insertNth t y)
  have hslice_eq : ∀ t : ℝ, WithLp.toLp 2 (e_split.symm (t, y)) = slice t := fun _ => rfl
  have hslice_hasDeriv : ∀ t : ℝ, HasDerivAt slice (EuclideanSpace.single a (1 : ℝ)) t := by
    intro t
    have hlin : slice = fun s : ℝ => slice 0 + s • EuclideanSpace.single a (1 : ℝ) := by
      funext s
      ext i
      simp only [slice, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.toLp_apply, EuclideanSpace.single_apply]
      by_cases hi : i = a
      · subst hi; simp
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
        simp [Fin.succAbove_ne]
    rw [hlin]
    have h1 := (hasDerivAt_const t (slice 0)).add ((hasDerivAt_id t).smul_const (EuclideanSpace.single a (1 : ℝ)))
    rwa [zero_add, one_smul] at h1
  have hderiv_eq : ∀ t : ℝ, g (slice t) = deriv (fun s => F (slice s)) t := by
    intro t
    have hcomp : HasDerivAt (fun s => F (slice s)) (fderiv ℝ F (slice t) (EuclideanSpace.single a (1 : ℝ))) t :=
      ((hF_diff.differentiable (by norm_num)) (slice t)).hasFDerivAt.comp_hasDerivAt t (hslice_hasDeriv t)
    exact hcomp.deriv.symm
  simp_rw [hslice_eq, hderiv_eq]
  have hslice_cd : ContDiff ℝ 1 (fun s => F (slice s)) := by
    have hlin : ContDiff ℝ 1 slice := by
      have heq : slice = fun s : ℝ => slice 0 + s • EuclideanSpace.single a (1 : ℝ) := by
        funext s; ext i
        simp only [slice, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          PiLp.toLp_apply, EuclideanSpace.single_apply]
        by_cases hi : i = a
        · subst hi; simp
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
          simp [Fin.succAbove_ne]
      rw [heq]
      exact contDiff_const.add (contDiff_id.smul contDiff_const)
    exact hF_diff.comp hlin
  have hslice_supp : HasCompactSupport (fun s => F (slice s)) := by
    obtain ⟨R, hR⟩ := (hF_supp.isBounded).subset_closedBall 0
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) fun t ht => ?_
    have hmem : slice t ∈ Metric.closedBall (0 : E3) R := hR (subset_tsupport F ht)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have hcoord : |t| ≤ ‖slice t‖ := by
      have := PiLp.norm_apply_le (slice t) a
      simpa [slice] using this
    exact abs_le.mp (le_trans hcoord hmem)
  exact integral_deriv_eq_zero_of_compactSupport_real hslice_cd hslice_supp

private lemma hardy_3d_eps
    {u : E3 → ℂ} (hu_diff : ContDiff ℝ 1 u) (hu_supp : HasCompactSupport u)
    {ε : ℝ} (hε : 0 < ε) :
    ∫ x : E3, ‖u x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ≤
      4 * ∫ x : E3, ∑ a : Fin 3, ‖fderiv ℝ u x (EuclideanSpace.single a (1 : ℝ))‖ ^ 2 := by
  let w : E3 → ℝ := fun x => ‖x‖ ^ 2 + ε ^ 2
  have hw_pos : ∀ x : E3, 0 < w x := fun x => by dsimp only [w]; positivity
  have hw_cd : ContDiff ℝ 1 w := by
    have heq : w = fun x : E3 => (∑ a : Fin 3, (x a) ^ 2) + ε ^ 2 := by
      funext x; dsimp only [w]
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    rw [heq]
    exact (ContDiff.sum fun a _ =>
      ((EuclideanSpace.proj a : E3 →L[ℝ] ℝ).contDiff).pow 2).add contDiff_const
  have hnormSq_cd : ContDiff ℝ 1 (fun x : E3 => ‖u x‖ ^ 2) := by
    have heq : (fun x : E3 => ‖u x‖ ^ 2) = fun x => (Complex.re (u x)) ^ 2 + (Complex.im (u x)) ^ 2 := by
      funext x; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [heq]
    exact ((Complex.reCLM.contDiff.comp hu_diff).pow 2).add
      ((Complex.imCLM.contDiff.comp hu_diff).pow 2)
  -- Partial derivative of F_a(x) = (x a / w x) * ‖u x‖^2 along e_a
  have hF_int_zero : ∀ a : Fin 3,
      ∫ x : E3,
        (((1 / w x - 2 * (x a) ^ 2 / (w x) ^ 2) * ‖u x‖ ^ 2) +
          (x a / w x) * (2 * (Complex.re (u x) * Complex.re (fderiv ℝ u x (EuclideanSpace.single a 1)) +
            Complex.im (u x) * Complex.im (fderiv ℝ u x (EuclideanSpace.single a 1))))) = 0 := by
    intro a
    let F : E3 → ℝ := fun x => (x a / w x) * ‖u x‖ ^ 2
    have hF_cd : ContDiff ℝ 1 F := by
      have hxa : ContDiff ℝ 1 (fun x : E3 => x a) := (EuclideanSpace.proj a : E3 →L[ℝ] ℝ).contDiff
      exact (hxa.div hw_cd (fun x => ne_of_gt (hw_pos x))).mul hnormSq_cd
    have hF_supp : HasCompactSupport F := by
      refine HasCompactSupport.of_support_subset_isCompact hu_supp.isCompact fun x hx => ?_
      have hux : u x ≠ 0 := by
        intro h0; apply hx; simp [F, h0]
      exact subset_tsupport u hux
    have h0 := integral_partial_eq_zero_of_compactSupport hF_cd hF_supp a
    rw [← h0]
    congr 1
    funext x
    let e_a : E3 := EuclideanSpace.single a (1 : ℝ)
    have hx0 : x + (0 : ℝ) • e_a = x := by simp
    have hline : HasDerivAt (fun t : ℝ => x + t • e_a) e_a 0 := by
      have h := (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const e_a)
      rwa [zero_add, one_smul] at h
    have hxa_d : HasDerivAt (fun t : ℝ => (x + t • e_a) a) 1 0 := by
      have heq : (fun t : ℝ => (x + t • e_a) a) = fun t => x a + t := by
        funext t; simp [e_a]
      rw [heq]
      have h := (hasDerivAt_const (0 : ℝ) (x a)).add (hasDerivAt_id (0 : ℝ))
      rwa [zero_add] at h
    have hw_d : HasDerivAt (fun t : ℝ => w (x + t • e_a)) (2 * x a) 0 := by
      have heq : (fun t : ℝ => w (x + t • e_a)) = fun t => w x + 2 * x a * t + t ^ 2 := by
        funext t
        dsimp only [w]
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        have hsum : ∑ i : Fin 3, ‖(x + t • e_a) i‖ ^ 2 =
            (∑ i : Fin 3, ‖x i‖ ^ 2) + 2 * x a * t + t ^ 2 := by
          have hpt : ∀ i : Fin 3, ‖(x + t • e_a) i‖ ^ 2 =
              ‖x i‖ ^ 2 + if i = a then 2 * x a * t + t ^ 2 else 0 := by
            intro i
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs,
              e_a, EuclideanSpace.single_apply]
            split_ifs with hi
            · subst hi; ring
            · ring
          simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
          ring
        linarith
      rw [heq]
      have hd := ((hasDerivAt_const (0 : ℝ) (w x)).add ((hasDerivAt_id (0 : ℝ)).const_mul (2 * x a))).add
        ((hasDerivAt_id (0 : ℝ)).pow 2)
      simp only [id_eq] at hd
      have hval : (0 : ℝ) + 2 * x a * 1 + ((2 : ℕ) : ℝ) * (0 : ℝ) ^ (2 - 1) * 1 = 2 * x a := by norm_num
      rwa [hval] at hd
    have hu_d : HasDerivAt (fun t : ℝ => u (x + t • e_a)) (fderiv ℝ u x e_a) 0 := by
      have h1 : HasFDerivAt u (fderiv ℝ u x) (x + (0 : ℝ) • e_a) := by
        rw [hx0]; exact ((hu_diff.differentiable (by norm_num)) x).hasFDerivAt
      exact h1.comp_hasDerivAt 0 hline
    have hre_d : HasDerivAt (fun t : ℝ => Complex.re (u (x + t • e_a)))
        (Complex.re (fderiv ℝ u x e_a)) 0 :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hu_d)
    have him_d : HasDerivAt (fun t : ℝ => Complex.im (u (x + t • e_a)))
        (Complex.im (fderiv ℝ u x e_a)) 0 :=
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hu_d)
    have hns_d : HasDerivAt (fun t : ℝ => ‖u (x + t • e_a)‖ ^ 2)
        (2 * (Complex.re (u x) * Complex.re (fderiv ℝ u x e_a) +
          Complex.im (u x) * Complex.im (fderiv ℝ u x e_a))) 0 := by
      have heq : (fun t : ℝ => ‖u (x + t • e_a)‖ ^ 2) =
          fun t => (Complex.re (u (x + t • e_a))) ^ 2 + (Complex.im (u (x + t • e_a))) ^ 2 := by
        funext t; rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [heq]
      have hd := (hre_d.pow 2).add (him_d.pow 2)
      rw [hx0] at hd
      have hval : ((2 : ℕ) : ℝ) * (u x).re ^ (2 - 1) * ((fderiv ℝ u x) e_a).re +
          ((2 : ℕ) : ℝ) * (u x).im ^ (2 - 1) * ((fderiv ℝ u x) e_a).im =
          2 * ((u x).re * ((fderiv ℝ u x) e_a).re + (u x).im * ((fderiv ℝ u x) e_a).im) := by
        simp; ring
      rwa [hval] at hd
    have hdiv_d : HasDerivAt (fun t : ℝ => (x + t • e_a) a / w (x + t • e_a))
        (1 / w x - 2 * (x a) ^ 2 / (w x) ^ 2) 0 := by
      have hd := hxa_d.div hw_d (by rw [hx0]; exact ne_of_gt (hw_pos x))
      rw [hx0] at hd
      have hne : w x ≠ 0 := ne_of_gt (hw_pos x)
      have hval : (1 * w x - x a * (2 * x a)) / w x ^ 2 = 1 / w x - 2 * (x a) ^ 2 / w x ^ 2 := by
        field_simp [hne]
      rwa [hval] at hd
    have hF_d : HasDerivAt (fun t : ℝ => F (x + t • e_a))
        ((1 / w x - 2 * (x a) ^ 2 / (w x) ^ 2) * ‖u x‖ ^ 2 +
          (x a / w x) * (2 * (Complex.re (u x) * Complex.re (fderiv ℝ u x e_a) +
            Complex.im (u x) * Complex.im (fderiv ℝ u x e_a)))) 0 := by
      have hd := hdiv_d.mul hns_d
      rw [hx0] at hd
      exact hd
    have hF_d2 : HasDerivAt (fun t : ℝ => F (x + t • e_a)) (fderiv ℝ F x e_a) 0 := by
      have h1 : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • e_a) := by
        rw [hx0]; exact ((hF_cd.differentiable (by norm_num)) x).hasFDerivAt
      exact h1.comp_hasDerivAt 0 hline
    exact hF_d.unique hF_d2
  -- Integrability of each summand (continuous with compact support)
  have hint_a : ∀ a : Fin 3, Integrable (fun x : E3 =>
      (((1 / w x - 2 * (x a) ^ 2 / (w x) ^ 2) * ‖u x‖ ^ 2) +
        (x a / w x) * (2 * (Complex.re (u x) * Complex.re (fderiv ℝ u x (EuclideanSpace.single a 1)) +
          Complex.im (u x) * Complex.im (fderiv ℝ u x (EuclideanSpace.single a 1)))))) volume := by
    intro a
    have hcont : Continuous (fun x : E3 =>
        (((1 / w x - 2 * (x a) ^ 2 / (w x) ^ 2) * ‖u x‖ ^ 2) +
          (x a / w x) * (2 * (Complex.re (u x) * Complex.re (fderiv ℝ u x (EuclideanSpace.single a 1)) +
            Complex.im (u x) * Complex.im (fderiv ℝ u x (EuclideanSpace.single a 1)))))) := by
      have hxa : Continuous (fun x : E3 => x a) :=
        (EuclideanSpace.proj a : E3 →L[ℝ] ℝ).continuous
      have hdu : Continuous (fun x : E3 => fderiv ℝ u x (EuclideanSpace.single a 1)) :=
        (hu_diff.continuous_fderiv (by norm_num)).clm_apply continuous_const
      have hw_cont : Continuous w := hw_cd.continuous
      have hu_cont : Continuous u := hu_diff.continuous
      have hre_cont : Continuous (fun x : E3 => Complex.re (u x)) := Complex.continuous_re.comp hu_cont
      have him_cont : Continuous (fun x : E3 => Complex.im (u x)) := Complex.continuous_im.comp hu_cont
      have hdre_cont : Continuous (fun x : E3 => Complex.re (fderiv ℝ u x (EuclideanSpace.single a 1))) :=
        Complex.continuous_re.comp hdu
      have hdim_cont : Continuous (fun x : E3 => Complex.im (fderiv ℝ u x (EuclideanSpace.single a 1))) :=
        Complex.continuous_im.comp hdu
      have hns_cont : Continuous (fun x : E3 => ‖u x‖ ^ 2) := (hu_cont.norm).pow 2
      have hdiv1 : Continuous (fun x : E3 => 1 / w x) :=
        continuous_const.div hw_cont (fun x => ne_of_gt (hw_pos x))
      have hdiv2 : Continuous (fun x : E3 => 2 * (x a) ^ 2 / (w x) ^ 2) :=
        (continuous_const.mul (hxa.pow 2)).div (hw_cont.pow 2) (fun x => pow_ne_zero 2 (ne_of_gt (hw_pos x)))
      have hdiv3 : Continuous (fun x : E3 => x a / w x) :=
        hxa.div hw_cont (fun x => ne_of_gt (hw_pos x))
      exact ((hdiv1.sub hdiv2).mul hns_cont).add
        (hdiv3.mul (continuous_const.mul ((hre_cont.mul hdre_cont).add (him_cont.mul hdim_cont))))
    have hsupp : HasCompactSupport (fun x : E3 =>
        (((1 / w x - 2 * (x a) ^ 2 / (w x) ^ 2) * ‖u x‖ ^ 2) +
          (x a / w x) * (2 * (Complex.re (u x) * Complex.re (fderiv ℝ u x (EuclideanSpace.single a 1)) +
            Complex.im (u x) * Complex.im (fderiv ℝ u x (EuclideanSpace.single a 1)))))) := by
      refine HasCompactSupport.of_support_subset_isCompact hu_supp.isCompact fun x hx => ?_
      have hux : u x ≠ 0 := by
        intro h0; apply hx; simp [h0]
      exact subset_tsupport u hux
    exact hcont.integrable_of_hasCompactSupport hsupp
  have hsum_zero : ∫ x : E3, ∑ a : Fin 3,
      (((1 / w x - 2 * (x a) ^ 2 / (w x) ^ 2) * ‖u x‖ ^ 2) +
        (x a / w x) * (2 * (Complex.re (u x) * Complex.re (fderiv ℝ u x (EuclideanSpace.single a 1)) +
          Complex.im (u x) * Complex.im (fderiv ℝ u x (EuclideanSpace.single a 1))))) = 0 := by
    rw [MeasureTheory.integral_finset_sum Finset.univ (fun a _ => hint_a a)]
    exact Finset.sum_eq_zero fun a _ => hF_int_zero a
  -- Pointwise lower bound on the sum:
  -- sum ≥ (1 / (2 * w x)) * ‖u x‖^2 - 2 * ∑ a, ‖∂_a u x‖^2
  have hpt : ∀ x : E3,
      ‖u x‖ ^ 2 / (2 * w x) - 2 * ∑ a : Fin 3, ‖fderiv ℝ u x (EuclideanSpace.single a (1 : ℝ))‖ ^ 2 ≤
      ∑ a : Fin 3,
        (((1 / w x - 2 * (x a) ^ 2 / (w x) ^ 2) * ‖u x‖ ^ 2) +
          (x a / w x) * (2 * (Complex.re (u x) * Complex.re (fderiv ℝ u x (EuclideanSpace.single a 1)) +
            Complex.im (u x) * Complex.im (fderiv ℝ u x (EuclideanSpace.single a 1))))) := by
    intro x
    have hnorm_x : ∑ a : Fin 3, (x a) ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    have hterm_le : ∀ a : Fin 3,
        -(x a) ^ 2 / (2 * (w x) ^ 2) * ‖u x‖ ^ 2 -
          2 * ‖fderiv ℝ u x (EuclideanSpace.single a (1 : ℝ))‖ ^ 2 ≤
        (x a / w x) * (2 * (Complex.re (u x) * Complex.re (fderiv ℝ u x (EuclideanSpace.single a 1)) +
          Complex.im (u x) * Complex.im (fderiv ℝ u x (EuclideanSpace.single a 1)))) := by
      intro a
      set v := fderiv ℝ u x (EuclideanSpace.single a (1 : ℝ))
      have hsq1 : 0 ≤ (x a * Complex.re (u x) + 2 * w x * Complex.re v) ^ 2 := sq_nonneg _
      have hsq2 : 0 ≤ (x a * Complex.im (u x) + 2 * w x * Complex.im v) ^ 2 := sq_nonneg _
      have hu2 : ‖u x‖ ^ 2 = (Complex.re (u x)) ^ 2 + (Complex.im (u x)) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have hv2 : ‖v‖ ^ 2 = (Complex.re v) ^ 2 + (Complex.im v) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have hwpos : 0 < w x := hw_pos x
      have hwne : w x ≠ 0 := ne_of_gt hwpos
      have hnonneg : 0 ≤ ((x a * Complex.re (u x) + 2 * w x * Complex.re v) ^ 2 +
          (x a * Complex.im (u x) + 2 * w x * Complex.im v) ^ 2) / (2 * (w x) ^ 2) :=
        div_nonneg (add_nonneg hsq1 hsq2) (by positivity)
      have hexp :
          ((x a * Complex.re (u x) + 2 * w x * Complex.re v) ^ 2 +
            (x a * Complex.im (u x) + 2 * w x * Complex.im v) ^ 2) / (2 * (w x) ^ 2) =
          (x a) ^ 2 / (2 * (w x) ^ 2) * ‖u x‖ ^ 2 + 2 * ‖v‖ ^ 2 +
          (x a / w x) * (2 * (Complex.re (u x) * Complex.re v + Complex.im (u x) * Complex.im v)) := by
        rw [hu2, hv2]
        field_simp [hwne]
        ring
      have h0 : 0 ≤ (x a) ^ 2 / (2 * (w x) ^ 2) * ‖u x‖ ^ 2 + 2 * ‖v‖ ^ 2 +
          (x a / w x) * (2 * (Complex.re (u x) * Complex.re v + Complex.im (u x) * Complex.im v)) :=
        hexp ▸ hnonneg
      change -(x a) ^ 2 / (2 * (w x) ^ 2) * ‖u x‖ ^ 2 - 2 * ‖v‖ ^ 2 ≤
        (x a / w x) * (2 * (Complex.re (u x) * Complex.re v + Complex.im (u x) * Complex.im v))
      rw [neg_div]
      linarith [h0]
    have hsum1 : ∑ a : Fin 3, (1 / w x - 2 * (x a) ^ 2 / (w x) ^ 2) * ‖u x‖ ^ 2 =
        (3 / w x - 2 * ‖x‖ ^ 2 / (w x) ^ 2) * ‖u x‖ ^ 2 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have h2 : ∑ a : Fin 3, 2 * (x a) ^ 2 / (w x) ^ 2 = 2 * ‖x‖ ^ 2 / (w x) ^ 2 := by
        rw [← hnorm_x, Finset.mul_sum, Finset.sum_div]
      rw [h2]; ring
    have hsum2 : ∑ a : Fin 3, (-(x a) ^ 2 / (2 * (w x) ^ 2) * ‖u x‖ ^ 2 -
          2 * ‖fderiv ℝ u x (EuclideanSpace.single a (1 : ℝ))‖ ^ 2) =
        -‖x‖ ^ 2 / (2 * (w x) ^ 2) * ‖u x‖ ^ 2 -
          2 * ∑ a : Fin 3, ‖fderiv ℝ u x (EuclideanSpace.single a (1 : ℝ))‖ ^ 2 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      congr 1
      have : ∑ a : Fin 3, -(x a) ^ 2 / (2 * (w x) ^ 2) * ‖u x‖ ^ 2 =
          -(∑ a : Fin 3, (x a) ^ 2) / (2 * (w x) ^ 2) * ‖u x‖ ^ 2 := by
        rw [← Finset.sum_mul, ← Finset.sum_div, Finset.sum_neg_distrib]
      rw [this, hnorm_x]
    have hcomb := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => hterm_le a)
    rw [Finset.sum_add_distrib, hsum1]
    rw [hsum2] at hcomb
    have hge : ‖u x‖ ^ 2 / (2 * w x) ≤
        (3 / w x - 2 * ‖x‖ ^ 2 / (w x) ^ 2) * ‖u x‖ ^ 2 -
          ‖x‖ ^ 2 / (2 * (w x) ^ 2) * ‖u x‖ ^ 2 := by
      have hwpos : 0 < w x := hw_pos x
      have hwne : w x ≠ 0 := ne_of_gt hwpos
      have hdiff : (3 / w x - 2 * ‖x‖ ^ 2 / (w x) ^ 2) - ‖x‖ ^ 2 / (2 * (w x) ^ 2) - 1 / (2 * w x) =
          (5 * ε ^ 2) / (2 * (w x) ^ 2) := by
        dsimp only [w]
        field_simp [hwne]
        ring
      have hnn : 0 ≤ (5 * ε ^ 2) / (2 * (w x) ^ 2) := by positivity
      have hmul : 0 ≤ ((3 / w x - 2 * ‖x‖ ^ 2 / (w x) ^ 2) - ‖x‖ ^ 2 / (2 * (w x) ^ 2) -
          1 / (2 * w x)) * ‖u x‖ ^ 2 := by
        rw [hdiff]; exact mul_nonneg hnn (sq_nonneg ‖u x‖)
      have hring : ((3 / w x - 2 * ‖x‖ ^ 2 / (w x) ^ 2) - ‖x‖ ^ 2 / (2 * (w x) ^ 2) -
          1 / (2 * w x)) * ‖u x‖ ^ 2 =
          (3 / w x - 2 * ‖x‖ ^ 2 / (w x) ^ 2) * ‖u x‖ ^ 2 - ‖x‖ ^ 2 / (2 * (w x) ^ 2) * ‖u x‖ ^ 2 -
          ‖u x‖ ^ 2 / (2 * w x) := by ring
      linarith
    have hring2 : (3 / w x - 2 * ‖x‖ ^ 2 / (w x) ^ 2) * ‖u x‖ ^ 2 +
        (-‖x‖ ^ 2 / (2 * (w x) ^ 2) * ‖u x‖ ^ 2 -
          2 * ∑ a : Fin 3, ‖fderiv ℝ u x (EuclideanSpace.single a (1 : ℝ))‖ ^ 2) =
        (3 / w x - 2 * ‖x‖ ^ 2 / (w x) ^ 2) * ‖u x‖ ^ 2 -
          ‖x‖ ^ 2 / (2 * (w x) ^ 2) * ‖u x‖ ^ 2 -
          2 * ∑ a : Fin 3, ‖fderiv ℝ u x (EuclideanSpace.single a (1 : ℝ))‖ ^ 2 := by ring
    linarith
  have hint_lhs1 : Integrable (fun x : E3 => ‖u x‖ ^ 2 / (2 * w x)) volume := by
    have hcont : Continuous (fun x : E3 => ‖u x‖ ^ 2 / (2 * w x)) := by
      fun_prop (disch := intro x; exact mul_ne_zero two_ne_zero (ne_of_gt (hw_pos x)))
    have hsupp : HasCompactSupport (fun x : E3 => ‖u x‖ ^ 2 / (2 * w x)) := by
      refine HasCompactSupport.of_support_subset_isCompact hu_supp.isCompact fun x hx => ?_
      have : u x ≠ 0 := fun h0 => hx (by simp [h0])
      exact subset_tsupport u this
    exact hcont.integrable_of_hasCompactSupport hsupp
  have hint_lhs2 : Integrable (fun x : E3 => ∑ a : Fin 3,
      ‖fderiv ℝ u x (EuclideanSpace.single a (1 : ℝ))‖ ^ 2) volume := by
    have hcont : Continuous (fun x : E3 => ∑ a : Fin 3,
        ‖fderiv ℝ u x (EuclideanSpace.single a (1 : ℝ))‖ ^ 2) :=
      continuous_finset_sum _ fun a _ =>
        (((hu_diff.continuous_fderiv (by norm_num)).clm_apply continuous_const).norm).pow 2
    have hsupp : HasCompactSupport (fun x : E3 => ∑ a : Fin 3,
        ‖fderiv ℝ u x (EuclideanSpace.single a (1 : ℝ))‖ ^ 2) := by
      refine HasCompactSupport.of_support_subset_isCompact hu_supp.isCompact fun x hx => ?_
      by_contra hnot
      have hev : u =ᶠ[nhds x] 0 := by
        filter_upwards [(isClosed_tsupport u).isOpen_compl.mem_nhds hnot] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have hfd : fderiv ℝ u x = 0 := by rw [hev.fderiv_eq]; simp
      exact hx (by simp [hfd])
    exact hcont.integrable_of_hasCompactSupport hsupp
  have hint_rhs : Integrable (fun x : E3 => ∑ a : Fin 3,
      (((1 / w x - 2 * (x a) ^ 2 / (w x) ^ 2) * ‖u x‖ ^ 2) +
        (x a / w x) * (2 * (Complex.re (u x) * Complex.re (fderiv ℝ u x (EuclideanSpace.single a 1)) +
          Complex.im (u x) * Complex.im (fderiv ℝ u x (EuclideanSpace.single a 1)))))) volume :=
    integrable_finset_sum _ fun a _ => hint_a a
  have hsub_int : Integrable (fun x : E3 => ‖u x‖ ^ 2 / (2 * w x) -
      2 * ∑ a : Fin 3, ‖fderiv ℝ u x (EuclideanSpace.single a (1 : ℝ))‖ ^ 2) volume :=
    hint_lhs1.sub (hint_lhs2.const_mul 2)
  have hmono := MeasureTheory.integral_mono hsub_int hint_rhs hpt
  rw [hsum_zero, MeasureTheory.integral_sub hint_lhs1 (hint_lhs2.const_mul 2),
    MeasureTheory.integral_const_mul] at hmono
  have hdiv2 : ∫ x : E3, ‖u x‖ ^ 2 / (2 * w x) = (1 / 2 : ℝ) * ∫ x : E3, ‖u x‖ ^ 2 / w x := by
    rw [← MeasureTheory.integral_const_mul]
    congr 1; funext x; ring
  rw [hdiv2] at hmono
  linarith

private lemma hydrogen_lower_bound
    {u : E3 → ℂ} (hu_diff : ContDiff ℝ 1 u) (hu_supp : HasCompactSupport u) (Z : ℕ) :
    -2 * (Z : ℝ) ^ 2 * (∫ x : E3, ‖u x‖ ^ 2) ≤
      (1 / 2 : ℝ) * (∫ x : E3, ∑ a : Fin 3, ‖fderiv ℝ u x (EuclideanSpace.single a (1 : ℝ))‖ ^ 2) -
        (∫ x : E3, ((Z : ℝ) / dist x 0) * ‖u x‖ ^ 2) := by
  let g : E3 → ℝ := fun x => ‖u x‖ ^ 2
  have hg_cont : Continuous g := (hu_diff.continuous.norm).pow 2
  have hg_supp : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact hu_supp.isCompact fun x hx => ?_
    exact subset_tsupport u (fun h0 => hx (by simp [g, h0]))
  have hdom : Integrable (fun x : E3 => ((Z : ℝ) / dist x 0) * ‖u x‖ ^ 2) volume := by
    have h1 := (integrable_inv_dist_mul_of_compactSupport hg_cont hg_supp 0).const_mul (Z : ℝ)
    convert h1 using 1
    funext x; dsimp only [g]; ring
  have hg_int : Integrable g volume := hg_cont.integrable_of_hasCompactSupport hg_supp
  -- For each n : ℕ, ε_n = 1 / (n + 1 : ℝ) > 0
  let F : ℕ → E3 → ℝ := fun n x =>
    ((Z : ℝ) / √(‖x‖ ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2)) * ‖u x‖ ^ 2
  have hF_le : ∀ n : ℕ, ∫ x : E3, F n x ≤
      (1 / 2 : ℝ) * (∫ x : E3, ∑ a : Fin 3, ‖fderiv ℝ u x (EuclideanSpace.single a (1 : ℝ))‖ ^ 2) +
        2 * (Z : ℝ) ^ 2 * (∫ x : E3, ‖u x‖ ^ 2) := by
    intro n
    set ε : ℝ := 1 / ((n : ℝ) + 1)
    have hε : 0 < ε := by positivity
    have hhardy := hardy_3d_eps hu_diff hu_supp hε
    have hpt : ∀ x : E3, F n x ≤
        (1 / 8 : ℝ) * (‖u x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) + 2 * (Z : ℝ) ^ 2 * ‖u x‖ ^ 2 := by
      intro x
      set r : ℝ := √(‖x‖ ^ 2 + ε ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
      have hr_sq : r ^ 2 = ‖x‖ ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
      have ham : (Z : ℝ) / r ≤ 1 / (8 * r ^ 2) + 2 * (Z : ℝ) ^ 2 := by
        have hr_ne : r ≠ 0 := ne_of_gt hr_pos
        have hmul : 0 ≤ (1 - 4 * r * (Z : ℝ)) ^ 2 := sq_nonneg _
        rw [div_le_iff₀ hr_pos]
        have : (1 / (8 * r ^ 2) + 2 * (Z : ℝ) ^ 2) * r = 1 / (8 * r) + 2 * (Z : ℝ) ^ 2 * r := by
          field_simp [hr_ne]
        rw [this]
        have hmul2 := mul_nonneg hmul (by positivity : 0 ≤ 1 / (8 * r))
        have heq2 : (1 - 4 * r * (Z : ℝ)) ^ 2 * (1 / (8 * r)) =
            1 / (8 * r) + 2 * (Z : ℝ) ^ 2 * r - (Z : ℝ) := by
          field_simp [hr_ne]; ring
        linarith
      have hmul := mul_le_mul_of_nonneg_right ham (sq_nonneg ‖u x‖)
      have hF_eq : F n x = ((Z : ℝ) / r) * ‖u x‖ ^ 2 := rfl
      rw [hF_eq, ← hr_sq]
      linarith [show (1 / (8 * r ^ 2) + 2 * (Z : ℝ) ^ 2) * ‖u x‖ ^ 2 =
        (1 / 8 : ℝ) * (‖u x‖ ^ 2 / r ^ 2) + 2 * (Z : ℝ) ^ 2 * ‖u x‖ ^ 2 by ring]
    have hF_int : Integrable (F n) volume := by
      have hcont : Continuous (F n) := by
        dsimp only [F]
        fun_prop (disch := intro x; exact ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
      have hsupp : HasCompactSupport (F n) := by
        refine HasCompactSupport.of_support_subset_isCompact hu_supp.isCompact fun x hx => ?_
        exact subset_tsupport u (fun h0 => hx (by simp [F, h0]))
      exact hcont.integrable_of_hasCompactSupport hsupp
    have h1_int : Integrable (fun x : E3 => ‖u x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) volume := by
      have hcont : Continuous (fun x : E3 => ‖u x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) := by
        fun_prop (disch := intro x; positivity)
      have hsupp : HasCompactSupport (fun x : E3 => ‖u x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) := by
        refine HasCompactSupport.of_support_subset_isCompact hu_supp.isCompact fun x hx => ?_
        exact subset_tsupport u (fun h0 => hx (by simp [h0]))
      exact hcont.integrable_of_hasCompactSupport hsupp
    have hadd_int : Integrable (fun x : E3 =>
        (1 / 8 : ℝ) * (‖u x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) + 2 * (Z : ℝ) ^ 2 * ‖u x‖ ^ 2) volume :=
      (h1_int.const_mul (1 / 8)).add (hg_int.const_mul (2 * (Z : ℝ) ^ 2))
    have hmono := MeasureTheory.integral_mono hF_int hadd_int hpt
    rw [MeasureTheory.integral_add (h1_int.const_mul (1 / 8)) (hg_int.const_mul (2 * (Z : ℝ) ^ 2)),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hmono
    have hg_eq : (∫ x : E3, g x) = ∫ x : E3, ‖u x‖ ^ 2 := rfl
    rw [hg_eq] at hmono
    calc ∫ x : E3, F n x
        ≤ (1 / 8 : ℝ) * (∫ x : E3, ‖u x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) +
            2 * (Z : ℝ) ^ 2 * ∫ x : E3, ‖u x‖ ^ 2 := hmono
      _ ≤ (1 / 8 : ℝ) * (4 * ∫ x : E3, ∑ a : Fin 3,
            ‖fderiv ℝ u x (EuclideanSpace.single a (1 : ℝ))‖ ^ 2) +
            2 * (Z : ℝ) ^ 2 * ∫ x : E3, ‖u x‖ ^ 2 := by
          gcongr
      _ = (1 / 2 : ℝ) * (∫ x : E3, ∑ a : Fin 3,
            ‖fderiv ℝ u x (EuclideanSpace.single a (1 : ℝ))‖ ^ 2) +
            2 * (Z : ℝ) ^ 2 * (∫ x : E3, ‖u x‖ ^ 2) := by ring
  -- Dominated convergence as n → ∞
  have htend : Filter.Tendsto (fun n : ℕ => ∫ x : E3, F n x) Filter.atTop
      (nhds (∫ x : E3, ((Z : ℝ) / dist x 0) * ‖u x‖ ^ 2)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun x : E3 => ((Z : ℝ) / dist x 0) * ‖u x‖ ^ 2) ?_ hdom ?_ ?_
    · intro n
      have hcont : Continuous (F n) := by
        dsimp only [F]
        fun_prop (disch := intro x; exact ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
      exact hcont.aestronglyMeasurable
    · intro n
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E3))] with x hx
      have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), dist_zero_right]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply div_le_div_of_nonneg_left (by positivity) hx0
      calc ‖x‖ = √(‖x‖ ^ 2) := (Real.sqrt_sq (le_of_lt hx0)).symm
        _ ≤ √(‖x‖ ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg (1 / ((n : ℝ) + 1))])
    · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E3))] with x hx
      have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
      dsimp only [F]
      rw [dist_zero_right]
      have h1 : Filter.Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) ^ 2) Filter.atTop (nhds 0) := by
        have h0 : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using h0.pow 2
      have h2 : Filter.Tendsto (fun n : ℕ => √(‖x‖ ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2))
          Filter.atTop (nhds ‖x‖) := by
        have := (h1.const_add (‖x‖ ^ 2)).sqrt
        simpa [Real.sqrt_sq (le_of_lt hx0)] using this
      exact (tendsto_const_nhds.div h2 (ne_of_gt hx0)).mul_const _
  have hlim : ∫ x : E3, ((Z : ℝ) / dist x 0) * ‖u x‖ ^ 2 ≤
      (1 / 2 : ℝ) * (∫ x : E3, ∑ a : Fin 3, ‖fderiv ℝ u x (EuclideanSpace.single a (1 : ℝ))‖ ^ 2) +
        2 * (Z : ℝ) ^ 2 * (∫ x : E3, ‖u x‖ ^ 2) :=
    le_of_tendsto htend (Filter.Eventually.of_forall hF_le)
  linarith only [hlim]

/-! ### Part 3: Linking `atomEnergy 1 Z` to single-electron slices -/

private lemma bddBelow_atomEnergy1 (Z : ℕ) :
    BddBelow {e | ∃ φ : (Fin 1 → Fin 2) → (Fin 1 → E3) → ℂ, Admissible φ ∧ normSq φ ≠ 0 ∧
      e = (kinetic φ + potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) φ) / normSq φ} := by
  refine ⟨-2 * (Z : ℝ) ^ 2, ?_⟩
  rintro e ⟨φ, hφ_adm, hφ_nz, rfl⟩
  let e1 := MeasurableEquiv.funUnique (Fin 1) E3
  have hmp1 : MeasurePreserving e1 volume volume := MeasureTheory.volume_preserving_funUnique (Fin 1) E3
  have hnorm_pos : 0 < normSq φ := by
    have hnn : 0 ≤ normSq φ := Finset.sum_nonneg fun s _ =>
      MeasureTheory.integral_nonneg fun _ => sq_nonneg _
    exact lt_of_le_of_ne hnn (Ne.symm hφ_nz)
  rw [le_div_iff₀ hnorm_pos]
  -- Prove termwise for each spin s : Fin 1 → Fin 2
  have hspin : ∀ s : Fin 1 → Fin 2,
      -2 * (Z : ℝ) ^ 2 * (∫ x : Fin 1 → E3, ‖φ s x‖ ^ 2) ≤
        (∫ x : Fin 1 → E3, (1 / 2 : ℝ) * ∑ i : Fin 1, ∑ a : Fin 3,
            ‖fderiv ℝ (φ s) x (Pi.single i (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2) +
          (∫ x : Fin 1 → E3, coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖φ s x‖ ^ 2) := by
    intro s
    let u : E3 → ℂ := fun y => φ s (fun _ => y)
    let hlin : E3 ≃L[ℝ] (Fin 1 → E3) := (ContinuousLinearEquiv.funUnique (Fin 1) ℝ E3).symm
    have hu_cd : ContDiff ℝ 1 u := (hφ_adm.1 s).1.comp hlin.contDiff
    have hu_supp : HasCompactSupport u :=
      (hφ_adm.1 s).2.comp_homeomorph hlin.toHomeomorph
    have hlb := hydrogen_lower_bound hu_cd hu_supp Z
    have hnorm_eq : ∫ x : Fin 1 → E3, ‖φ s x‖ ^ 2 = ∫ y : E3, ‖u y‖ ^ 2 := by
      have := hmp1.integral_comp' (g := fun y : E3 => ‖u y‖ ^ 2)
      simpa [e1, u, Function.comp_def, show ∀ x : Fin 1 → E3, (fun _ : Fin 1 => x 0) = x from
        fun x => by ext i; fin_cases i; rfl] using this
    have hkin_eq :
        ∫ x : Fin 1 → E3, (1 / 2 : ℝ) * ∑ i : Fin 1, ∑ a : Fin 3,
            ‖fderiv ℝ (φ s) x (Pi.single i (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2 =
        (1 / 2 : ℝ) * ∫ y : E3, ∑ a : Fin 3, ‖fderiv ℝ u y (EuclideanSpace.single a (1 : ℝ))‖ ^ 2 := by
      rw [MeasureTheory.integral_const_mul]
      congr 1
      have hfd : ∀ y : E3, ∀ a : Fin 3,
          fderiv ℝ u y (EuclideanSpace.single a (1 : ℝ)) =
          fderiv ℝ (φ s) (fun _ => y) (Pi.single 0 (EuclideanSpace.single a (1 : ℝ))) := by
        intro y a
        have hcomp : HasFDerivAt u ((fderiv ℝ (φ s) (hlin y)).comp hlin.toContinuousLinearMap) y :=
          (((hφ_adm.1 s).1.differentiable (by norm_num)) (hlin y)).hasFDerivAt.comp y hlin.hasFDerivAt
        rw [hcomp.fderiv]
        simp only [ContinuousLinearMap.comp_apply]
        congr 1
        ext i; fin_cases i; simp [hlin]
      have := hmp1.integral_comp' (g := fun y : E3 => ∑ a : Fin 3,
          ‖fderiv ℝ u y (EuclideanSpace.single a (1 : ℝ))‖ ^ 2)
      rw [← this]
      congr 1; funext x
      simp only [Fin.sum_univ_one, Function.comp_apply, e1, MeasurableEquiv.funUnique_apply,
        Fin.default_eq_zero]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hfd]
      have hx : (fun _ : Fin 1 => x 0) = x := by ext i; fin_cases i; rfl
      rw [hx]
    have hpot_eq :
        ∫ x : Fin 1 → E3, coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖φ s x‖ ^ 2 =
        -(∫ y : E3, ((Z : ℝ) / dist y 0) * ‖u y‖ ^ 2) := by
      rw [← MeasureTheory.integral_neg]
      have := hmp1.integral_comp' (g := fun y : E3 => -(((Z : ℝ) / dist y 0) * ‖u y‖ ^ 2))
      rw [← this]
      congr 1; funext x
      simp only [coulomb, Fin.sum_univ_one, lt_self_iff_false, ↓reduceIte, add_zero,
        Function.comp_apply, e1, MeasurableEquiv.funUnique_apply, Fin.default_eq_zero, u]
      have hx : (fun _ : Fin 1 => x 0) = x := by ext i; fin_cases i; rfl
      rw [hx]; ring
    rw [hnorm_eq, hkin_eq, hpot_eq, ← sub_eq_add_neg]
    exact hlb
  have htot := Finset.sum_le_sum (fun s (_ : s ∈ Finset.univ) => hspin s)
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at htot
  exact htot

private lemma one_electron_slice_le
    {u : E3 → ℂ} (hu_diff : ContDiff ℝ 1 u) (hu_supp : HasCompactSupport u) (Z : ℕ) :
    atomEnergy 1 Z * (∫ y : E3, ‖u y‖ ^ 2) ≤
      (1 / 2 : ℝ) * (∫ y : E3, ∑ a : Fin 3, ‖fderiv ℝ u y (EuclideanSpace.single a (1 : ℝ))‖ ^ 2) -
        (∫ y : E3, ((Z : ℝ) / dist y 0) * ‖u y‖ ^ 2) := by
  let e1 := MeasurableEquiv.funUnique (Fin 1) E3
  have hmp1 : MeasurePreserving e1 volume volume := MeasureTheory.volume_preserving_funUnique (Fin 1) E3
  let φ : (Fin 1 → Fin 2) → (Fin 1 → E3) → ℂ := fun s x => if s 0 = 0 then u (x 0) else 0
  let hlin : (Fin 1 → E3) ≃L[ℝ] E3 := ContinuousLinearEquiv.funUnique (Fin 1) ℝ E3
  have hφ_adm : Admissible φ := by
    refine ⟨fun s => ?_, fun σ s x => ?_⟩
    · dsimp only [φ]
      split_ifs
      · exact ⟨hu_diff.comp hlin.contDiff, hu_supp.comp_homeomorph hlin.toHomeomorph⟩
      · exact ⟨contDiff_const, HasCompactSupport.zero⟩
    · have hσ : σ = 1 := Subsingleton.elim _ _
      subst hσ; simp
  have hnorm_eq : normSq φ = ∫ y : E3, ‖u y‖ ^ 2 := by
    unfold normSq
    have hsum : ∀ s : Fin 1 → Fin 2, (∫ x : Fin 1 → E3, ‖φ s x‖ ^ 2) =
        if s 0 = 0 then ∫ y : E3, ‖u y‖ ^ 2 else 0 := by
      intro s
      dsimp only [φ]
      split_ifs
      · exact hmp1.integral_comp' (g := fun y : E3 => ‖u y‖ ^ 2)
      · simp
    simp_rw [hsum]
    have hcard : (Finset.univ.filter (fun s : Fin 1 → Fin 2 => s 0 = 0)).card = 1 := by decide
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hcard, one_smul]
  by_cases hnz : normSq φ = 0
  · -- u = 0 everywhere, so both sides are 0
    have hu0 : ∀ y : E3, u y = 0 := by
      have hint0 : ∫ y : E3, ‖u y‖ ^ 2 = 0 := hnorm_eq ▸ hnz
      have hcont : Continuous (fun y : E3 => ‖u y‖ ^ 2) := (hu_diff.continuous.norm).pow 2
      have hsupp : HasCompactSupport (fun y : E3 => ‖u y‖ ^ 2) := by
        refine HasCompactSupport.of_support_subset_isCompact hu_supp.isCompact fun x hx => ?_
        exact subset_tsupport u (fun h0 => hx (by simp [h0]))
      have hae : (fun y : E3 => ‖u y‖ ^ 2) =ᶠ[ae volume] 0 :=
        (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
          (hcont.integrable_of_hasCompactSupport hsupp)).mp hint0
      intro y
      by_contra hne
      have hpos : 0 < ‖u y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
      have hopen : IsOpen {z : E3 | 0 < ‖u z‖ ^ 2} := isOpen_lt continuous_const hcont
      have hmeas : 0 < volume {z : E3 | 0 < ‖u z‖ ^ 2} := hopen.measure_pos volume ⟨y, hpos⟩
      have hsub : {z : E3 | 0 < ‖u z‖ ^ 2} ⊆ {z : E3 | ¬ ‖u z‖ ^ 2 = 0} := fun z hz => ne_of_gt hz
      exact ne_of_gt hmeas (measure_mono_null hsub hae)
    have hufun : u = 0 := funext hu0
    subst hufun
    simp
  · have hpos : 0 < normSq φ := by
      have hnn : 0 ≤ normSq φ := Finset.sum_nonneg fun s _ =>
        MeasureTheory.integral_nonneg fun _ => sq_nonneg _
      exact lt_of_le_of_ne hnn (Ne.symm hnz)
    have hle : atomEnergy 1 Z ≤
        (kinetic φ + potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) φ) / normSq φ :=
      csInf_le (bddBelow_atomEnergy1 Z) ⟨φ, hφ_adm, hnz, rfl⟩
    rw [le_div_iff₀ hpos] at hle
    have hkin_eq : kinetic φ =
        (1 / 2 : ℝ) * ∫ y : E3, ∑ a : Fin 3, ‖fderiv ℝ u y (EuclideanSpace.single a (1 : ℝ))‖ ^ 2 := by
      unfold kinetic
      have hsum : ∀ s : Fin 1 → Fin 2,
          (∫ x : Fin 1 → E3, (1 / 2 : ℝ) * ∑ i : Fin 1, ∑ a : Fin 3,
            ‖fderiv ℝ (φ s) x (Pi.single i (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2) =
          if s 0 = 0 then
            (1 / 2 : ℝ) * ∫ y : E3, ∑ a : Fin 3, ‖fderiv ℝ u y (EuclideanSpace.single a (1 : ℝ))‖ ^ 2
          else 0 := by
        intro s
        dsimp only [φ]
        split_ifs
        · rw [MeasureTheory.integral_const_mul]
          congr 1
          have hfd : ∀ x : Fin 1 → E3, ∀ a : Fin 3,
              fderiv ℝ (fun x : Fin 1 → E3 => u (x 0)) x (Pi.single 0 (EuclideanSpace.single a (1 : ℝ))) =
              fderiv ℝ u (x 0) (EuclideanSpace.single a (1 : ℝ)) := by
            intro x a
            have hcomp : HasFDerivAt (fun x : Fin 1 → E3 => u (x 0))
                ((fderiv ℝ u (hlin x)).comp hlin.toContinuousLinearMap) x :=
              ((hu_diff.differentiable (by norm_num)) (hlin x)).hasFDerivAt.comp x hlin.hasFDerivAt
            rw [hcomp.fderiv]
            simp [hlin]
          have := hmp1.integral_comp' (g := fun y : E3 => ∑ a : Fin 3,
              ‖fderiv ℝ u y (EuclideanSpace.single a (1 : ℝ))‖ ^ 2)
          rw [← this]
          congr 1; funext x
          simp only [Fin.sum_univ_one, Function.comp_apply, e1, MeasurableEquiv.funUnique_apply,
            Fin.default_eq_zero]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hfd]
        · simp
      simp_rw [hsum]
      have hcard : (Finset.univ.filter (fun s : Fin 1 → Fin 2 => s 0 = 0)).card = 1 := by decide
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hcard, one_smul]
    have hpot_eq : potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) φ =
        -(∫ y : E3, ((Z : ℝ) / dist y 0) * ‖u y‖ ^ 2) := by
      unfold potential
      have hsum : ∀ s : Fin 1 → Fin 2,
          (∫ x : Fin 1 → E3, coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖φ s x‖ ^ 2) =
          if s 0 = 0 then -(∫ y : E3, ((Z : ℝ) / dist y 0) * ‖u y‖ ^ 2) else 0 := by
        intro s
        dsimp only [φ]
        split_ifs
        · rw [← MeasureTheory.integral_neg]
          have := hmp1.integral_comp' (g := fun y : E3 => -(((Z : ℝ) / dist y 0) * ‖u y‖ ^ 2))
          rw [← this]
          congr 1; funext x
          simp only [coulomb, Fin.sum_univ_one, lt_self_iff_false, ↓reduceIte, add_zero,
            Function.comp_apply, e1, MeasurableEquiv.funUnique_apply, Fin.default_eq_zero]
          ring
        · simp
      simp_rw [hsum]
      have hcard : (Finset.univ.filter (fun s : Fin 1 → Fin 2 => s 0 = 0)).card = 1 := by decide
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hcard, one_smul]
    rw [hnorm_eq, hkin_eq, hpot_eq, ← sub_eq_add_neg] at hle
    exact hle

/-! ### Part 4: Nonemptiness of the two-electron trial set & main theorem -/

private lemma exists_bump_complex :
    ∃ f : E3 → ℂ, ContDiff ℝ 1 f ∧ HasCompactSupport f ∧ 0 < ∫ y : E3, ‖f y‖ ^ 2 := by
  let b : ContDiffBump (0 : E3) := ⟨1, 2, by norm_num, by norm_num⟩
  let f : E3 → ℂ := fun y => (b y : ℂ)
  have hf_cd : ContDiff ℝ 1 f := Complex.ofRealCLM.contDiff.comp (b.contDiff (n := 1))
  have hf_supp : HasCompactSupport f := HasCompactSupport.comp_left b.hasCompactSupport Complex.ofReal_zero
  have hf_int_pos : 0 < ∫ y : E3, ‖f y‖ ^ 2 := by
    have hcont : Continuous (fun y : E3 => ‖f y‖ ^ 2) := (hf_cd.continuous.norm).pow 2
    have hsupp : HasCompactSupport (fun y : E3 => ‖f y‖ ^ 2) := by
      refine HasCompactSupport.of_support_subset_isCompact hf_supp.isCompact fun x hx => ?_
      exact subset_tsupport f (fun h0 => hx (by simp [h0]))
    have hge : ∀ y : E3, Set.indicator (Metric.closedBall (0 : E3) 1) (fun _ => (1 : ℝ)) y ≤ ‖f y‖ ^ 2 := by
      intro y
      by_cases hy : y ∈ Metric.closedBall (0 : E3) 1
      · rw [Set.indicator_of_mem hy]
        have hby : b y = 1 := b.one_of_mem_closedBall hy
        simp [f, hby]
      · rw [Set.indicator_of_notMem hy]
        exact sq_nonneg _
    have hind_int : Integrable (Set.indicator (Metric.closedBall (0 : E3) 1) (fun _ : E3 => (1 : ℝ))) volume :=
      (integrableOn_const (by exact measure_closedBall_lt_top.ne)).integrable_indicator measurableSet_closedBall
    have hmono := MeasureTheory.integral_mono hind_int (hcont.integrable_of_hasCompactSupport hsupp) hge
    rw [MeasureTheory.integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul,
      mul_one, Measure.real_def] at hmono
    have hvol_pos : 0 < (volume (Metric.closedBall (0 : E3) 1)).toReal := by
      refine ENNReal.toReal_pos ?_ measure_closedBall_lt_top.ne
      exact (Measure.measure_pos_of_nonempty_interior _ ⟨0, by
        rw [interior_closedBall (0 : E3) (by norm_num)]
        exact Metric.mem_ball_self (by norm_num)⟩).ne'
    linarith
  exact ⟨f, hf_cd, hf_supp, hf_int_pos⟩

private lemma exists_admissible_two :
    ∃ ψ : (Fin 2 → Fin 2) → (Fin 2 → E3) → ℂ, Admissible ψ ∧ normSq ψ ≠ 0 := by
  obtain ⟨f, hf_cd, hf_supp, hf_int_pos⟩ := exists_bump_complex
  let spinSign : (Fin 2 → Fin 2) → ℂ := fun s =>
    if s 0 = 0 ∧ s 1 = 1 then 1 else if s 0 = 1 ∧ s 1 = 0 then -1 else 0
  let ψ : (Fin 2 → Fin 2) → (Fin 2 → E3) → ℂ := fun s x => spinSign s * f (x 0) * f (x 1)
  refine ⟨ψ, ?_, ?_⟩
  · refine ⟨fun s => ?_, fun σ s x => ?_⟩
    · refine ⟨(contDiff_const.mul (hf_cd.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => E3) (0 : Fin 2)).contDiff)).mul
        (hf_cd.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => E3) (1 : Fin 2)).contDiff), ?_⟩
      obtain ⟨R, hR⟩ := (hf_supp.isBounded).subset_closedBall 0
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : Fin 2 → E3) R) fun x hx => ?_
      have hx0 : f (x 0) ≠ 0 := fun h0 => hx (by simp [ψ, h0])
      have hx1 : f (x 1) ≠ 0 := fun h0 => hx (by simp [ψ, h0])
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by
        have h0 := hR (subset_tsupport f hx0)
        rw [Metric.mem_closedBall, dist_zero_right] at h0
        exact le_trans (norm_nonneg _) h0)]
      intro i
      fin_cases i
      · simpa [Metric.mem_closedBall, dist_zero_right] using hR (subset_tsupport f hx0)
      · simpa [Metric.mem_closedBall, dist_zero_right] using hR (subset_tsupport f hx1)
    · have hfin2 : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k => by fin_cases k <;> simp
      have hσ : σ = 1 ∨ σ = Equiv.swap 0 1 := by
        rcases hfin2 (σ 0) with h0 | h0
        · left; ext i; fin_cases i
          · exact congrArg Fin.val h0
          · rcases hfin2 (σ 1) with h1 | h1
            · exact absurd (σ.injective (h1.trans h0.symm)) (by decide)
            · exact congrArg Fin.val h1
        · right; ext i; fin_cases i
          · exact congrArg Fin.val h0
          · rcases hfin2 (σ 1) with h1 | h1
            · exact congrArg Fin.val h1
            · exact absurd (σ.injective (h1.trans h0.symm)) (by decide)
      rcases hσ with rfl | rfl
      · simp
      · simp only [Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1), Units.val_neg,
          Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul, ψ, spinSign,
          Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
        rcases hfin2 (s 0) with h0 | h0 <;> rcases hfin2 (s 1) with h1 | h1 <;>
          simp [h0, h1] <;> ring
  · -- normSq ψ > 0
    have hpos : 0 < normSq ψ := by
      unfold normSq
      let s0 : Fin 2 → Fin 2 := ![0, 1]
      have hterm : 0 < ∫ x : Fin 2 → E3, ‖ψ s0 x‖ ^ 2 := by
        let e2 := MeasurableEquiv.finTwoArrow (α := E3)
        have hmp2 : MeasurePreserving e2 volume volume := MeasureTheory.volume_preserving_finTwoArrow E3
        have heq : ∫ x : Fin 2 → E3, ‖ψ s0 x‖ ^ 2 =
            ∫ p : E3 × E3, ‖f p.1‖ ^ 2 * ‖f p.2‖ ^ 2 := by
          have := hmp2.integral_comp' (g := fun p : E3 × E3 => ‖f p.1‖ ^ 2 * ‖f p.2‖ ^ 2)
          rw [← this]
          congr 1; funext x
          simp only [ψ, spinSign, s0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            and_self, ↓reduceIte, one_mul, norm_mul, mul_pow, Function.comp_apply, e2,
            MeasurableEquiv.finTwoArrow_apply]
        rw [heq, Measure.volume_eq_prod,
          MeasureTheory.integral_prod_mul (fun x : E3 => ‖f x‖ ^ 2) (fun y : E3 => ‖f y‖ ^ 2)]
        exact mul_pos hf_int_pos hf_int_pos
      exact Finset.sum_pos' (fun s _ => MeasureTheory.integral_nonneg fun _ => sq_nonneg _)
        ⟨s0, Finset.mem_univ _, hterm⟩
    exact ne_of_gt hpos

private lemma two_electron_energy_ge (Z : ℕ)
    (ψ : (Fin 2 → Fin 2) → (Fin 2 → E3) → ℂ) (hψ_adm : Admissible ψ) :
    2 * atomEnergy 1 Z * normSq ψ ≤
      kinetic ψ + potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) ψ := by
  let e2 := MeasurableEquiv.finTwoArrow (α := E3)
  have hmp2 : MeasurePreserving e2 volume volume := MeasureTheory.volume_preserving_finTwoArrow E3
  have hspin : ∀ s : Fin 2 → Fin 2,
      2 * atomEnergy 1 Z * (∫ x : Fin 2 → E3, ‖ψ s x‖ ^ 2) ≤
        (∫ x : Fin 2 → E3, (1 / 2 : ℝ) * ∑ i : Fin 2, ∑ a : Fin 3,
            ‖fderiv ℝ (ψ s) x (Pi.single i (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2) +
          (∫ x : Fin 2 → E3, coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖ψ s x‖ ^ 2) := by
    intro s
    have hg_cont : Continuous (fun x : Fin 2 → E3 => ‖ψ s x‖ ^ 2) :=
      ((hψ_adm.1 s).1.continuous.norm).pow 2
    have hg_supp : HasCompactSupport (fun x : Fin 2 → E3 => ‖ψ s x‖ ^ 2) := by
      refine HasCompactSupport.of_support_subset_isCompact (hψ_adm.1 s).2.isCompact fun x hx => ?_
      exact subset_tsupport (ψ s) (fun h0 => hx (by simp [h0]))
    obtain ⟨hint0, hint1, hint01⟩ := integrable_two_electron_inv_dist hg_cont hg_supp
    have hcoul : ∀ x : Fin 2 → E3,
        coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖ψ s x‖ ^ 2 =
        -((Z : ℝ) * ((1 / dist (x 0) 0) * ‖ψ s x‖ ^ 2)) +
        -((Z : ℝ) * ((1 / dist (x 1) 0) * ‖ψ s x‖ ^ 2)) +
        (1 / dist (x 0) (x 1)) * ‖ψ s x‖ ^ 2 := by
      intro x
      simp only [coulomb, Fin.sum_univ_two, Fin.sum_univ_one, lt_self_iff_false, ↓reduceIte,
        zero_lt_one, show ¬((1 : Fin 2) < 0) by decide, add_zero, zero_add]
      ring
    simp_rw [hcoul]
    have hp0_int : Integrable (fun x : Fin 2 → E3 => -((Z : ℝ) * ((1 / dist (x 0) 0) * ‖ψ s x‖ ^ 2))) volume :=
      (hint0.const_mul (Z : ℝ)).neg
    have hp1_int : Integrable (fun x : Fin 2 → E3 => -((Z : ℝ) * ((1 / dist (x 1) 0) * ‖ψ s x‖ ^ 2))) volume :=
      (hint1.const_mul (Z : ℝ)).neg
    have hp01_int : Integrable (fun x : Fin 2 → E3 =>
        -((Z : ℝ) * ((1 / dist (x 0) 0) * ‖ψ s x‖ ^ 2)) +
        -((Z : ℝ) * ((1 / dist (x 1) 0) * ‖ψ s x‖ ^ 2))) volume :=
      hp0_int.add hp1_int
    rw [MeasureTheory.integral_add hp01_int hint01,
      MeasureTheory.integral_add hp0_int hp1_int]
    have hrep_nn : 0 ≤ ∫ x : Fin 2 → E3, (1 / dist (x 0) (x 1)) * ‖ψ s x‖ ^ 2 :=
      MeasureTheory.integral_nonneg fun x => mul_nonneg (one_div_nonneg.mpr dist_nonneg) (sq_nonneg _)
    -- Split kinetic into i = 0 and i = 1
    have hkin_int : ∀ i : Fin 2, Integrable (fun x : Fin 2 → E3 =>
        (1 / 2 : ℝ) * ∑ a : Fin 3,
          ‖fderiv ℝ (ψ s) x (Pi.single i (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2) volume := by
      intro i
      have hcont : Continuous (fun x : Fin 2 → E3 =>
          (1 / 2 : ℝ) * ∑ a : Fin 3,
            ‖fderiv ℝ (ψ s) x (Pi.single i (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2) :=
        continuous_const.mul (continuous_finset_sum _ fun a _ =>
          (((hψ_adm.1 s).1.continuous_fderiv (by norm_num)).clm_apply continuous_const).norm.pow 2)
      have hsupp : HasCompactSupport (fun x : Fin 2 → E3 =>
          (1 / 2 : ℝ) * ∑ a : Fin 3,
            ‖fderiv ℝ (ψ s) x (Pi.single i (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2) := by
        refine HasCompactSupport.of_support_subset_isCompact (hψ_adm.1 s).2.isCompact fun x hx => ?_
        by_contra hnot
        have hev : ψ s =ᶠ[nhds x] 0 := by
          filter_upwards [(isClosed_tsupport (ψ s)).isOpen_compl.mem_nhds hnot] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        have hfd : fderiv ℝ (ψ s) x = 0 := by rw [hev.fderiv_eq]; simp
        exact hx (by simp [hfd])
      exact hcont.integrable_of_hasCompactSupport hsupp
    have hkin_split :
        (∫ x : Fin 2 → E3, (1 / 2 : ℝ) * ∑ i : Fin 2, ∑ a : Fin 3,
            ‖fderiv ℝ (ψ s) x (Pi.single i (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2) =
        (∫ x : Fin 2 → E3, (1 / 2 : ℝ) * ∑ a : Fin 3,
            ‖fderiv ℝ (ψ s) x (Pi.single 0 (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2) +
        (∫ x : Fin 2 → E3, (1 / 2 : ℝ) * ∑ a : Fin 3,
            ‖fderiv ℝ (ψ s) x (Pi.single 1 (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2) := by
      rw [← MeasureTheory.integral_add (hkin_int 0) (hkin_int 1)]
      congr 1; funext x; rw [Fin.sum_univ_two, mul_add]
    rw [hkin_split]
    -- Helper: bound each coordinate slice via Fubini + one_electron_slice_le
    have hslice0 : atomEnergy 1 Z * (∫ x : Fin 2 → E3, ‖ψ s x‖ ^ 2) ≤
        (∫ x : Fin 2 → E3, (1 / 2 : ℝ) * ∑ a : Fin 3,
            ‖fderiv ℝ (ψ s) x (Pi.single 0 (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2) +
        (∫ x : Fin 2 → E3, -((Z : ℝ) * ((1 / dist (x 0) 0) * ‖ψ s x‖ ^ 2))) := by
      let F0 : E3 × E3 → ℝ := fun p =>
        (1 / 2 : ℝ) * ∑ a : Fin 3,
          ‖fderiv ℝ (ψ s) ![p.1, p.2] (Pi.single 0 (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2 -
        ((Z : ℝ) / dist p.1 0) * ‖ψ s ![p.1, p.2]‖ ^ 2
      have hF0_eq : ∀ x : Fin 2 → E3, F0 (e2 x) =
          ((1 / 2 : ℝ) * ∑ a : Fin 3,
            ‖fderiv ℝ (ψ s) x (Pi.single 0 (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2) +
          (-((Z : ℝ) * ((1 / dist (x 0) 0) * ‖ψ s x‖ ^ 2))) := by
        intro x
        have hx : ![x 0, x 1] = x := by ext i; fin_cases i <;> rfl
        simp only [F0, e2, MeasurableEquiv.finTwoArrow_apply, hx]
        ring
      have hF0_int : Integrable F0 (volume.prod volume) := by
        have hsum : Integrable (fun x : Fin 2 → E3 => F0 (e2 x)) volume := by
          simp_rw [hF0_eq]; exact (hkin_int 0).add hp0_int
        exact (hmp2.integrable_comp_emb e2.measurableEmbedding).mp hsum
      have hG_int : Integrable (fun p : E3 × E3 => ‖ψ s ![p.1, p.2]‖ ^ 2) (volume.prod volume) := by
        have h1 : Integrable (fun x : Fin 2 → E3 => ‖ψ s ![x 0, x 1]‖ ^ 2) volume := by
          have : (fun x : Fin 2 → E3 => ‖ψ s ![x 0, x 1]‖ ^ 2) = fun x => ‖ψ s x‖ ^ 2 := by
            funext x; rw [show ![x 0, x 1] = x by ext i; fin_cases i <;> rfl]
          rw [this]; exact hg_cont.integrable_of_hasCompactSupport hg_supp
        exact (hmp2.integrable_comp_emb e2.measurableEmbedding).mp h1
      rw [← MeasureTheory.integral_add (hkin_int 0) hp0_int]
      have hL : ∫ x : Fin 2 → E3, ‖ψ s x‖ ^ 2 = ∫ y : E3, ∫ x0 : E3, ‖ψ s ![x0, y]‖ ^ 2 := by
        have h1 := hmp2.integral_comp' (g := fun p : E3 × E3 => ‖ψ s ![p.1, p.2]‖ ^ 2)
        rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_symm _ hG_int] at h1
        rw [← h1]
        congr 1; funext x
        simp only [Function.comp_apply, e2, MeasurableEquiv.finTwoArrow_apply]
        rw [show ![x 0, x 1] = x by ext i; fin_cases i <;> rfl]
      have hR : (∫ x : Fin 2 → E3, ((1 / 2 : ℝ) * ∑ a : Fin 3,
            ‖fderiv ℝ (ψ s) x (Pi.single 0 (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2) +
            (-((Z : ℝ) * ((1 / dist (x 0) 0) * ‖ψ s x‖ ^ 2)))) =
          ∫ y : E3, ∫ x0 : E3, F0 (x0, y) := by
        have h1 := hmp2.integral_comp' (g := F0)
        rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_symm _ hF0_int] at h1
        rw [← h1]
        congr 1; funext x; exact (hF0_eq x).symm
      rw [hL, hR, ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_mono
        (hG_int.integral_prod_right.const_mul (atomEnergy 1 Z))
        hF0_int.integral_prod_right fun y => ?_
      -- Apply one_electron_slice_le to u(x0) = ψ s ![x0, y]
      let emb : E3 → Fin 2 → E3 := fun x0 => ![x0, y]
      have hemb_cd : ContDiff ℝ 1 emb := by
        refine contDiff_pi.mpr fun i => ?_
        fin_cases i
        · exact contDiff_id
        · exact contDiff_const
      let u : E3 → ℂ := fun x0 => ψ s ![x0, y]
      have hu_cd : ContDiff ℝ 1 u := (hψ_adm.1 s).1.comp hemb_cd
      have hu_supp : HasCompactSupport u := by
        obtain ⟨R, hR⟩ := ((hψ_adm.1 s).2.isBounded).subset_closedBall 0
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) R) fun x0 hx0 => ?_
        have hmem := hR (subset_tsupport (ψ s) hx0)
        rw [Metric.mem_closedBall, dist_zero_right] at hmem ⊢
        exact le_trans (norm_le_pi_norm (![x0, y]) 0) hmem
      have hfd : ∀ x0 : E3, ∀ a : Fin 3,
          fderiv ℝ u x0 (EuclideanSpace.single a (1 : ℝ)) =
          fderiv ℝ (ψ s) ![x0, y] (Pi.single 0 (EuclideanSpace.single a (1 : ℝ))) := by
        intro x0 a
        have hemb_d : HasFDerivAt emb (ContinuousLinearMap.single ℝ (fun _ : Fin 2 => E3) 0) x0 := by
          have heq : emb = fun x0 : E3 => ![0, y] + ContinuousLinearMap.single ℝ (fun _ : Fin 2 => E3) 0 x0 := by
            funext x0; ext i; fin_cases i <;> simp [emb]
          rw [heq]
          have h := (hasFDerivAt_const (![0, y] : Fin 2 → E3) x0).add
            (ContinuousLinearMap.single ℝ (fun _ : Fin 2 => E3) 0).hasFDerivAt
          rwa [zero_add] at h
        have hcomp : HasFDerivAt u ((fderiv ℝ (ψ s) (emb x0)).comp
            (ContinuousLinearMap.single ℝ (fun _ : Fin 2 => E3) 0)) x0 :=
          (((hψ_adm.1 s).1.differentiable (by norm_num)) (emb x0)).hasFDerivAt.comp x0 hemb_d
        rw [hcomp.fderiv]
        simp [emb]
      have hslice := one_electron_slice_le hu_cd hu_supp Z
      have hkin_u_int : Integrable (fun x0 : E3 => (1 / 2 : ℝ) * ∑ a : Fin 3,
          ‖fderiv ℝ u x0 (EuclideanSpace.single a (1 : ℝ))‖ ^ 2) volume := by
        have hcont : Continuous (fun x0 : E3 => (1 / 2 : ℝ) * ∑ a : Fin 3,
            ‖fderiv ℝ u x0 (EuclideanSpace.single a (1 : ℝ))‖ ^ 2) :=
          continuous_const.mul (continuous_finset_sum _ fun a _ =>
            (((hu_cd.continuous_fderiv (by norm_num)).clm_apply continuous_const).norm).pow 2)
        have hsupp : HasCompactSupport (fun x0 : E3 => (1 / 2 : ℝ) * ∑ a : Fin 3,
            ‖fderiv ℝ u x0 (EuclideanSpace.single a (1 : ℝ))‖ ^ 2) := by
          refine HasCompactSupport.of_support_subset_isCompact hu_supp.isCompact fun x0 hx0 => ?_
          by_contra hnot
          have hev : u =ᶠ[nhds x0] 0 := by
            filter_upwards [(isClosed_tsupport u).isOpen_compl.mem_nhds hnot] with z hz
            exact image_eq_zero_of_notMem_tsupport hz
          have hfd0 : fderiv ℝ u x0 = 0 := by rw [hev.fderiv_eq]; simp
          exact hx0 (by simp [hfd0])
        exact hcont.integrable_of_hasCompactSupport hsupp
      have hpot_u_int : Integrable (fun x0 : E3 => ((Z : ℝ) / dist x0 0) * ‖u x0‖ ^ 2) volume := by
        have hc : Continuous (fun x0 : E3 => ‖u x0‖ ^ 2) := (hu_cd.continuous.norm).pow 2
        have hs : HasCompactSupport (fun x0 : E3 => ‖u x0‖ ^ 2) := by
          refine HasCompactSupport.of_support_subset_isCompact hu_supp.isCompact fun x0 hx0 => ?_
          exact subset_tsupport u (fun h0 => hx0 (by simp [h0]))
        have h1 := (integrable_inv_dist_mul_of_compactSupport hc hs 0).const_mul (Z : ℝ)
        convert h1 using 1; funext x0; ring
      have hF0_y : ∫ x0 : E3, F0 (x0, y) =
          (1 / 2 : ℝ) * (∫ x0 : E3, ∑ a : Fin 3, ‖fderiv ℝ u x0 (EuclideanSpace.single a (1 : ℝ))‖ ^ 2) -
            (∫ x0 : E3, ((Z : ℝ) / dist x0 0) * ‖u x0‖ ^ 2) := by
        rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_sub hkin_u_int hpot_u_int]
        congr 1; funext x0
        dsimp only [F0, u]
        congr 1; congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hfd]
      rw [hF0_y]
      exact hslice
    have hslice1 : atomEnergy 1 Z * (∫ x : Fin 2 → E3, ‖ψ s x‖ ^ 2) ≤
        (∫ x : Fin 2 → E3, (1 / 2 : ℝ) * ∑ a : Fin 3,
            ‖fderiv ℝ (ψ s) x (Pi.single 1 (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2) +
        (∫ x : Fin 2 → E3, -((Z : ℝ) * ((1 / dist (x 1) 0) * ‖ψ s x‖ ^ 2))) := by
      let F1 : E3 × E3 → ℝ := fun p =>
        (1 / 2 : ℝ) * ∑ a : Fin 3,
          ‖fderiv ℝ (ψ s) ![p.1, p.2] (Pi.single 1 (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2 -
        ((Z : ℝ) / dist p.2 0) * ‖ψ s ![p.1, p.2]‖ ^ 2
      have hF1_eq : ∀ x : Fin 2 → E3, F1 (e2 x) =
          ((1 / 2 : ℝ) * ∑ a : Fin 3,
            ‖fderiv ℝ (ψ s) x (Pi.single 1 (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2) +
          (-((Z : ℝ) * ((1 / dist (x 1) 0) * ‖ψ s x‖ ^ 2))) := by
        intro x
        have hx : ![x 0, x 1] = x := by ext i; fin_cases i <;> rfl
        simp only [F1, e2, MeasurableEquiv.finTwoArrow_apply, hx]
        ring
      have hF1_int : Integrable F1 (volume.prod volume) := by
        have hsum : Integrable (fun x : Fin 2 → E3 => F1 (e2 x)) volume := by
          simp_rw [hF1_eq]; exact (hkin_int 1).add hp1_int
        exact (hmp2.integrable_comp_emb e2.measurableEmbedding).mp hsum
      have hG_int : Integrable (fun p : E3 × E3 => ‖ψ s ![p.1, p.2]‖ ^ 2) (volume.prod volume) := by
        have h1 : Integrable (fun x : Fin 2 → E3 => ‖ψ s ![x 0, x 1]‖ ^ 2) volume := by
          have : (fun x : Fin 2 → E3 => ‖ψ s ![x 0, x 1]‖ ^ 2) = fun x => ‖ψ s x‖ ^ 2 := by
            funext x; rw [show ![x 0, x 1] = x by ext i; fin_cases i <;> rfl]
          rw [this]; exact hg_cont.integrable_of_hasCompactSupport hg_supp
        exact (hmp2.integrable_comp_emb e2.measurableEmbedding).mp h1
      rw [← MeasureTheory.integral_add (hkin_int 1) hp1_int]
      have hL : ∫ x : Fin 2 → E3, ‖ψ s x‖ ^ 2 = ∫ x0 : E3, ∫ x1 : E3, ‖ψ s ![x0, x1]‖ ^ 2 := by
        have h1 := hmp2.integral_comp' (g := fun p : E3 × E3 => ‖ψ s ![p.1, p.2]‖ ^ 2)
        rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ hG_int] at h1
        rw [← h1]
        congr 1; funext x
        simp only [Function.comp_apply, e2, MeasurableEquiv.finTwoArrow_apply]
        rw [show ![x 0, x 1] = x by ext i; fin_cases i <;> rfl]
      have hR : (∫ x : Fin 2 → E3, ((1 / 2 : ℝ) * ∑ a : Fin 3,
            ‖fderiv ℝ (ψ s) x (Pi.single 1 (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2) +
            (-((Z : ℝ) * ((1 / dist (x 1) 0) * ‖ψ s x‖ ^ 2)))) =
          ∫ x0 : E3, ∫ x1 : E3, F1 (x0, x1) := by
        have h1 := hmp2.integral_comp' (g := F1)
        rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ hF1_int] at h1
        rw [← h1]
        congr 1; funext x; exact (hF1_eq x).symm
      rw [hL, hR, ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_mono
        (hG_int.integral_prod_left.const_mul (atomEnergy 1 Z))
        hF1_int.integral_prod_left fun x0 => ?_
      let emb : E3 → Fin 2 → E3 := fun x1 => ![x0, x1]
      have hemb_cd : ContDiff ℝ 1 emb := by
        refine contDiff_pi.mpr fun i => ?_
        fin_cases i
        · exact contDiff_const
        · exact contDiff_id
      let u : E3 → ℂ := fun x1 => ψ s ![x0, x1]
      have hu_cd : ContDiff ℝ 1 u := (hψ_adm.1 s).1.comp hemb_cd
      have hu_supp : HasCompactSupport u := by
        obtain ⟨R, hR⟩ := ((hψ_adm.1 s).2.isBounded).subset_closedBall 0
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) R) fun x1 hx1 => ?_
        have hmem := hR (subset_tsupport (ψ s) hx1)
        rw [Metric.mem_closedBall, dist_zero_right] at hmem ⊢
        exact le_trans (norm_le_pi_norm (![x0, x1]) 1) hmem
      have hfd : ∀ x1 : E3, ∀ a : Fin 3,
          fderiv ℝ u x1 (EuclideanSpace.single a (1 : ℝ)) =
          fderiv ℝ (ψ s) ![x0, x1] (Pi.single 1 (EuclideanSpace.single a (1 : ℝ))) := by
        intro x1 a
        have hemb_d : HasFDerivAt emb (ContinuousLinearMap.single ℝ (fun _ : Fin 2 => E3) 1) x1 := by
          have heq : emb = fun x1 : E3 => ![x0, 0] + ContinuousLinearMap.single ℝ (fun _ : Fin 2 => E3) 1 x1 := by
            funext x1; ext i; fin_cases i <;> simp [emb]
          rw [heq]
          have h := (hasFDerivAt_const (![x0, 0] : Fin 2 → E3) x1).add
            (ContinuousLinearMap.single ℝ (fun _ : Fin 2 => E3) 1).hasFDerivAt
          rwa [zero_add] at h
        have hcomp : HasFDerivAt u ((fderiv ℝ (ψ s) (emb x1)).comp
            (ContinuousLinearMap.single ℝ (fun _ : Fin 2 => E3) 1)) x1 :=
          (((hψ_adm.1 s).1.differentiable (by norm_num)) (emb x1)).hasFDerivAt.comp x1 hemb_d
        rw [hcomp.fderiv]
        simp [emb]
      have hslice := one_electron_slice_le hu_cd hu_supp Z
      have hkin_u_int : Integrable (fun x1 : E3 => (1 / 2 : ℝ) * ∑ a : Fin 3,
          ‖fderiv ℝ u x1 (EuclideanSpace.single a (1 : ℝ))‖ ^ 2) volume := by
        have hcont : Continuous (fun x1 : E3 => (1 / 2 : ℝ) * ∑ a : Fin 3,
            ‖fderiv ℝ u x1 (EuclideanSpace.single a (1 : ℝ))‖ ^ 2) :=
          continuous_const.mul (continuous_finset_sum _ fun a _ =>
            (((hu_cd.continuous_fderiv (by norm_num)).clm_apply continuous_const).norm).pow 2)
        have hsupp : HasCompactSupport (fun x1 : E3 => (1 / 2 : ℝ) * ∑ a : Fin 3,
            ‖fderiv ℝ u x1 (EuclideanSpace.single a (1 : ℝ))‖ ^ 2) := by
          refine HasCompactSupport.of_support_subset_isCompact hu_supp.isCompact fun x1 hx1 => ?_
          by_contra hnot
          have hev : u =ᶠ[nhds x1] 0 := by
            filter_upwards [(isClosed_tsupport u).isOpen_compl.mem_nhds hnot] with z hz
            exact image_eq_zero_of_notMem_tsupport hz
          have hfd0 : fderiv ℝ u x1 = 0 := by rw [hev.fderiv_eq]; simp
          exact hx1 (by simp [hfd0])
        exact hcont.integrable_of_hasCompactSupport hsupp
      have hpot_u_int : Integrable (fun x1 : E3 => ((Z : ℝ) / dist x1 0) * ‖u x1‖ ^ 2) volume := by
        have hc : Continuous (fun x1 : E3 => ‖u x1‖ ^ 2) := (hu_cd.continuous.norm).pow 2
        have hs : HasCompactSupport (fun x1 : E3 => ‖u x1‖ ^ 2) := by
          refine HasCompactSupport.of_support_subset_isCompact hu_supp.isCompact fun x1 hx1 => ?_
          exact subset_tsupport u (fun h0 => hx1 (by simp [h0]))
        have h1 := (integrable_inv_dist_mul_of_compactSupport hc hs 0).const_mul (Z : ℝ)
        convert h1 using 1; funext x1; ring
      have hF1_x0 : ∫ x1 : E3, F1 (x0, x1) =
          (1 / 2 : ℝ) * (∫ x1 : E3, ∑ a : Fin 3, ‖fderiv ℝ u x1 (EuclideanSpace.single a (1 : ℝ))‖ ^ 2) -
            (∫ x1 : E3, ((Z : ℝ) / dist x1 0) * ‖u x1‖ ^ 2) := by
        rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_sub hkin_u_int hpot_u_int]
        congr 1; funext x1
        dsimp only [F1, u]
        congr 1; congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hfd]
      rw [hF1_x0]
      exact hslice
    linarith
  have htot := Finset.sum_le_sum (fun s (_ : s ∈ Finset.univ) => hspin s)
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at htot
  exact htot

end AtomicIonizationR1H1

theorem OMA.solution : OMA.R_atomic_ionization_energies_convexity_R1.H1 := by
  intro Z _
  unfold OMA.S_atomic_ionization_energies_convexity.atomEnergy
    OMA.S_atomic_ionization_energies_convexity.groundEnergy
  obtain ⟨ψ0, hψ0_adm, hψ0_nz⟩ := AtomicIonizationR1H1.exists_admissible_two
  refine le_csInf ⟨_, ψ0, hψ0_adm, hψ0_nz, rfl⟩ ?_
  rintro e ⟨ψ, hψ_adm, hψ_nz, rfl⟩
  have hpos : 0 < OMA.S_atomic_ionization_energies_convexity.normSq ψ := by
    have hnn : 0 ≤ OMA.S_atomic_ionization_energies_convexity.normSq ψ :=
      Finset.sum_nonneg fun s _ => MeasureTheory.integral_nonneg fun _ => sq_nonneg _
    exact lt_of_le_of_ne hnn (Ne.symm hψ_nz)
  rw [le_div_iff₀ hpos]
  exact AtomicIonizationR1H1.two_electron_energy_ge Z ψ hψ_adm

