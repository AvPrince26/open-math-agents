import OMAStatements.S_benzenoid_zero_flux_minimises_huckel_energy

-- Reduction benzenoid-zero-flux-minimises-huckel-energy.R1 of Does every benzenoid have its lowest Hückel energy at zero magnetic flux?
-- Credit: @SirMacke
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- The energy inequality is reduced (Coulson's integral, proved below) to a determinant inequality
-- at every imaginary energy, split by whether the benzenoid has an internal vertex.

namespace OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1

/-- Catacondensed benzenoids (no vertex lies on three hexagons): zero flux maximises
`|det(i w - A)|` for every `w > 0` (the case of trees of rings, Lieb and Loss 1993, Theorem 5.1). -/
def H1 : Prop :=
    ∀ H : Finset (ℤ × ℤ), OMA.S_benzenoid_zero_flux_minimises_huckel_energy.IsBenzenoid H →
      (∀ v, ¬ OMA.S_benzenoid_zero_flux_minimises_huckel_energy.cellsOf v ⊆ H) →
        ∀ θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ, (∀ u v, θ v u = -θ u v) →
          ∀ w : ℝ, 0 < w →
            ‖(OMA.S_benzenoid_zero_flux_minimises_huckel_energy.hamiltonian H θ).charpoly.eval (Complex.I * w)‖ ≤
              ‖(OMA.S_benzenoid_zero_flux_minimises_huckel_energy.hamiltonian H fun _ _ => 0).charpoly.eval (Complex.I * w)‖

/-- Pericondensed benzenoids (some vertex lies on three hexagons): the same inequality. -/
def H2 : Prop :=
    ∀ H : Finset (ℤ × ℤ), OMA.S_benzenoid_zero_flux_minimises_huckel_energy.IsBenzenoid H →
      (∃ v, OMA.S_benzenoid_zero_flux_minimises_huckel_energy.cellsOf v ⊆ H) →
        ∀ θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ, (∀ u v, θ v u = -θ u v) →
          ∀ w : ℝ, 0 < w →
            ‖(OMA.S_benzenoid_zero_flux_minimises_huckel_energy.hamiltonian H θ).charpoly.eval (Complex.I * w)‖ ≤
              ‖(OMA.S_benzenoid_zero_flux_minimises_huckel_energy.hamiltonian H fun _ _ => 0).charpoly.eval (Complex.I * w)‖

/-- The Coulson integrand at unit eigenvalue. -/
lemma coulson_integrable :
    MeasureTheory.IntegrableOn (fun u : ℝ => Real.log (1 + (u⁻¹) ^ 2)) (Set.Ioi 0) := by
  have hu : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 :=
    (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hu]
  refine MeasureTheory.IntegrableOn.union ?_ ?_
  · have h1 : MeasureTheory.IntegrableOn
        (fun u : ℝ => Real.log (1 + u ^ 2) - 2 * Real.log u) (Set.Ioc 0 1) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      refine IntervalIntegrable.sub ?_ (intervalIntegral.intervalIntegrable_log'.const_mul 2)
      refine Continuous.intervalIntegrable ?_ _ _
      exact Continuous.log (by fun_prop) (fun x => by positivity)
    refine h1.congr_fun ?_ measurableSet_Ioc
    intro u hu
    have h0 : 0 < u := hu.1
    have e : 1 + (u⁻¹) ^ 2 = (1 + u ^ 2) / u ^ 2 := by field_simp; ring
    simp only [e]
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow]
    norm_num
  · have h2 : MeasureTheory.IntegrableOn (fun u : ℝ => u ^ (-2 : ℝ)) (Set.Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
    refine MeasureTheory.Integrable.mono' h2 ?_ ?_
    · exact (by fun_prop : Measurable fun u : ℝ => Real.log (1 + (u⁻¹) ^ 2)).aestronglyMeasurable
    · refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall ?_)
      intro u hu
      have h0 : 0 < u := lt_trans one_pos hu
      have e : u ^ (-2 : ℝ) = (u⁻¹) ^ 2 := by
        rw [Real.rpow_neg h0.le, inv_pow]; norm_cast
      have hp : 0 ≤ (u⁻¹) ^ 2 := by positivity
      rw [e, Real.norm_of_nonneg (Real.log_nonneg (by linarith))]
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + (u⁻¹) ^ 2 by positivity)
      linarith

lemma coulson_pos : 0 < ∫ u in Set.Ioi (0 : ℝ), Real.log (1 + (u⁻¹) ^ 2) := by
  have hpos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < Real.log (1 + (u⁻¹) ^ 2) := by
    intro u hu
    have h0 : 0 < u := hu
    exact Real.log_pos (by have : 0 < (u⁻¹) ^ 2 := by positivity
                           linarith)
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
    ((MeasureTheory.ae_restrict_iff' measurableSet_Ioi).2
      (Filter.Eventually.of_forall fun u hu => (hpos u hu).le)) coulson_integrable]
  have : Function.support (fun u : ℝ => Real.log (1 + (u⁻¹) ^ 2)) ∩ Set.Ioi 0 = Set.Ioi 0 :=
    Set.inter_eq_right.2 fun u hu => (hpos u hu).ne'
  rw [this]
  simp

/-- Coulson's formula up to a constant, with integrability. -/
lemma coulson (l : ℝ) :
    MeasureTheory.IntegrableOn (fun w : ℝ => Real.log (1 + (l * w⁻¹) ^ 2)) (Set.Ioi 0) ∧
    ∫ w in Set.Ioi (0 : ℝ), Real.log (1 + (l * w⁻¹) ^ 2) =
      |l| * ∫ u in Set.Ioi (0 : ℝ), Real.log (1 + (u⁻¹) ^ 2) := by
  rcases eq_or_ne l 0 with rfl | hl
  · simp
  have hb : 0 < |l|⁻¹ := inv_pos.2 (abs_pos.2 hl)
  have e : (fun w : ℝ => Real.log (1 + (l * w⁻¹) ^ 2)) =
      fun w : ℝ => (fun u : ℝ => Real.log (1 + (u⁻¹) ^ 2)) (|l|⁻¹ * w) := by
    funext w
    simp only [mul_inv, inv_inv, mul_pow, sq_abs]
  constructor
  · rw [e]
    refine (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ => Real.log (1 + (u⁻¹) ^ 2)) 0 hb).2 ?_
    rw [mul_zero]
    exact coulson_integrable
  · rw [e]
    have := MeasureTheory.integral_comp_mul_left_Ioi
      (fun u : ℝ => Real.log (1 + (u⁻¹) ^ 2)) 0 hb
    rw [mul_zero, inv_inv, smul_eq_mul] at this
    exact this

/-- Dominance of the characteristic products on the imaginary axis gives dominance of `∑ |λ|`. -/
lemma sum_abs_le {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (h : ∀ w : ℝ, 0 < w →
      ∏ i, ‖Complex.I * w - (a i : ℂ)‖ ≤ ∏ i, ‖Complex.I * w - (b i : ℂ)‖) :
    ∑ i, |a i| ≤ ∑ i, |b i| := by
  have key : ∀ (c : ι → ℝ) (w : ℝ), 0 < w →
      ∑ i, Real.log (1 + (c i * w⁻¹) ^ 2) =
        2 * Real.log (∏ i, ‖Complex.I * w - (c i : ℂ)‖) - ∑ _i : ι, 2 * Real.log w := by
    intro c w hw
    have hn : ∀ i, ‖Complex.I * w - (c i : ℂ)‖ ^ 2 = w ^ 2 * (1 + (c i * w⁻¹) ^ 2) := by
      intro i
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp
      field_simp
      ring
    have hne : ∀ i, ‖Complex.I * w - (c i : ℂ)‖ ≠ 0 := by
      intro i h0
      have := hn i
      rw [h0] at this
      have h1 : 0 < w ^ 2 * (1 + (c i * w⁻¹) ^ 2) := by positivity
      norm_num at this
      rcases this with h2 | h2
      · exact hw.ne' h2
      · nlinarith [sq_nonneg (c i * w⁻¹)]
    rw [Real.log_prod (fun i _ => hne i), Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 := congrArg Real.log (hn i)
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at h2
    push_cast at h2
    linarith
  have hI : ∀ c : ι → ℝ, MeasureTheory.IntegrableOn
      (fun w : ℝ => ∑ i, Real.log (1 + (c i * w⁻¹) ^ 2)) (Set.Ioi 0) := fun c =>
    MeasureTheory.integrable_finsetSum _ fun i _ => (coulson (c i)).1
  have hE : ∀ c : ι → ℝ, ∫ w in Set.Ioi (0 : ℝ), ∑ i, Real.log (1 + (c i * w⁻¹) ^ 2) =
      (∑ i, |c i|) * ∫ u in Set.Ioi (0 : ℝ), Real.log (1 + (u⁻¹) ^ 2) := by
    intro c
    rw [MeasureTheory.integral_finsetSum _ fun i _ => (coulson (c i)).1, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (coulson (c i)).2
  have hm := MeasureTheory.setIntegral_mono_on (hI a) (hI b) measurableSet_Ioi (by
    intro w hw
    have hw0 : 0 < w := hw
    rw [key a w hw0, key b w hw0]
    have hp : 0 < ∏ i, ‖Complex.I * w - (a i : ℂ)‖ := by
      refine Finset.prod_pos fun i _ => norm_pos_iff.2 fun h0 => ?_
      have := congrArg Complex.im h0
      simp at this
      exact hw0.ne' this
    have := Real.log_le_log hp (h w hw0)
    linarith)
  rw [hE a, hE b] at hm
  exact le_of_mul_le_mul_right hm coulson_pos


open OMA.S_benzenoid_zero_flux_minimises_huckel_energy in
lemma isEdge_symm {H : Finset (ℤ × ℤ)} {u v : ℤ × ℤ × Bool} (h : IsEdge H u v) :
    IsEdge H v u := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h1.symm, by rwa [Finset.inter_comm], by rwa [Finset.inter_comm]⟩

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy in
lemma hamiltonian_isHermitian (H : Finset (ℤ × ℤ)) (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (hθ : ∀ u v, θ v u = -θ u v) : (hamiltonian H θ).IsHermitian := by
  classical
  refine Matrix.IsHermitian.ext fun u v => ?_
  unfold hamiltonian
  by_cases h : IsEdge H u v
  · have h' := isEdge_symm h
    simp only [h, h', if_true]
    rw [Complex.star_def, ← Complex.exp_conj, hθ u v]
    simp
  · have h' : ¬ IsEdge H v u := fun k => h (isEdge_symm k)
    simp only [h, h', if_false, star_zero]

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy in
lemma traceAbs_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) : traceAbs A = ∑ i, |hA.eigenvalues i| := by
  unfold traceAbs
  rw [hA.roots_charpoly_eq_eigenvalues, Multiset.map_map]
  change (Finset.univ.val.map fun i => ‖((hA.eigenvalues i : ℝ) : ℂ)‖).sum = _
  simp only [Complex.norm_real, Real.norm_eq_abs]
  rfl

lemma eval_charpoly {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (z : ℂ) :
    ‖A.charpoly.eval z‖ = ∏ i, ‖z - (hA.eigenvalues i : ℂ)‖ := by
  rw [hA.charpoly_eq, Polynomial.eval_prod, norm_prod]
  simp

theorem main : H1 → H2 → type_of% @OMA.S_benzenoid_zero_flux_minimises_huckel_energy.main := by
  intro h1 h2 H hH θ hθ
  have hD : ∀ w : ℝ, 0 < w →
      ‖(OMA.S_benzenoid_zero_flux_minimises_huckel_energy.hamiltonian H θ).charpoly.eval (Complex.I * w)‖ ≤
        ‖(OMA.S_benzenoid_zero_flux_minimises_huckel_energy.hamiltonian H fun _ _ => 0).charpoly.eval (Complex.I * w)‖ := by
    by_cases hv : ∃ v, OMA.S_benzenoid_zero_flux_minimises_huckel_energy.cellsOf v ⊆ H
    · exact h2 H hH hv θ hθ
    · exact h1 H hH (fun v hvv => hv ⟨v, hvv⟩) θ hθ
  have hA := hamiltonian_isHermitian H θ hθ
  have hB := hamiltonian_isHermitian H (fun _ _ => 0) (fun _ _ => by simp)
  rw [traceAbs_eq hA, traceAbs_eq hB]
  refine sum_abs_le _ _ fun w hw => ?_
  rw [← eval_charpoly hA, ← eval_charpoly hB]
  exact hD w hw

end OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1
