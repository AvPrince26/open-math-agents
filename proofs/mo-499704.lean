import OMAStatements.S_mo_499704
import Mathlib.Analysis.Analytic.Linear

open OMA.S_mo_499704

private noncomputable def shiftNat (z : ℂ) : ℂ := by
  classical
  exact if ∃ n : ℕ, z = (n : ℂ) then z + 1 else z

private noncomputable def fromOption : Option ℂ → ℂ
  | none => 0
  | some z => shiftNat z

private lemma shiftNat_nat (n : ℕ) : shiftNat (n : ℂ) = ((n + 1 : ℕ) : ℂ) := by
  classical
  simp [shiftNat, show ∃ k : ℕ, (n : ℂ) = (k : ℂ) from ⟨n, rfl⟩]

private lemma fromOption_bijective : Function.Bijective fromOption := by
  classical
  have aux (z : ℂ) : (∃ n : ℕ, shiftNat z = (n : ℂ)) ↔
      ∃ n : ℕ, z = (n : ℂ) := by
    by_cases h : ∃ n : ℕ, z = (n : ℂ)
    · obtain ⟨n, rfl⟩ := h
      exact iff_of_true ⟨n + 1, shiftNat_nat n⟩ ⟨n, rfl⟩
    · simp [shiftNat, h]
  have hne (z : ℂ) : shiftNat z ≠ 0 := by
    intro h
    obtain ⟨n, rfl⟩ := (aux z).mp ⟨0, by simpa using h⟩
    rw [shiftNat_nat] at h
    have hn : n + 1 = 0 := by exact_mod_cast h
    omega
  constructor
  · rintro (_ | x) (_ | y) h
    · rfl
    · exact ((hne y) h.symm).elim
    · exact ((hne x) h).elim
    · change shiftNat x = shiftNat y at h
      have hx : (∃ n : ℕ, x = (n : ℂ)) ↔ (∃ n : ℕ, y = (n : ℂ)) := by
        rw [← aux x, ← aux y, h]
      congr 1
      by_cases h' : ∃ n : ℕ, x = (n : ℂ)
      · simpa [shiftNat, h', hx.mp h'] using h
      · simpa [shiftNat, h', mt hx.mpr h'] using h
  · intro z
    by_cases h : ∃ n : ℕ, z = (n : ℂ)
    · obtain ⟨(_ | n), rfl⟩ := h
      · exact ⟨none, by simp [fromOption]⟩
      · exact ⟨some (n : ℂ), by simpa [fromOption] using shiftNat_nat n⟩
    · exact ⟨some z, by simp [fromOption, shiftNat, h]⟩

private def rep : Option ℂ → Fin 2 → ℂ
  | none => ![0, 1]
  | some z => ![1, z]

private def project (o : Option ℂ) : ProjectiveSpace 1 := Quotient.mk'' (rep o)

private lemma project_injective : Function.Injective project := by
  intro a b h
  obtain ⟨c, hc, he⟩ : ScalingRel 1 (rep a) (rep b) := Quotient.exact h
  have h0 := he 0
  have h1 := he 1
  cases a <;> cases b
  · rfl
  · change 1 = c * 0 at h0
    simp at h0
  · change 0 = c * 1 at h0
    exact (hc (by simpa using h0.symm)).elim
  · change 1 = c * 1 at h0
    change _ = c * _ at h1
    have hc1 : c = 1 := by simpa using h0.symm
    rw [hc1, one_mul] at h1
    exact congrArg some h1.symm

private lemma project_surjective_nonzero (z : Fin 2 → ℂ) (hz : z ≠ 0) :
    ∃ o, project o = Quotient.mk'' z := by
  by_cases h : z 0 = 0
  · have h1 : z 1 ≠ 0 := by
      intro h'
      apply hz
      funext i
      fin_cases i <;> assumption
    refine ⟨none, Quotient.sound ?_⟩
    refine ⟨z 1, h1, ?_⟩
    intro i
    fin_cases i <;> simp [rep, h]
  · refine ⟨some (z 1 / z 0), Quotient.sound ?_⟩
    refine ⟨z 0, h, ?_⟩
    intro i
    fin_cases i <;> simp [rep, mul_div_cancel₀, h, mul_comm]

private noncomputable def geomEquiv : EuclideanSpace ℂ (Fin 1) ≃ Option ℂ :=
  (WithLp.equiv 2 _).trans
    ((Equiv.funUnique (Fin 1) ℂ).trans (Equiv.ofBijective _ fromOption_bijective).symm)

private noncomputable def variety : SmoothComplexVariety 1 where
  X := EuclideanSpace ℂ (Fin 1)
  ι := Unit
  U := fun _ => Set.univ
  chart := fun _ => id
  U_open := fun _ => isOpen_univ
  U_cover := fun _ => ⟨(), Set.mem_univ _⟩
  chart_inj := fun _ => fun _ _ _ _ h => h
  chart_image_open := by simp
  chart_cont := fun _ => continuous_id.continuousOn
  chart_inv_cont := by
    intro i
    have h : Function.invFunOn (id : EuclideanSpace ℂ (Fin 1) → _) Set.univ = id :=
      funext fun x => Function.invFunOn_eq (f := id) (b := x) ⟨x, Set.mem_univ x, rfl⟩
    rw [h]
    exact continuous_id.continuousOn
  transition_analytic := by
    intro i j
    have h : Function.invFunOn (id : EuclideanSpace ℂ (Fin 1) → _) Set.univ = id :=
      funext fun x => Function.invFunOn_eq (f := id) (b := x) ⟨x, Set.mem_univ x, rfl⟩
    rw [h]
    exact analyticOn_id
  N := 1
  ideal := ⊥
  ideal_prime := Ideal.bot_prime
  ideal_homogeneous := by
    intro f hf
    have h : f = 0 := Ideal.mem_bot.mp hf
    subst f
    exact ⟨0, MvPolynomial.isHomogeneous_zero _ _ 0⟩
  projEmbed := project ∘ geomEquiv
  projEmbed_inj := project_injective.comp geomEquiv.injective
  projEmbed_image := by
    intro z hz
    constructor
    · intro _ f hf
      rw [Ideal.mem_bot.mp hf, map_zero]
    · intro _
      obtain ⟨o, ho⟩ := project_surjective_nonzero z hz
      exact ⟨geomEquiv.symm o, by simpa using ho⟩

private abbrev Forms := ℂ × ℂ
private abbrev Classes := Forms →ₗ[ℂ] ℂ
private def ev : Classes := LinearMap.fst ℂ ℂ ℂ
private def cur : Classes := ev + LinearMap.snd ℂ ℂ ℂ

private noncomputable def cycle : CycleClassSystem 1 1 variety where
  hp := le_rfl
  Y := ∅
  Ysm := ∅
  Y_closed := isClosed_empty
  Ysm_subset := Set.Subset.rfl
  Ysm_open_in_Y := ⟨∅, isOpen_empty, by simp⟩
  Ysm_dense := Set.empty_subset _
  local_defining := by simp
  DeRhamLocal := Classes
  ComplementCohom := Classes
  GlobalCohomPrev := Classes
  GlobalCohom := Classes
  BettiLocal := Classes
  CurrentsCohom := Classes
  TestForms := Forms
  restriction := 0
  boundary := LinearMap.id
  forgetSupports := 0
  exact_boundary_restriction := by simp
  exact_forget_boundary := by simp
  exact_at_local := fun c _ => ⟨c, rfl⟩
  currentsQuasiIso := LinearEquiv.refl ℂ _
  comparison := LinearMap.id
  comparison_bijective := Function.bijective_id
  bettiClass := (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • cur
  currentsClass := cur
  currentClass := cur
  currentClass_eq := rfl
  comparison_current := by
    have hn : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
        Complex.I_ne_zero
    change cur = (2 * (Real.pi : ℂ) * Complex.I) ^ (1 : ℕ) •
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ • cur)
    rw [pow_one, smul_smul, mul_inv_cancel₀ hn, one_smul]
  pairing := LinearMap.id
  pairing_injective := Function.injective_id
  integralY := cur
  current_pairing := fun _ => rfl
  residueComplement := LinearMap.applyₗ' ℂ (1, 0)
  residueLocal := LinearMap.applyₗ' ℂ (1, 0)
  residue_boundary := fun _ => rfl
  residue_current := by simp [cur, ev]
  cechClass := fun _ => ev
  cechClass_residue := fun _ => by simp [ev]
  cechClass_invariant := fun _ _ _ _ _ => rfl
  localClass := ev
  localClass_eq := fun _ _ _ => rfl
  evClass := ev
  evClass_eq := rfl
  evClass_codim_zero := by omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_499704.main) := by
  intro h
  have he : ev = cur := (h 1 1 variety cycle).1
  have hh := LinearMap.congr_fun he (0, 1)
  simp [cur, ev] at hh
