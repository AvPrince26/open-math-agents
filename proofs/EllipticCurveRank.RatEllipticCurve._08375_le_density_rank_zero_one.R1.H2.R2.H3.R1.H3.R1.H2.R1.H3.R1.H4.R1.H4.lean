import OMAReductions.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1

-- Step EllipticCurveRank.RatEllipticCurve._08375_le_density_rank_zero_one.R1.H2.R2.H3.R1.H3.R1.H2.R1.H3.R1.H4.R1.H4: hypothesis H4 of reduction EllipticCurveRank.RatEllipticCurve._08375_le_density_rank_zero_one.R1.H2.R2.H3.R1.H3.R1.H2.R1.H3.R1.H4.R1
-- Credit: @benfavre
-- H4 := RankCriterion

open Matrix

theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1.H4 := by
  intro K _ A hpf
  by_cases hzero : ∀ p q : Fin 5, A p q = 0
  · have hA : A = 0 := Matrix.ext hzero
    simp [hA]
  · push Not at hzero
    obtain ⟨p, q, hpq⟩ := hzero
    let g : (Fin 5 → K) →ₗ[K] (K × K) :=
      { toFun := fun x => ((A p q)⁻¹ * ∑ s, A q s * x s, -(A p q)⁻¹ * ∑ s, A p s * x s)
        map_add' := fun x y => by
          ext <;> simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c x => by
          ext
          · change (A p q)⁻¹ * ∑ s, A q s * (c * x s) = c * ((A p q)⁻¹ * ∑ s, A q s * x s)
            rw [mul_left_comm]
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => by ring
          · change -(A p q)⁻¹ * ∑ s, A p s * (c * x s) = c * (-(A p q)⁻¹ * ∑ s, A p s * x s)
            rw [mul_left_comm]
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => by ring }
    let f : (K × K) →ₗ[K] (Fin 5 → K) :=
      { toFun := fun y r => y.1 * A p r + y.2 * A q r
        map_add' := fun x y => by
          ext r
          simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]
          ring
        map_smul' := fun c x => by
          ext r
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Prod.smul_fst, Prod.smul_snd]
          ring }
    have hcomp : A.mulVecLin = f.comp g := by
      apply LinearMap.ext
      intro x
      funext r
      change (∑ s, A r s * x s) =
        ((A p q)⁻¹ * ∑ s, A q s * x s) * A p r + (-(A p q)⁻¹ * ∑ s, A p s * x s) * A q r
      have hArs : ∀ s : Fin 5, A r s = (A p q)⁻¹ * (A p r * A q s - A p s * A q r) := by
        intro s
        have h := hpf p q r s
        apply mul_left_cancel₀ hpq
        rw [mul_inv_cancel_left₀ hpq]
        linear_combination h
      simp_rw [hArs, Finset.mul_sum, Finset.sum_mul]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      ring
    calc
      A.rank = Module.finrank K (LinearMap.range A.mulVecLin) := rfl
      _ = Module.finrank K (LinearMap.range (f.comp g)) := by rw [hcomp]
      _ ≤ Module.finrank K (LinearMap.range f) :=
            Submodule.finrank_mono (LinearMap.range_comp_le_range g f)
      _ ≤ Module.finrank K (K × K) := LinearMap.finrank_range_le f
      _ = 2 := by rw [Module.finrank_prod, Module.finrank_self]
