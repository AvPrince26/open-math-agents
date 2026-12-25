import OMAStatements.S_mo_331452
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_331452

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

lemma fderiv_app (L : E → V →L[ℝ] V) (y : E → V) (x u : E)
    (hL : DifferentiableAt ℝ L x) (hy : DifferentiableAt ℝ y x) :
    fderiv ℝ (fun z => L z (y z)) x u = L x (fderiv ℝ y x u) + fderiv ℝ L x u (y x) := by
  rw [(hL.hasFDerivAt.clm_apply hy.hasFDerivAt).fderiv]
  simp

lemma fderiv_e (ω : E → E →L[ℝ] V →L[ℝ] V) (A : E → E →L[ℝ] V) (y : E → V) (x u v : E)
    (hy : ContDiff ℝ 2 y) (hω : Differentiable ℝ ω) (hA : Differentiable ℝ A) :
    fderiv ℝ (fun z => D (fun z w => ω z w) (fun z w => A z w) y z v) x u =
      fderiv ℝ (fderiv ℝ y) x u v + (ω x v (fderiv ℝ y x u)
        + fderiv ℝ (fun z => ω z v) x u (y x)) + fderiv ℝ (fun z => A z v) x u := by
  have hy1 : DifferentiableAt ℝ y x := (hy.differentiable (by norm_num)) x
  have hy2 : DifferentiableAt ℝ (fderiv ℝ y) x :=
    ((hy.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
  have h1 : HasFDerivAt (fun z => fderiv ℝ y z v)
      ((fderiv ℝ (fderiv ℝ y) x).flip v) x := by
    simpa using hy2.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  have hωv : DifferentiableAt ℝ (fun z => ω z v) x :=
    (hω x).clm_apply (differentiableAt_const v)
  have hAv : DifferentiableAt ℝ (fun z => A z v) x :=
    (hA x).clm_apply (differentiableAt_const v)
  have h2 := hωv.clm_apply hy1
  have h := (h1.add h2.hasFDerivAt).add hAv.hasFDerivAt
  have h' : fderiv ℝ (fun z => D (fun z w => ω z w) (fun z w => A z w) y z v) x = _ := h.fderiv
  rw [h', ← fderiv_app (fun z => ω z v) y x u hωv hy1]
  simp

end OMA_Helpers

open OMA.S_mo_331452 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_331452.main := by
  intro E V _ _ _ _
  refine ⟨?_, ?_, ?_⟩
  · intro L Li ω A a y x u hL ha hy hi
    have h : fderiv ℝ (fun z => L z (y z) + a z) x u
        = L x (fderiv ℝ y x u) + fderiv ℝ L x u (y x) + fderiv ℝ a x u := by
      rw [← fderiv_app L y x u hL hy, fderiv_fun_add (hL.clm_apply hy) ha]
      rfl
    simp only [D, A', h]
    simp only [ω', map_add, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, hi]
    abel
  · intro L Li ω A y x u hL hy hi
    have h : fderiv ℝ (fun z => -(L z (y z))) x u
        = -(L x (fderiv ℝ y x u) + fderiv ℝ L x u (y x)) := by
      rw [← fderiv_app L y x u hL hy, fderiv_fun_neg]
      rfl
    simp only [D, A', h]
    simp only [ω', map_add, map_neg, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.comp_apply, hi]
    abel
  · intro ω A y x u v hy hω hA
    have hs : fderiv ℝ (fderiv ℝ y) x u v = fderiv ℝ (fderiv ℝ y) x v u :=
      (hy.contDiffAt.isSymmSndFDerivAt (by simp)) u v
    intro e
    simp only [e]
    rw [fderiv_e ω A y x u v hy hω hA, fderiv_e ω A y x v u hy hω hA, hs]
    simp only [D, map_add, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.comp_apply]
    abel
