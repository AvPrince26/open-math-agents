import OMAReductions.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Hilbert ultrapower construction adapted from OpenAI Math, Apache-2.0.

namespace OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1

section

noncomputable section
universe u v w
open Filter
open scoped Topology InnerProductSpace ENNReal

namespace NuclearUltrapower

/-- Bounded scalar families have a genuine ultralimit. No countable completeness
or separability hypothesis is used. -/
theorem hilbert_tendsto_ultralimit_of_bounded {ι : Type u} (ω : Ultrafilter ι)
    {F : Type v} [NormedAddCommGroup F] [ProperSpace F] (f : ι → F)
    (hf : ∃ C : ℝ, ∀ i, ‖f i‖ ≤ C) :
    Tendsto f (ω : Filter ι) (𝓝 (limUnder (ω : Filter ι) f)) := by
  obtain ⟨C, hC⟩ := hf
  apply tendsto_nhds_limUnder
  obtain ⟨x, _, hx⟩ := (isCompact_closedBall (0 : F) C).ultrafilter_le_nhds'
    (Ultrafilter.map f ω) (by
      change {i | f i ∈ Metric.closedBall 0 C} ∈ (ω : Filter ι)
      exact Filter.Eventually.of_forall (fun i => by simpa using hC i))
  exact ⟨x, hx⟩

/-- A type synonym for bounded Hilbert families, equipped below with the
ultralimit semi-inner-product (not with the supremum norm). -/
def UltraPreHilbert {ι : Type u} (E : ι → Type v)
    [∀ i, NormedAddCommGroup (E i)] (_ω : Ultrafilter ι) := lp E ∞

namespace UltraPreHilbert
variable {ι : Type u} {E : ι → Type v} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] (ω : Ultrafilter ι)

instance : AddCommGroup (UltraPreHilbert E ω) := inferInstanceAs (AddCommGroup (lp E ∞))
instance : Module ℂ (UltraPreHilbert E ω) := inferInstanceAs (Module ℂ (lp E ∞))

def family (x : UltraPreHilbert E ω) : lp E ∞ := x

omit [∀ i, InnerProductSpace ℂ (E i)] in
@[simp] theorem family_add (x y : UltraPreHilbert E ω) :
    family ω (x + y) = family ω x + family ω y := rfl
@[simp] theorem family_smul (r : ℂ) (x : UltraPreHilbert E ω) :
    family ω (r • x) = r • family ω x := rfl

theorem inner_tendsto (x y : UltraPreHilbert E ω) :
    Tendsto (fun i => inner ℂ (family ω x i) (family ω y i)) (ω : Filter ι)
      (𝓝 (limUnder (ω : Filter ι) (fun i => inner ℂ (family ω x i) (family ω y i)))) := by
  apply hilbert_tendsto_ultralimit_of_bounded
  refine ⟨‖family ω x‖ * ‖family ω y‖, fun i => ?_⟩
  exact (norm_inner_le_norm _ _).trans (mul_le_mul
    (lp.norm_apply_le_norm ENNReal.top_ne_zero _ _)
    (lp.norm_apply_le_norm ENNReal.top_ne_zero _ _) (norm_nonneg _) (norm_nonneg _))

def core : PreInnerProductSpace.Core ℂ (UltraPreHilbert E ω) where
  inner x y := limUnder (ω : Filter ι) (fun i => inner ℂ (family ω x i) (family ω y i))
  conj_inner_symm x y := by
    exact tendsto_nhds_unique ((inner_tendsto ω y x).star.congr
      (fun i => inner_conj_symm (family ω x i) (family ω y i))) (inner_tendsto ω x y)
  re_inner_nonneg x := by
    exact le_of_tendsto_of_tendsto tendsto_const_nhds
      ((Complex.continuous_re.tendsto _).comp (inner_tendsto ω x x))
      (Filter.Eventually.of_forall (fun i => (inner_self_nonneg (𝕜 := ℂ) (x := family ω x i))))
  add_left x y z := by
    apply tendsto_nhds_unique (inner_tendsto ω (x + y) z)
    simpa only [family_add, lp.coeFn_add, Pi.add_apply, inner_add_left] using
      (inner_tendsto ω x z).add (inner_tendsto ω y z)
  smul_left x y r := by
    apply tendsto_nhds_unique (inner_tendsto ω (r • x) y)
    simpa only [family_smul, lp.coeFn_smul, Pi.smul_apply, inner_smul_left] using
      (inner_tendsto ω x y).const_mul (starRingEnd ℂ r)

instance : SeminormedAddCommGroup (UltraPreHilbert E ω) :=
  @InnerProductSpace.Core.toSeminormedAddCommGroup ℂ _ _ _ _ (core ω)

instance : InnerProductSpace ℂ (UltraPreHilbert E ω) := InnerProductSpace.ofCore (core ω)

@[simp] theorem inner_def (x y : UltraPreHilbert E ω) :
    inner ℂ x y = limUnder (ω : Filter ι)
      (fun i => inner ℂ (family ω x i) (family ω y i)) := rfl

/-- The seminorm is exactly the ultralimit of pointwise norms. -/
theorem norm_tendsto (x : UltraPreHilbert E ω) :
    Tendsto (fun i => ‖family ω x i‖) (ω : Filter ι) (𝓝 ‖x‖) := by
  have h := ((Complex.continuous_re.tendsto _).comp (inner_tendsto ω x x)).sqrt
  convert h using 1
  · funext i
    exact norm_eq_sqrt_re_inner (𝕜 := ℂ) _
  · rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) x, inner_def]
    rfl

end UltraPreHilbert

/-- The Hilbert ultraproduct, implemented as the Hausdorff completion of bounded
families for the ultralimit seminorm. This is equivalent to the standard
norm-null quotient, but gives completeness without a separate lifting argument. -/
abbrev HilbertUltraproduct {ι : Type u} (E : ι → Type v)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)] (ω : Ultrafilter ι) :=
  UniformSpace.Completion (UltraPreHilbert E ω)

namespace UltraPreHilbert
variable {ι : Type u} {E : ι → Type v} {F : ι → Type w}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℂ (F i)]
    (ω : Ultrafilter ι)

/-- Uniformly bounded operator families act on bounded vector families. -/
def mapLinear (T : lp (fun i => E i →L[ℂ] F i) ∞) :
    UltraPreHilbert E ω →ₗ[ℂ] UltraPreHilbert F ω where
  toFun x := (⟨fun i => T i (family ω x i), memℓp_infty
    ⟨‖T‖ * ‖family ω x‖, by
      rintro _ ⟨i, rfl⟩
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
        (lp.norm_apply_le_norm ENNReal.top_ne_zero _ _)
        (lp.norm_apply_le_norm ENNReal.top_ne_zero _ _) (norm_nonneg _) (norm_nonneg _))⟩⟩ : lp F ∞)
  map_add' x y := by apply Subtype.ext; funext i; exact map_add (T i) _ _
  map_smul' c x := by apply Subtype.ext; funext i; exact map_smul (T i) _ _

@[simp] theorem family_map (T : lp (fun i => E i →L[ℂ] F i) ∞)
    (x : UltraPreHilbert E ω) (i : ι) :
    family ω (mapLinear ω T x) i = T i (family ω x i) := rfl

/-- Eventual, rather than uniform, bounds suffice after passing to the ultralimit. -/
theorem mapLinear_norm_le (T : lp (fun i => E i →L[ℂ] F i) ∞) (C : ℝ)
    (hT : ∀ᶠ i in (ω : Filter ι), ‖T i‖ ≤ C) (x : UltraPreHilbert E ω) :
    ‖mapLinear ω T x‖ ≤ C * ‖x‖ := by
  apply le_of_tendsto_of_tendsto (norm_tendsto ω (mapLinear ω T x))
    ((norm_tendsto ω x).const_mul C)
  exact hT.mono (fun i hi => (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right hi (norm_nonneg _)))

def mapContinuous (T : lp (fun i => E i →L[ℂ] F i) ∞) :
    UltraPreHilbert E ω →L[ℂ] UltraPreHilbert F ω :=
  (mapLinear ω T).mkContinuous ‖T‖ (mapLinear_norm_le ω T ‖T‖
    (Filter.Eventually.of_forall (fun i => lp.norm_apply_le_norm ENNReal.top_ne_zero T i)))

end UltraPreHilbert

namespace HilbertUltraproduct
variable {ι : Type u} {E : ι → Type v} {F : ι → Type w}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℂ (F i)]
    (ω : Ultrafilter ι)

/-- The induced operator on the completed Hilbert ultraproduct. -/
def map (T : lp (fun i => E i →L[ℂ] F i) ∞) :
    HilbertUltraproduct E ω →L[ℂ] HilbertUltraproduct F ω :=
  (UltraPreHilbert.mapContinuous ω T).completion

@[simp] theorem map_coe (T : lp (fun i => E i →L[ℂ] F i) ∞)
    (x : UltraPreHilbert E ω) :
    map ω T (x : HilbertUltraproduct E ω) =
    (UltraPreHilbert.mapLinear ω T x : HilbertUltraproduct F ω) :=
  ContinuousLinearMap.completion_apply_coe _ _

theorem map_norm_le (T : lp (fun i => E i →L[ℂ] F i) ∞) (C : ℝ) (hC : 0 ≤ C)
    (hT : ∀ᶠ i in (ω : Filter ι), ‖T i‖ ≤ C) : ‖map ω T‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro x
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih x =>
    simpa only [map_coe, UniformSpace.Completion.norm_coe] using
      UltraPreHilbert.mapLinear_norm_le ω T C hT x

end HilbertUltraproduct

end NuclearUltrapower

namespace NuclearUltrapower
namespace HilbertUltraproduct
variable {ι : Type u} {E : ι → Type v}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    [∀ i, CompleteSpace (E i)] (ω : Ultrafilter ι)

local instance (i : ι) : IsBoundedSMul ℂ (E i →L[ℂ] E i) :=
  NormedSpace.toIsBoundedSMul

omit [∀ i, CompleteSpace (E i)] in
theorem map_zero  : map (E := E) (F := E) ω (0 : lp (fun i => E i →L[ℂ] E i) ∞) = 0 := by
  ext x
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih x =>
    rw [map_coe]
    have he : UltraPreHilbert.mapLinear (E := E) (F := E) ω 0 x = 0 := by
      apply Subtype.ext; funext i
      change (0 : E i →L[ℂ] E i) (UltraPreHilbert.family ω x i) = 0
      rfl
    rw [he, UniformSpace.Completion.coe_zero]
    rfl

omit [∀ i, CompleteSpace (E i)] in
theorem map_add (T U : lp (fun i => E i →L[ℂ] E i) ∞) : map (E := E) (F := E) ω (T + U) = map (E := E) (F := E) ω T + map (E := E) (F := E) ω U := by
  ext x
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih x =>
    simp only [add_apply, map_coe, ← UniformSpace.Completion.coe_add]
    congr 1

theorem map_smul (c : ℂ) (T : lp (fun i => E i →L[ℂ] E i) ∞) :
    map (E := E) (F := E) ω (SMul.smul c T) = c • map (E := E) (F := E) ω T := by
  apply ContinuousLinearMap.ext
  intro x
  induction x using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq (map (E := E) (F := E) ω (SMul.smul c T)).continuous
      (c • map (E := E) (F := E) ω T).continuous
  | ih x =>
    have he : UltraPreHilbert.mapLinear (E := E) (F := E) ω (SMul.smul c T) x =
        c • UltraPreHilbert.mapLinear (E := E) (F := E) ω T x := by
      apply Subtype.ext
      funext i
      rfl
    rw [map_coe, smul_apply, map_coe,
      ← UniformSpace.Completion.coe_smul, he]

theorem map_mul (T U : lp (fun i => E i →L[ℂ] E i) ∞) : map (E := E) (F := E) ω (T * U) = map (E := E) (F := E) ω T * map (E := E) (F := E) ω U := by
  ext x
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih x =>
    change map ω (T * U) (x : HilbertUltraproduct E ω) = map ω T (map ω U x)
    rw [map_coe, map_coe, map_coe]
    congr 1

theorem map_star (T : lp (fun i => E i →L[ℂ] E i) ∞) : map (E := E) (F := E) ω (star T) = star (map (E := E) (F := E) ω T) := by
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  induction x, y using UniformSpace.Completion.induction_on₂ with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih x y =>
    simp only [map_coe, UniformSpace.Completion.inner_coe, UltraPreHilbert.inner_def]
    congr 1
    funext i
    simp only [UltraPreHilbert.family_map, lp.coeFn_star, Pi.star_apply]
    exact ContinuousLinearMap.adjoint_inner_left _ _ _

/-- Bounded operator products and adjoints descend to the Hilbert ultraproduct. -/
def operatorRep : lp (fun i => E i →L[ℂ] E i) ∞ →⋆ₙₐ[ℂ]
    (HilbertUltraproduct E ω →L[ℂ] HilbertUltraproduct E ω) where
  toFun := map (E := E) (F := E) ω
  map_zero' := map_zero ω
  map_add' := map_add ω
  map_smul' := map_smul ω
  map_mul' := map_mul ω
  map_star' := map_star ω

@[simp] theorem operatorRep_apply (T : lp (fun i => E i →L[ℂ] E i) ∞) :
    operatorRep ω T = map (E := E) (F := E) ω T := rfl

end HilbertUltraproduct
end NuclearUltrapower

open NuclearUltrapower
open OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H3_R1

variable {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def boundedConstant {E : Type*} [NormedAddCommGroup E] (x : E) : lp (fun _ : ι => E) ∞ :=
  ⟨fun _ => x, memℓp_infty ⟨‖x‖, by rintro _ ⟨i, rfl⟩; exact le_rfl⟩⟩

@[simp] theorem boundedConstant_apply {E : Type*} [NormedAddCommGroup E] (x : E) (i : ι) :
    boundedConstant (ι := ι) x i = x := rfl

/-- The ultralimit seminorm of a constant family is its original norm. -/
def constantPreHilbert (ω : Ultrafilter ι) : H →ₗᵢ[ℂ] UltraPreHilbert (fun _ : ι => H) ω where
  toFun := fun x => boundedConstant x
  map_add' x y := by apply Subtype.ext; funext i; rfl
  map_smul' c x := by apply Subtype.ext; funext i; rfl
  norm_map' x := by
    exact tendsto_nhds_unique (UltraPreHilbert.norm_tendsto ω (boundedConstant x))
      tendsto_const_nhds

/-- The isometric constant-vector inclusion in the completed Hilbert ultrapower. -/
def constantHilbertInclusion (ω : Ultrafilter ι) :
    H →ₗᵢ[ℂ] HilbertUltraproduct (fun _ : ι => H) ω :=
  UniformSpace.Completion.toComplₗᵢ.comp (constantPreHilbert ω)

omit [CompleteSpace H] in
@[simp] theorem constantHilbertInclusion_apply (ω : Ultrafilter ι) (x : H) :
    constantHilbertInclusion ω x =
      ((constantPreHilbert ω x : UltraPreHilbert (fun _ : ι => H) ω) :
        HilbertUltraproduct (fun _ : ι => H) ω) := rfl

omit [CompleteSpace H] in
/-- The coordinatewise action of a fixed operator preserves the constant subspace. -/
theorem map_constant_operator (ω : Ultrafilter ι) (T : H →L[ℂ] H) (x : H) :
    HilbertUltraproduct.map ω (boundedConstant T) (constantHilbertInclusion ω x) =
      constantHilbertInclusion ω (T x) := by
  rw [constantHilbertInclusion_apply, HilbertUltraproduct.map_coe,
    constantHilbertInclusion_apply]
  congr 1


end
end

end OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1

open OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1 Filter
open scoped InnerProductSpace ENNReal Topology

theorem OMA.solution : OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H3_R1.H1 := by
  intro E _ _ _ ω
  dsimp only
  intro c hc
  let U := NuclearUltrapower.HilbertUltraproduct (fun _ : ℕ => E) ω
  let ρ := NuclearUltrapower.HilbertUltraproduct.operatorRep (E := fun _ : ℕ => E) ω
  let J := constantHilbertInclusion (H := E) ω
  refine ⟨U, inferInstance, inferInstance, inferInstance, ρ, J, ?_, ?_, ?_⟩
  · intro a ξ
    have he : c a = boundedConstant a := Subtype.ext (funext (hc a))
    rw [he]
    exact map_constant_operator ω a ξ
  · intro a ξ η
    change Tendsto (fun n => ⟪a n ξ, η⟫_ℂ) (ω : Filter ℕ)
      (𝓝 ⟪NuclearUltrapower.HilbertUltraproduct.map ω a (constantHilbertInclusion ω ξ),
        constantHilbertInclusion ω η⟫_ℂ)
    rw [constantHilbertInclusion_apply, constantHilbertInclusion_apply,
      NuclearUltrapower.HilbertUltraproduct.map_coe, UniformSpace.Completion.inner_coe,
      NuclearUltrapower.UltraPreHilbert.inner_def]
    exact NuclearUltrapower.UltraPreHilbert.inner_tendsto ω
      (NuclearUltrapower.UltraPreHilbert.mapLinear ω a (constantPreHilbert ω ξ))
      (constantPreHilbert ω η)
  · exact NuclearUltrapower.HilbertUltraproduct.map_norm_le ω
