import Mathlib

/-!
# Infinitely many deformation equivalent Hodge diamonds II

Source: https://mathoverflow.net/questions/373547
Credit: @SirMacke

Let `S` be a connected smooth complex-analytic space and `φ : X → S` a proper holomorphic submersion
with connected fibers. Can the fibers of `φ` have infinitely many distinct Hodge diamonds?

The statement below is the affirmative answer: there is such a `φ` whose fibers have infinitely many
distinct Hodge diamonds. The negative answer is exactly its negation.

Conventions. A smooth complex-analytic space is a complex manifold: a Hausdorff second countable space with
an analytic atlas over `ℂ`, modelled on a finite-dimensional complex normed space. (`S` is connected, and
`X` is then connected too, so both have a well-defined dimension.) The Hodge numbers are the dimensions
`h^{p,q}(Y) = dim_ℂ H^q(Y, Ω^p_Y)`, where `Ω^p_Y` is the sheaf of holomorphic `p`-forms and `H^q` is
sheaf cohomology, that is, `Ext^q` from the constant sheaf `ℂ` in the category of sheaves of
`ℂ`-vector spaces on `Y`.
-/

open CategoryTheory TopologicalSpace Opposite
open scoped Manifold ContDiff Topology

namespace OMA.S_mo_373547

section Forms

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
variable (Y : Type) [TopologicalSpace Y] [ChartedSpace E Y]

/-- Alternating `ℂ`-multilinear `p`-forms on the holomorphic tangent space of `Y` at `y`. -/
abbrev FormAt (p : ℕ) (y : Y) : Type :=
  (TangentSpace 𝓘(ℂ, E) y) [⋀^Fin p]→L[ℂ] ℂ

variable {E Y}

/-- The expression of a (not necessarily continuous) field of `p`-forms in the chart of `Y` at `x`: the
pullback of the form under the inverse of the chart. -/
noncomputable def inChart {p : ℕ} (η : ∀ y : Y, FormAt E Y p y) (x : Y) (v : E) : E [⋀^Fin p]→L[ℂ] ℂ :=
  ContinuousAlternatingMap.compContinuousLinearMap (η ((chartAt E x).symm v))
    (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E x).symm v)

/-- Extension by zero of a field of `p`-forms on an open set (used only to speak about germs at points of
the open set). -/
noncomputable def extend {p : ℕ} {U : Opens Y} (η : ∀ y : U, FormAt E Y p y.1) (y : Y) :
    FormAt E Y p y :=
  open Classical in if h : y ∈ U then η ⟨y, h⟩ else 0

/-- A field of `p`-forms on the open set `U` is holomorphic if near every point of `U` its expression in
the chart at that point is a holomorphic (complex-analytic) function. -/
def IsHolomorphicForm {p : ℕ} {U : Opens Y} (η : ∀ y : U, FormAt E Y p y.1) : Prop :=
  ∀ x : U, AnalyticAt ℂ (inChart (extend η) x.1) (chartAt E x.1 x.1)

variable (E Y)

/-- The `ℂ`-vector space `Ω^p(U)` of holomorphic `p`-forms on the open set `U`. -/
noncomputable def holomorphicForms (p : ℕ) (U : Opens Y) : Submodule ℂ (∀ y : U, FormAt E Y p y.1) where
  carrier := {η | IsHolomorphicForm η}
  zero_mem' := fun x => by
    have h0 : ∀ y, extend (0 : ∀ y : U, FormAt E Y p y.1) y = 0 := fun y => by
      by_cases h : y ∈ U <;> simp [extend, h]
    have : inChart (extend (0 : ∀ y : U, FormAt E Y p y.1)) x.1 = fun _ => 0 := by
      funext v; ext w; simp only [inChart, h0]; rfl
    rw [this]; exact analyticAt_const
  add_mem' := fun {η ζ} hη hζ x => by
    have h0 : ∀ y, extend (η + ζ) y = extend η y + extend ζ y := fun y => by
      by_cases h : y ∈ U <;> simp [extend, h]
    have : inChart (extend (η + ζ)) x.1 = inChart (extend η) x.1 + inChart (extend ζ) x.1 := by
      funext v; ext w; simp only [inChart, h0]; rfl
    rw [this]; exact (hη x).add (hζ x)
  smul_mem' := fun c {η} hη x => by
    have h0 : ∀ y, extend (c • η) y = c • extend η y := fun y => by
      by_cases h : y ∈ U
      · simp [extend, h]
      · simp only [extend, h, dite_false]; ext w; simp
    have : inChart (extend (c • η)) x.1 = c • inChart (extend η) x.1 := by
      funext v; ext w; simp only [inChart, h0]; rfl
    rw [this]; exact (hη x).const_smul

/-- Restriction of holomorphic `p`-forms to a smaller open set. -/
noncomputable def restrictForms (p : ℕ) {U V : Opens Y} (h : V ≤ U) :
    holomorphicForms E Y p U →ₗ[ℂ] holomorphicForms E Y p V where
  toFun η := ⟨fun y => η.1 ⟨y.1, h y.2⟩, fun x => by
    refine (η.2 ⟨x.1, h x.2⟩).congr ?_
    filter_upwards [((chartAt E x.1).continuousAt_symm (mem_chart_target E x.1)).preimage_mem_nhds
      (V.isOpen.mem_nhds (by simp))] with v hv
    have hv : (chartAt E x.1).symm v ∈ V := hv
    simp only [inChart, extend, hv, h hv, dite_true]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The presheaf `Ω^p_Y` of holomorphic `p`-forms, with values in `ℂ`-vector spaces. -/
noncomputable def formsPresheaf (p : ℕ) : TopCat.Presheaf (ModuleCat.{0} ℂ) (TopCat.of Y) where
  obj U := ModuleCat.of ℂ (holomorphicForms E Y p U.unop)
  map i := ModuleCat.ofHom (restrictForms E Y p i.unop.le)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Being a holomorphic form is a local condition. -/
noncomputable def holomorphicLocalPredicate (p : ℕ) :
    TopCat.LocalPredicate (X := TopCat.of Y) (fun y => FormAt E Y p y) where
  pred {U} η := IsHolomorphicForm (U := U) η
  res {_ _} i η hη := (restrictForms E Y p i.le ⟨η, hη⟩).2
  locality {U} η hη x := by
    obtain ⟨V, hxV, i, hV⟩ := hη x
    refine (hV ⟨x.1, hxV⟩).congr ?_
    filter_upwards [((chartAt E x.1).continuousAt_symm (mem_chart_target E x.1)).preimage_mem_nhds
      (V.isOpen.mem_nhds (by simpa using hxV))] with v hv
    have hv : (chartAt E x.1).symm v ∈ V := hv
    have hv' : (chartAt E x.1).symm v ∈ U := i.le hv
    simp only [inChart, extend, hv, hv', dite_true]; rfl

/-- The sheaf `Ω^p_Y` of holomorphic `p`-forms on `Y`. -/
noncomputable def formsSheaf (p : ℕ) :
    Sheaf (Opens.grothendieckTopology (TopCat.of Y)) (ModuleCat.{0} ℂ) :=
  ⟨formsPresheaf E Y p, by
    change (formsPresheaf E Y p).IsSheaf
    rw [TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget (ModuleCat.{0} ℂ))]
    exact TopCat.Presheaf.isSheaf_of_iso
      (NatIso.ofComponents (fun U => Iso.refl _) (fun _ => rfl))
      (TopCat.subsheafToTypes (holomorphicLocalPredicate E Y p)).2⟩

/-- Sheaf cohomology `H^q(Y, F)` of a sheaf `F` of `ℂ`-vector spaces on `Y`: the `ℂ`-vector space
`Ext^q(ℂ_Y, F)`, where `ℂ_Y` is the constant sheaf. This is `CategoryTheory.Sheaf.H` with `ℂ`-vector spaces
instead of abelian groups, so that the result is a `ℂ`-vector space. -/
noncomputable abbrev cohomology
    (F : Sheaf (Opens.grothendieckTopology (TopCat.of Y)) (ModuleCat.{0} ℂ)) (q : ℕ) : Type :=
  Abelian.Ext.{0}
    ((constantSheaf (Opens.grothendieckTopology (TopCat.of Y)) (ModuleCat.{0} ℂ)).obj (ModuleCat.of ℂ ℂ)) F q

/-- The Hodge number `h^{p,q}(Y) = dim_ℂ H^q(Y, Ω^p_Y)`. -/
noncomputable def hodgeNumber (p q : ℕ) : ℕ :=
  Module.finrank ℂ (cohomology Y (formsSheaf E Y p) q)

end Forms

/-- `h` is the Hodge diamond of the fiber `φ⁻¹(s)`: there is a complex manifold `Y` with a holomorphic
embedding into `X` whose image is `φ⁻¹(s)` (that is, `Y` is the fiber with its structure of complex
submanifold of `X`), and `h p q = h^{p,q}(Y)` for all `p`, `q`. -/
def IsHodgeDiamondOfFiber (E F : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {X S : Type} [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace F S]
    (φ : X → S) (s : S) (h : ℕ → ℕ → ℕ) : Prop :=
  ∃ (G : Type) (_ : NormedAddCommGroup G) (_ : NormedSpace ℂ G) (_ : FiniteDimensional ℂ G)
    (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace G Y) (_ : IsManifold 𝓘(ℂ, G) ω Y)
    (ι : Y → X),
    Topology.IsEmbedding ι ∧ ContMDiff 𝓘(ℂ, G) 𝓘(ℂ, E) ω ι ∧
    (∀ y, Function.Injective (mfderiv 𝓘(ℂ, G) 𝓘(ℂ, E) ι y)) ∧
    Set.range ι = φ ⁻¹' {s} ∧
    ∀ p q, h p q = hodgeNumber G Y p q

/-- There is a proper holomorphic submersion with connected fibers onto a connected complex manifold whose
fibers have infinitely many distinct Hodge diamonds. -/
theorem main :
    ∃ (E F : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℂ E) (_ : FiniteDimensional ℂ E)
      (_ : NormedAddCommGroup F) (_ : NormedSpace ℂ F) (_ : FiniteDimensional ℂ F)
      (X S : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : SecondCountableTopology X)
      (_ : ChartedSpace E X) (_ : IsManifold 𝓘(ℂ, E) ω X)
      (_ : TopologicalSpace S) (_ : T2Space S) (_ : SecondCountableTopology S)
      (_ : ChartedSpace F S) (_ : IsManifold 𝓘(ℂ, F) ω S) (_ : ConnectedSpace S)
      (φ : X → S),
      IsProperMap φ ∧ ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ω φ ∧
      (∀ x, Function.Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) φ x)) ∧
      (∀ s, IsConnected (φ ⁻¹' {s})) ∧
      {h : ℕ → ℕ → ℕ | ∃ s, IsHodgeDiamondOfFiber E F φ s h}.Infinite := by
  sorry

end OMA.S_mo_373547
