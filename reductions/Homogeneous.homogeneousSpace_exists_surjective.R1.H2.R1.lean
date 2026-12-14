import OMAReductions.R_Homogeneous_homogeneousSpace_exists_surjective_R1

/-!
# Non-second-countability, infinitude, and separability split for homogeneous preimages of compacta

Refines `OMA.R_Homogeneous_homogeneousSpace_exists_surjective_R1.H2` by proving unconditionally
that every non-metrizable compact Hausdorff space `X`:
1. Is not second-countable (`¬ SecondCountableTopology X`), by Urysohn's metrization theorem
   (`metrizableSpace_of_t3_secondCountable`).
2. Is infinite (`¬ Finite X`), since every finite Hausdorff space is discrete and hence
   second-countable and metrizable.
3. Splits the remaining non-metrizable compact Hausdorff frontier into:
   * `H1`: Separable non-metrizable compact Hausdorff spaces.
   * `H2`: Non-separable, non-metrizable compact Hausdorff spaces.
-/

namespace OMA.R_Homogeneous_homogeneousSpace_exists_surjective_R1_H2_R1

open TopologicalSpace Topology

private lemma non_secondCountable_and_infinite_of_nonmetrizable_compact_t2 (X : Type)
    [TopologicalSpace X] [T2Space X] [CompactSpace X] (hnm : ¬ MetrizableSpace X) :
    ¬ SecondCountableTopology X ∧ ¬ Finite X := by
  have hns : ¬ SecondCountableTopology X := by
    intro hsc
    have : SecondCountableTopology X := hsc
    exact hnm (metrizableSpace_of_t3_secondCountable X)
  have hinf : ¬ Finite X := by
    intro hfin
    have : Finite X := hfin
    have : DiscreteTopology X := inferInstance
    exact hns inferInstance
  exact ⟨hns, hinf⟩

/-- Separable, non-metrizable (hence non-second-countable, infinite) compact Hausdorff spaces are
continuous images of homogeneous compact Hausdorff spaces. -/
def H1 : Prop :=
  ∀ (X : Type) (_ : TopologicalSpace X), T2Space X → CompactSpace X →
    ¬ MetrizableSpace X → ¬ SecondCountableTopology X → ¬ Finite X →
    SeparableSpace X →
    ∃ (Y : Type) (_ : TopologicalSpace Y), T2Space Y ∧ CompactSpace Y ∧
      Homogeneous.HomogeneousSpace Y ∧ ∃ f : Y → X, Continuous f ∧ f.Surjective

/-- Non-separable, non-metrizable (hence non-second-countable, infinite) compact Hausdorff spaces
are continuous images of homogeneous compact Hausdorff spaces. -/
def H2 : Prop :=
  ∀ (X : Type) (_ : TopologicalSpace X), T2Space X → CompactSpace X →
    ¬ MetrizableSpace X → ¬ SecondCountableTopology X → ¬ Finite X →
    ¬ SeparableSpace X →
    ∃ (Y : Type) (_ : TopologicalSpace Y), T2Space Y ∧ CompactSpace Y ∧
      Homogeneous.HomogeneousSpace Y ∧ ∃ f : Y → X, Continuous f ∧ f.Surjective

theorem main : H1 → H2 →
    OMA.R_Homogeneous_homogeneousSpace_exists_surjective_R1.H2 := by
  intro h1 h2 X t ht2 hcomp hnm
  let : TopologicalSpace X := t
  have : T2Space X := ht2
  have : CompactSpace X := hcomp
  obtain ⟨hns, hinf⟩ :=
    non_secondCountable_and_infinite_of_nonmetrizable_compact_t2 X hnm
  by_cases hsep : SeparableSpace X
  · exact h1 X t ht2 hcomp hnm hns hinf hsep
  · exact h2 X t ht2 hcomp hnm hns hinf hsep

end OMA.R_Homogeneous_homogeneousSpace_exists_surjective_R1_H2_R1
