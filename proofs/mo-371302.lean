import OMAStatements.S_mo_371302
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Galois.NormalBasis

open Module IntermediateField
open scoped IntermediateField

namespace OMA
section
variable {K L : Type} [Field K] [Field L] [Algebra K L] [Finite L]

lemma primitiveDegreeBound (E : IntermediateField K L) (hE : E ≠ ⊤) :
    finrank K E ≤ finrank K L / (finrank K L).minFac := by
  have : Module.Finite K L := Module.Finite.of_finite
  have : Module.Finite E L := Module.Finite.of_finite
  have hmul := Module.finrank_mul_finrank K E L
  have he : finrank K E < finrank K L := by
    apply Submodule.finrank_lt (s := E.toSubmodule)
    intro h
    apply hE
    apply top_unique
    intro x hx
    change x ∈ E.toSubmodule
    simp [h]
  have ha : 1 < finrank E L := by
    have hp : 0 < finrank E L := Module.finrank_pos
    by_contra! hn
    have hh : finrank E L = 1 := by omega
    rw [hh, mul_one] at hmul
    omega
  have hd : finrank E L ∣ finrank K L := ⟨_, hmul.symm.trans (Nat.mul_comm ..)⟩
  have hmin := Nat.minFac_le_of_dvd ha hd
  apply (Nat.le_div_iff_mul_le (Nat.minFac_pos _)).2
  calc
    finrank K E * (finrank K L).minFac ≤ finrank K E * finrank E L := Nat.mul_le_mul_left _ hmin
    _ = _ := hmul

lemma normalCoeffShift (g j : L ≃ₐ[K] L) (x : L) :
    (IsGalois.normalBasis K L).repr (g x) (g * j) =
      (IsGalois.normalBasis K L).repr x j := by
  classical
  let b := IsGalois.normalBasis K L
  have he : (b.coord (g * j)).comp g.toLinearEquiv.toLinearMap = b.coord j := by
    apply b.ext
    intro k
    have hk : g (b k) = b (g * k) := calc
      g (b k) = g (k (b 1)) := congrArg g (IsGalois.normalBasis_apply k)
      _ = (g * k) (b 1) := rfl
      _ = b (g * k) := (IsGalois.normalBasis_apply (g * k)).symm
    change b.repr (g (b k)) (g * j) = b.repr (b k) j
    rw [hk]
    simp [Finsupp.single_apply]
  exact LinearMap.congr_fun he x

lemma frobFixesSubfield [Fintype K] (E : IntermediateField K L) {x : L} (hx : x ∈ E) :
    (FiniteField.frobeniusAlgEquivOfAlgebraic K L ^ finrank K E) x = x := by
  let : Fintype E := Fintype.ofFinite E
  have he := congrArg (fun a : E => (a : L)) (FiniteField.pow_card (⟨x, hx⟩ : E))
  change x ^ Fintype.card E = x at he
  rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
    ← Module.card_eq_pow_finrank]
  exact he

lemma existsPrimitiveSpace :
    ∃ V : Submodule K L, finrank K V = finrank K L - finrank K L / (finrank K L).minFac ∧
      ∀ x ∈ V, x ≠ 0 → IntermediateField.adjoin K {x} = ⊤ := by
  classical
  have : Finite K := Finite.of_injective _ (algebraMap K L).injective
  let : Fintype K := Fintype.ofFinite K
  let n := finrank K L
  let m := n / n.minFac
  have hm : m ≤ n := Nat.div_le_self _ _
  let g := FiniteField.frobeniusAlgEquivOfAlgebraic K L
  let b := IsGalois.normalBasis K L
  have hbij : Function.Bijective (fun i : Fin n => g ^ i.val) :=
    FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K L
  let f : Fin (n - m) → (L ≃ₐ[K] L) := fun i => g ^ (m + i.val)
  have hf : Function.Injective f := by
    intro i j h
    have he := hbij.1 (a₁ := ⟨m + i.val, by have := i.isLt; omega⟩)
      (a₂ := ⟨m + j.val, by have := j.isLt; omega⟩) h
    have he' := congrArg Fin.val he
    apply Fin.ext
    change m + i.val = m + j.val at he'
    omega
  let V := Submodule.span K (Set.range (b ∘ f))
  refine ⟨V, ?_, ?_⟩
  · change finrank K (Submodule.span K (Set.range (b ∘ f))) = n - m
    rw [finrank_span_eq_card (b.linearIndependent.comp f hf), Fintype.card_fin]
  · intro x hx hnz
    by_contra htop
    let E := IntermediateField.adjoin K {x}
    let d := finrank K E
    have hd : d ≤ m := primitiveDegreeBound E htop
    have hd0 : 0 < d := Module.finrank_pos
    have hxe : x ∈ E := IntermediateField.subset_adjoin K ({x} : Set L) (Set.mem_singleton x)
    have hfix : (g ^ d) x = x := frobFixesSubfield E hxe
    have hv (i : ℕ) (hi : i < m) : b.repr x (g ^ i) = 0 := by
      have hle : V ≤ LinearMap.ker (b.coord (g ^ i)) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨j, rfl⟩
        apply LinearMap.mem_ker.mpr
        change b.repr (b (f j)) (g ^ i) = 0
        have hne : f j ≠ g ^ i := by
          intro he
          have he' := hbij.1 (a₁ := ⟨m + j.val, by have := j.isLt; omega⟩)
            (a₂ := ⟨i, by omega⟩) he
          have hh := congrArg Fin.val he'
          change m + j.val = i at hh
          omega
        simp [Finsupp.single_apply, hne, Ne.symm hne]
      exact LinearMap.mem_ker.mp (hle hx)
    have hall (i : ℕ) : b.repr x (g ^ i) = 0 := by
      induction i using Nat.strong_induction_on with
      | h i ih =>
        by_cases hi : i < m
        · exact hv i hi
        have he := normalCoeffShift (g ^ d) (g ^ (i - d)) x
        rw [hfix, ← pow_add, Nat.add_sub_of_le (show d ≤ i by omega)] at he
        exact he.trans (ih (i - d) (by omega))
    apply hnz
    apply b.repr.injective
    ext a
    obtain ⟨i, rfl⟩ := hbij.2 a
    simpa using hall i.val

lemma existsLargestProperSubfield (hn : 1 < finrank K L) :
    ∃ E : IntermediateField K L, E ≠ ⊤ ∧ finrank K E = finrank K L / (finrank K L).minFac := by
  classical
  have : Finite K := Finite.of_injective _ (algebraMap K L).injective
  let : Fintype K := Fintype.ofFinite K
  let g := FiniteField.frobeniusAlgEquivOfAlgebraic K L
  let n := finrank K L
  let m := n / n.minFac
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hg : orderOf g = n := FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic K L
  have hgm : orderOf (g ^ m) = n.minFac := by
    dsimp [m]
    rw [← hg, orderOf_pow_orderOf_div (by omega)]
    rw [hg]
    exact Nat.minFac_dvd n
  let H := Subgroup.zpowers (g ^ m)
  let E := IntermediateField.fixedField H
  have hc : finrank E L = n.minFac := by
    rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_eq_fintype_card,
      Fintype.card_zpowers]
    exact hgm
  have he : E ≠ ⊤ := by
    intro ht
    have hh : H = ⊥ := calc
      H = (fixedField H).fixingSubgroup := (IntermediateField.fixingSubgroup_fixedField H).symm
      _ = ⊥ := by rw [show fixedField H = ⊤ from ht, IntermediateField.fixingSubgroup_top]
    have hmem : g ^ m ∈ H := Subgroup.mem_zpowers _
    rw [hh, Subgroup.mem_bot] at hmem
    rw [hmem, orderOf_one] at hgm
    exact hp.ne_one hgm.symm
  refine ⟨E, he, ?_⟩
  have hmul := Module.finrank_mul_finrank K E L
  rw [hc] at hmul
  change finrank K E * n.minFac = n at hmul
  exact (Nat.div_eq_of_eq_mul_right hp.pos (hmul.symm.trans (Nat.mul_comm ..))).symm

end
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_371302.main := by
  intro K L _ _ _ _ hn
  refine ⟨OMA.existsPrimitiveSpace, ?_⟩
  rintro d ⟨V, rfl, hV⟩
  obtain ⟨E, hE, he⟩ := OMA.existsLargestProperSubfield hn
  have hd : Disjoint V E.toSubmodule := by
    rw [Submodule.disjoint_def]
    intro x hx hy
    by_contra hne
    have hle : IntermediateField.adjoin K {x} ≤ E :=
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hy)
    rw [hV x hx hne] at hle
    exact hE (top_unique hle)
  have h := Submodule.finrank_add_finrank_le_of_disjoint hd
  change finrank K V + finrank K E ≤ finrank K L at h
  rw [he] at h
  exact Nat.le_sub_of_add_le h
