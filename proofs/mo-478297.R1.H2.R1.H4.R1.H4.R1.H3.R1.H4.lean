import OMAReductions.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Weak operator ultralimit lemmas adapted from OpenAI Math, Apache-2.0.
-- WeakOperatorAlgebra
namespace OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4

noncomputable section

section

noncomputable section

open scoped InnerProductSpace Topology

open Filter

namespace Kadison.WeakOperatorLimit

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {l : Filter ι} [l.NeBot] {T : ι → H →L[ℂ] H} {W : H →L[ℂ] H}

variable (hlim : ∀ x y, Tendsto (fun i => inner ℂ (T i x) y) l (𝓝 (inner ℂ (W x) y)))

include hlim

omit [CompleteSpace H] in
lemma right_eq (A B : H →L[ℂ] H) (h : ∀ᶠ i in l, T i*A=B) : W*A=B := by
  ext x
  apply ext_inner_right ℂ
  intro y
  exact tendsto_nhds_unique (hlim (A x) y) (tendsto_const_nhds.congr' (by
    filter_upwards [h] with i hi
    exact congrArg (fun U : H →L[ℂ] H => inner ℂ (U x) y) hi.symm))

lemma intertwine (A B : H →L[ℂ] H) (h : ∀ᶠ i in l, T i*A=B*T i) : W*A=B*W := by
  ext x
  apply ext_inner_right ℂ
  intro y
  have he : ∀ᶠ i in l, inner ℂ (T i (A x)) y=inner ℂ (T i x) (star B y) := by
    filter_upwards [h] with i hi
    rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
    exact congrArg (fun U : H →L[ℂ] H => inner ℂ (U x) y) hi
  have hl := (hlim x (star B y)).congr' (he.mono fun _ hi => hi.symm)
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right] at hl
  exact tendsto_nhds_unique (hlim (A x) y) hl

end Kadison.WeakOperatorLimit

end

end
end

end OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4

-- WeakOperatorLimit
namespace OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4

noncomputable section

section

noncomputable section

open scoped Topology InnerProductSpace

open Filter

namespace Kadison.WeakOperatorLimit

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem exists_ultralimit (ω : Ultrafilter ι) (T : ι → E →L[ℂ] F)
    (C : ℝ) (hC : 0 ≤ C) (hT : ∀ i, ‖T i‖ ≤ C) :
    ∃ V : E →L[ℂ] F, ‖V‖ ≤ C ∧ ∀ x y,
      Tendsto (fun i => inner ℂ (T i x) y) (ω : Filter ι) (𝓝 (inner ℂ (V x) y)) := by
  have he : ∀ x : E, ∀ y : F, ∃ c : ℂ, ‖c‖ ≤ C*‖x‖*‖y‖ ∧
      Tendsto (fun i => inner ℂ (T i x) y) (ω : Filter ι) (𝓝 c) := by
    intro x y
    let f : ι → ℂ := fun i => inner ℂ (T i x) y
    have hf : ∀ i, f i ∈ Metric.closedBall (0 : ℂ) (C*‖x‖*‖y‖) := by
      intro i
      simp only [Metric.mem_closedBall,dist_zero_right]
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (((T i).le_opNorm x).trans
          (mul_le_mul_of_nonneg_right (hT i) (norm_nonneg x))) (norm_nonneg y))
    obtain ⟨c,hc,hl⟩ := (isCompact_closedBall (0 : ℂ) (C*‖x‖*‖y‖)).ultrafilter_le_nhds
      (ω.map f) (by
        rw [Ultrafilter.coe_map,Filter.map_le_iff_le_comap,Filter.comap_principal]
        exact Filter.le_principal_iff.mpr (Filter.Eventually.of_forall hf))
    exact ⟨c,by simpa only [Metric.mem_closedBall,dist_zero_right] using hc,hl⟩
  choose L hL hlim using he
  have haddY : ∀ x y z, L x (y+z)=L x y+L x z := by
    intro x y z
    apply tendsto_nhds_unique (hlim x (y+z))
    simpa only [inner_add_right] using (hlim x y).add (hlim x z)
  have hsmulY : ∀ x (a : ℂ) y, L x (a • y)=a * L x y := by
    intro x a y
    apply tendsto_nhds_unique (hlim x (a • y))
    simpa only [inner_smul_right] using tendsto_const_nhds.mul (hlim x y)
  let q : E → StrongDual ℂ F := fun x =>
    ({ toFun := L x
       map_add' := haddY x
       map_smul' := fun a y => hsmulY x a y } : F →ₗ[ℂ] ℂ).mkContinuous
      (C*‖x‖) (hL x)
  have hq : ∀ x y, q x y=L x y := fun _ _ => rfl
  have haddX : ∀ x z y, L (x+z) y=L x y+L z y := by
    intro x z y
    apply tendsto_nhds_unique (hlim (x+z) y)
    simpa only [map_add,inner_add_left] using (hlim x y).add (hlim z y)
  have hsmulX : ∀ (a : ℂ) x y, L (a • x) y=star a * L x y := by
    intro a x y
    apply tendsto_nhds_unique (hlim (a • x) y)
    simpa only [map_smul,inner_smul_left,RCLike.star_def] using
      tendsto_const_nhds.mul (hlim x y)
  let V₀ : E →ₗ[ℂ] F :=
    { toFun := fun x => (InnerProductSpace.toDual ℂ F).symm (q x)
      map_add' := by
        intro x z
        apply ext_inner_right ℂ
        intro y
        simp only [inner_add_left,InnerProductSpace.toDual_symm_apply,hq,haddX]
      map_smul' := by
        intro a x
        apply ext_inner_right ℂ
        intro y
        simp only [inner_smul_left,InnerProductSpace.toDual_symm_apply,hq,hsmulX,
          RingHom.id_apply,RCLike.star_def] }
  have hV : ∀ x, ‖V₀ x‖ ≤ C*‖x‖ := by
    intro x
    change ‖(InnerProductSpace.toDual ℂ F).symm (q x)‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    exact LinearMap.mkContinuous_norm_le _ (mul_nonneg hC (norm_nonneg x)) (hL x)
  refine ⟨V₀.mkContinuous C hV,LinearMap.mkContinuous_norm_le _ hC hV,?_⟩
  intro x y
  change Tendsto _ _ (𝓝 (inner ℂ ((InnerProductSpace.toDual ℂ F).symm (q x)) y))
  rw [InnerProductSpace.toDual_symm_apply,hq]
  exact hlim x y

omit [CompleteSpace F] in
theorem norm_le_of_tendsto {l : Filter ι} [l.NeBot] {T : ι → E →L[ℂ] F}
    {V : E →L[ℂ] F} (hlim : ∀ x y, Tendsto (fun i => inner ℂ (T i x) y) l
      (𝓝 (inner ℂ (V x) y))) {C : ℝ} (hC : 0 ≤ C)
    (hT : ∀ᶠ i in l, ‖T i‖ ≤ C) : ‖V‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound V hC
  intro x
  have hi : ‖inner ℂ (V x) (V x)‖ ≤ C*‖x‖*‖V x‖ := by
    apply le_of_tendsto (hlim x (V x)).norm
    filter_upwards [hT] with i hi
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (((T i).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right hi (norm_nonneg x))) (norm_nonneg _))
  rw [← inner_self_re_eq_norm,inner_self_eq_norm_mul_norm] at hi
  by_cases hv : ‖V x‖=0
  · rw [hv]; positivity
  · have hp : 0 < ‖V x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)
    exact (mul_le_mul_iff_left₀ hp).mp (by simpa [pow_two,mul_comm,mul_left_comm,mul_assoc] using hi)

end Kadison.WeakOperatorLimit

end

end
end

end OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4

-- ProjectionChains
namespace OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4

noncomputable section

section

noncomputable section

open Filter ContinuousLinearMapWOT

open scoped ComplexOrder InnerProductSpace Topology

namespace Kadison.ProjectionChains

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem monotone_ultralimit [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (ω : Ultrafilter ι) (hω : (ω : Filter ι)≤atTop)
    (P : ι → H →L[ℂ] H) (hp : ∀ i, IsStarProjection (P i)) (hmono : Monotone P) :
    ∃ W : H →L[ℂ] H, IsStarProjection W ∧ (∀ i, P i≤W) ∧
      Tendsto (fun i => ofCLM (P i)) (ω : Filter ι) (𝓝 (ofCLM W)) ∧
      ∀ Q : H →L[ℂ] H, IsStarProjection Q → (∀ i, P i≤Q) → W≤Q := by
  obtain ⟨W,_,hlim⟩ := WeakOperatorLimit.exists_ultralimit ω P 1 zero_le_one
    (fun i => (hp i).norm_le (P i))
  have hWot : Tendsto (fun i => ofCLM (P i)) (ω : Filter ι) (𝓝 (ofCLM W)) := by
    apply tendsto_iff_forall_inner_apply_tendsto.mpr
    intro x y
    simpa only [RCLike.star_def,inner_conj_symm,ofCLM_apply] using (hlim x y).star
  have hself : IsSelfAdjoint W := by
    have heq : star (ofCLM W)=ofCLM W := tendsto_nhds_unique hWot.star
      (hWot.congr' (Filter.Eventually.of_forall fun i => by
        change ofCLM (P i)=star (ofCLM (P i))
        apply toCLM_injective
        exact (hp i).isSelfAdjoint.star_eq.symm))
    exact congrArg toCLM heq
  have hWP : ∀ i, W*P i=P i := by
    intro i
    apply WeakOperatorLimit.right_eq hlim
    apply ((eventually_ge_atTop i).filter_mono hω).mono
    intro j hij
    exact ((hp i).le_iff_mul_eq_right (hp j)).mp (hmono hij)
  have hWsq : W*W=W := by
    have hh := WeakOperatorLimit.intertwine hlim 1 W (Filter.Eventually.of_forall
      fun i => by simpa only [mul_one] using (hWP i).symm)
    simpa only [mul_one] using hh.symm
  have hproj : IsStarProjection W := ⟨hWsq,hself⟩
  refine ⟨W,hproj,fun i => ((hp i).le_iff_mul_eq_right hproj).mpr (hWP i),hWot,?_⟩
  intro Q hQ hPQ
  have hh := WeakOperatorLimit.intertwine hlim Q 1 (Filter.Eventually.of_forall
    fun i => by simpa only [one_mul] using ((hp i).le_iff_mul_eq_left hQ).mp (hPQ i))
  apply (hproj.le_iff_mul_eq_left hQ).mpr
  simpa only [one_mul] using hh

end Kadison.ProjectionChains

end

end
end

end OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4


namespace OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4

open scoped InnerProductSpace ComplexOrder Topology BigOperators
open Filter Matrix ContinuousLinearMap

noncomputable section

private theorem matrix_extension {n : ℕ} (hn : 0 < n)
    (τ : Matrix (Fin n) (Fin n) ℂ → ℂ)
    (hτ : ∀ A B, τ (A * B) = τ (B * A)) (hadd : ∀ A B, τ (A + B) = τ A + τ B)
    (hzero : τ 0 = 0) (hone : τ 1 = 1)
    (e : Matrix (Fin n) (Fin n) ℂ) (he : IsStarProjection e)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (hte : (τ e).re ≤ t) :
    ∃ f, IsStarProjection f ∧ e * f = e ∧ (τ f).re ≤ t ∧ t - 1 / (n : ℝ) ≤ (τ f).re := by
  classical
  have hsum {ι : Type} (s : Finset ι) (g : ι → Matrix (Fin n) (Fin n) ℂ) :
      τ (∑ i ∈ s, g i) = ∑ i ∈ s, τ (g i) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using hzero
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, hadd, ih]
  have hη : ∀ i j : Fin n, τ (Matrix.single i i 1) = τ (Matrix.single j j 1) := by
    intro i j
    simpa only [single_mul_single_same, one_mul] using hτ (Matrix.single i j 1) (Matrix.single j i 1)
  have hτone (i : Fin n) : τ (Matrix.single i i 1) = 1 / (n : ℂ) := by
    have hh := hsum Finset.univ (fun j : Fin n => Matrix.single j j 1)
    rw [sum_single_one, hone] at hh
    simp only [hη _ i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
    apply (eq_div_iff (by exact_mod_cast (Nat.ne_of_gt hn) : (n : ℂ) ≠ 0)).mpr
    rw [mul_comm, ← hh]
  let diag (s : Finset (Fin n)) := diagonal fun i => if i ∈ s then (1 : ℂ) else 0
  have hdiag (s : Finset (Fin n)) : τ (diag s) = (s.card : ℂ) / (n : ℂ) := by
    have hs : diag s = ∑ i ∈ s, Matrix.single i i (1 : ℂ) := by
      ext i j
      by_cases hij : i = j
      · subst j
        by_cases hi : i ∈ s
        · rw [Matrix.sum_apply, Finset.sum_eq_single_of_mem i hi]
          · simp [diag, hi]
          · intro j _ hji
            simp [Matrix.single, hji]
        · simp only [diag, diagonal_apply_eq, if_neg hi, Matrix.sum_apply]
          exact (Finset.sum_eq_zero fun j hj => by
            have hji : j ≠ i := fun e => hi (e ▸ hj)
            simp [Matrix.single, hji]).symm
      · simp only [diag, diagonal_apply_ne _ hij, Matrix.sum_apply]
        exact (Finset.sum_eq_zero fun k _ => by
          by_cases hik : i = k
          · subst k
            simp [Matrix.single, hij]
          · simp [Matrix.single, Ne.symm hik]).symm
    rw [hs, hsum]
    simp [hτone, div_eq_mul_inv]
  have hdiagR (s : Finset (Fin n)) : (τ (diag s)).re = (s.card : ℝ) / (n : ℝ) := by
    rw [hdiag, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
      Complex.ofReal_re]
  have hHerm : e.IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr he.isSelfAdjoint
  let α := Unitary.conjStarAlgAut ℂ _ hHerm.eigenvectorUnitary
  let v := fun i => (hHerm.eigenvalues i : ℂ)
  have hspec : e = α (diagonal v) := hHerm.spectral_theorem
  have hdiagproj : IsStarProjection (diagonal v) := by
    rw [hspec] at he
    simpa using he.map α.symm
  have hv (i : Fin n) : v i = 0 ∨ v i = 1 := by
    have hp : diagonal v * diagonal v = diagonal v := hdiagproj.isIdempotentElem
    rw [diagonal_mul_diagonal] at hp
    have hi := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A i i) hp
    simp only [diagonal_apply_eq] at hi
    have hz : v i * (v i - 1) = 0 := by rw [mul_sub, hi, mul_one, sub_self]
    exact (mul_eq_zero.mp hz).imp id sub_eq_zero.mp
  let s := Finset.univ.filter fun i => v i = 1
  have hs : diagonal v = diag s := by
    apply congrArg diagonal
    funext i
    rcases hv i with hi | hi
    · simp [s, hi]
    · simp [s, hi]
  have hα (A : Matrix (Fin n) (Fin n) ℂ) : τ (α A) = τ A := by
    change τ ((↑hHerm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) * A *
      star (↑hHerm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)) = τ A
    rw [hτ, ← mul_assoc, Unitary.coe_star_mul_self, one_mul]
  have hsn : (s.card : ℝ) ≤ t * n := by
    rw [hspec, hs, hα, hdiagR] at hte
    exact (div_le_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).mp hte
  let k := ⌊t * (n : ℝ)⌋₊
  have hsk : s.card ≤ k := (Nat.le_floor_iff (by positivity)).mpr hsn
  have hkn : k ≤ n := Nat.floor_le_of_le (by nlinarith : t * (n : ℝ) ≤ n)
  have hcard : (Finset.univ \ s : Finset (Fin n)).card = n - s.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ, Fintype.card_fin]
  obtain ⟨d, hd, hdk⟩ := Finset.exists_subset_card_eq
    (show k - s.card ≤ (Finset.univ \ s : Finset (Fin n)).card by rw [hcard]; omega)
  let w := s ∪ d
  have hdisj : Disjoint s d := Finset.disjoint_left.mpr
    fun i hi hid => (Finset.mem_sdiff.mp (hd hid)).2 hi
  have hwk : w.card = k := by
    dsimp [w]
    rw [Finset.card_union_of_disjoint hdisj, hdk]
    omega
  have hproj : IsStarProjection (diag w) := by
    constructor
    · change diag w * diag w = diag w
      simp only [diag, diagonal_mul_diagonal]
      apply congrArg diagonal
      funext i
      split <;> simp [*]
    · change star (diag w) = diag w
      rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
      apply congrArg diagonal
      funext i
      split <;> simp [*]
  refine ⟨α (diag w), hproj.map α.toStarAlgHom, ?_, ?_, ?_⟩
  · rw [hspec, hs, ← map_mul]
    apply congrArg α
    simp only [diag, diagonal_mul_diagonal]
    apply congrArg diagonal
    funext i
    by_cases hi : i ∈ s
    · have hi' : i ∈ w := Finset.mem_union_left _ hi
      simp [hi, hi']
    · simp [hi]
  · rw [hα, hdiagR, hwk]
    exact (div_le_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).mpr (Nat.floor_le (by positivity))
  · rw [hα, hdiagR, hwk]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    apply (le_div_iff₀ hn').mpr
    have hk : t * (n : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have heq : (t - 1 / (n : ℝ)) * n = t * n - 1 := by field_simp
    rw [heq]
    linarith

theorem trace_cut (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (R : StarSubalgebra ℂ (E →L[ℂ] E)) (F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E)
    (hΩ : ‖Ω‖ = 1) (htr : ∀ x ∈ R, ∀ y ∈ R, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ)
    (hF : Monotone F)
    (hFm : ∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ))
    (hR : Set.centralizer (Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E)))) = R)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ f ∈ R, IsStarProjection f ∧ ⟪f Ω, Ω⟫_ℂ = (t : ℂ) := by
  let O := E →L[ℂ] E
  let τ : O → ℂ := fun x => ⟪x Ω, Ω⟫_ℂ
  have hFR (j : ℕ) : F j ≤ R := by
    intro x hx
    change x ∈ (R : Set O)
    rw [← hR]
    exact Set.subset_centralizer_centralizer (Set.mem_iUnion.mpr ⟨j, hx⟩)
  let C (j : ℕ) := {p : O // p ∈ F j ∧ IsStarProjection p ∧
    (τ p).re ≤ t ∧ t - 1 / (max 1 (j : ℝ)) ≤ (τ p).re}
  have hnext : ∀ j (p : C j), ∃ q : C (j + 1), p.1 ≤ q.1 := by
    intro j p
    obtain ⟨n, hjn, ⟨φ⟩⟩ := hFm (j + 1)
    have hn : 0 < n := by omega
    let ψ := (F (j + 1)).subtype.comp φ.symm.toStarAlgHom
    let matrixTrace := τ ∘ ψ
    let p' : F (j + 1) := ⟨p.1, hF (Nat.le_succ j) p.2.1⟩
    let e := φ p'
    have he : IsStarProjection e :=
      (show IsStarProjection p' from
        ⟨Subtype.ext p.2.2.1.isIdempotentElem, Subtype.ext p.2.2.1.isSelfAdjoint.star_eq⟩).map
          φ.toStarAlgHom
    have hψe : ψ e = p.1 := congrArg Subtype.val (φ.symm_apply_apply p')
    have hc (A B : Matrix (Fin n) (Fin n) ℂ) : matrixTrace (A * B) = matrixTrace (B * A) := by
      change τ (ψ (A * B)) = τ (ψ (B * A))
      rw [map_mul, map_mul]
      exact htr _ (hFR _ (φ.symm A).2) _ (hFR _ (φ.symm B).2)
    have ha (A B : Matrix (Fin n) (Fin n) ℂ) : matrixTrace (A + B) = matrixTrace A + matrixTrace B := by
      change τ (ψ (A + B)) = τ (ψ A) + τ (ψ B)
      rw [map_add]
      exact inner_add_left _ _ _
    have hz : matrixTrace 0 = 0 := by change τ (ψ 0) = 0; rw [map_zero]; simp [τ]
    have ho : matrixTrace 1 = 1 := by
      change τ (ψ 1) = 1
      rw [map_one]
      simp [τ, inner_self_eq_norm_sq_to_K, hΩ]
    obtain ⟨f, hf, hef, hft, htf⟩ := matrix_extension hn matrixTrace hc ha hz ho e he t ht ht'
      (by simpa only [matrixTrace, Function.comp_apply, hψe] using p.2.2.2.1)
    let q := ψ f
    have hq : IsStarProjection q := hf.map ψ
    have hmul : p.1 * q = p.1 := by
      simpa only [map_mul, hψe] using congrArg ψ hef
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hjn' : (↑(j + 1) : ℝ) ≤ n := by exact_mod_cast hjn
    have hd : max 1 (↑(j + 1) : ℝ) ≤ n := max_le (by exact_mod_cast (show 1 ≤ n by omega)) hjn'
    refine ⟨⟨q, (φ.symm f).2, hq, hft, ?_⟩,
      (p.2.2.1.le_iff_mul_eq_left hq).mpr hmul⟩
    exact (sub_le_sub_left (one_div_le_one_div_of_le (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hd) _).trans htf

  let p0 : C 0 := ⟨0, (F 0).zero_mem, IsStarProjection.zero _, by
    simpa [τ] using ht, by simp [τ]; linarith⟩
  let p : (j : ℕ) → C j := Nat.rec p0 (fun j p => Classical.choose (hnext j p))
  let a : ℕ → O := fun j => (p j).1
  have hamono : Monotone a := monotone_nat_of_le_succ fun j => Classical.choose_spec (hnext j (p j))
  have hap (j : ℕ) : IsStarProjection (a j) := (p j).2.2.1
  let ω := hyperfilter ℕ
  have hω : (ω : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨b, hb, _, hlim, _⟩ := Kadison.ProjectionChains.monotone_ultralimit ω hω a hap hamono
  have hlim' (x y : E) : Tendsto (fun j => ⟪a j x, y⟫_ℂ) (ω : Filter ℕ) (𝓝 ⟪b x, y⟫_ℂ) := by
    have h := ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mp hlim x y
    simpa only [RCLike.star_def, inner_conj_symm, ContinuousLinearMapWOT.ofCLM_apply] using h.star
  have hbR : b ∈ R := by
    change b ∈ (R : Set O)
    rw [← hR]
    intro x hx
    exact (Kadison.WeakOperatorLimit.intertwine hlim' x x
      (Eventually.of_forall fun j => hx _ (Set.mem_iUnion.mpr ⟨j, (p j).2.1⟩))).symm
  refine ⟨b, hbR, hb, ?_⟩
  have hlow : Tendsto (fun j : ℕ => t - 1 / max 1 (j : ℝ)) atTop (𝓝 t) := by
    have htop : Tendsto (fun j : ℕ => max 1 (j : ℝ)) atTop atTop :=
      tendsto_atTop_mono (fun j => le_max_right _ _) tendsto_natCast_atTop_atTop
    simpa only [one_div, sub_zero, Function.comp_apply] using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp htop)
  have htrace : Tendsto (fun j => (τ (a j)).re) (ω : Filter ℕ) (𝓝 t) :=
    (hlow.mono_left hω).squeeze tendsto_const_nhds (fun j => (p j).2.2.2.2)
      (fun j => (p j).2.2.2.1)
  have hre : (τ b).re = t :=
    tendsto_nhds_unique ((Complex.continuous_re.tendsto _).comp (hlim' Ω Ω)) htrace
  have hreal : star (τ b) = τ b := by
    change (starRingEnd ℂ) ⟪b Ω, Ω⟫_ℂ = ⟪b Ω, Ω⟫_ℂ
    calc
      _ = ⟪Ω, b Ω⟫_ℂ := inner_conj_symm Ω (b Ω)
      _ = ⟪b.adjoint Ω, Ω⟫_ℂ := (adjoint_inner_left b Ω Ω).symm
      _ = _ := by rw [← star_eq_adjoint, hb.isSelfAdjoint.star_eq]
  apply Complex.ext
  · simpa only [Complex.ofReal_re] using hre
  · have hi := congrArg Complex.im hreal
    simp only [Complex.star_def, Complex.conj_im] at hi
    simpa only [Complex.ofReal_im] using (show (τ b).im = 0 by linarith)

end

end OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4


theorem OMA.solution : OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H3_R1.H4 := by
  exact OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4.trace_cut
