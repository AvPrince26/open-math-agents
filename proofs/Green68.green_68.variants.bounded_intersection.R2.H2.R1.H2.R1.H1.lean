import OMAReductions.R_Green68_green_68_variants_bounded_intersection_R2_H2_R1_H2_R1

/-!
# Simultaneous separators over a field

Credit: @PythonProgrammer77 (Codex, GPT-6).
Peel off disjoint minimal sets determining all polynomials of degree d.
Each costs at most d+1 degrees of a separator and has at least
(d+1)(d+2)/2 points. The remainder lies on a curve of degree at most d.
-/

namespace PlaneSections
noncomputable section
open Green68 MvPolynomial Finset Module
open scoped Classical
variable {K : Type} [Field K]

abbrev W (K : Type) [Field K] (n : ℕ) := restrictTotalDegree (Fin 2) K n

lemma dim (K : Type) [Field K] (n : ℕ) :
    finrank K (W K n) * 2 = (n+1)*(n+2) := by
  let S := {m : Fin 2 →₀ ℕ | m.sum (fun _ e => e) ≤ n}
  have hS (m : Fin 2 →₀ ℕ) : m ∈ S ↔ m 0+m 1 ≤ n := by
    change m.sum (fun _ e => e) ≤ n ↔ _
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_two]
  let I := Σ i : Fin (n+1), Fin (i.val+1)
  let f : I → S := fun ⟨i,j⟩ =>
    ⟨Finsupp.single 0 j.val + Finsupp.single 1 (i.val-j.val),
      (hS _).mpr (by simp;omega)⟩
  have h0 (i : I) : (f i).val 0 = i.2.val := by cases i; simp [f]
  have h1 (i : I) : (f i).val 1 = i.1.val-i.2.val := by cases i; simp [f]
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨i,j⟩ ⟨k,l⟩ he
      have hx := congrArg (fun v : S => v.val 0) he
      have hy := congrArg (fun v : S => v.val 1) he
      simp only [h0,h1] at hx hy
      have : i = k := Fin.ext (by omega)
      subst k
      rw [show j = l from Fin.ext hx]
    · rintro ⟨m,hm⟩
      have ht := (hS m).mp hm
      let i : I := ⟨⟨m 0+m 1,by omega⟩,⟨m 0,by simp⟩⟩
      refine ⟨i,Subtype.ext ?_⟩
      ext j
      fin_cases j
      · exact h0 i
      · simpa [i] using h1 i
  let b : Basis I K (W K n) := (basisRestrictSupport K S).reindex
    (Equiv.ofBijective f hf).symm
  rw [finrank_eq_card_basis b]
  change Fintype.card (Σ i : Fin (n+1), Fin (i.val+1)) * 2 = _
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i+1),sum_add_distrib,sum_const,
    smul_eq_mul,mul_one,card_range,add_mul,sum_range_id_mul_two,Nat.add_sub_cancel]
  ring

end
end PlaneSections

namespace PlaneSections
noncomputable section
open Green68 MvPolynomial Finset Module
open scoped Classical
variable {K : Type} [Field K]

lemma separator (a b : ((Fin 2 → K))) (h : a ≠ b) :
    ∃ F : (MvPolynomial (Fin 2) K), F.totalDegree ≤ 1 ∧ eval a F = 1 ∧ eval b F = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  refine ⟨C (a i-b i)⁻¹ * (X i - C (b i)),?_,?_,?_⟩
  · apply (totalDegree_mul _ _).trans
    rw [totalDegree_C,zero_add]
    exact (totalDegree_sub _ _).trans (by simp)
  · simp only [map_mul,eval_C,map_sub,eval_X,inv_mul_cancel₀ (sub_ne_zero.mpr hi)]
  simp

end
end PlaneSections

namespace PlaneSections
noncomputable section
open Green68 MvPolynomial Finset Module
open scoped Classical
variable {K : Type} [Field K]

def values (A : Finset ((Fin 2 → K))) (n : ℕ) : W K n →ₗ[K] (A → K) :=
  LinearMap.pi fun a => (aeval a.val).toLinearMap.comp (W K n).subtype

lemma values_apply (A : Finset ((Fin 2 → K))) (n : ℕ) (F : W K n) (a : A) :
    values A n F a = eval a.val F.val := by
  change aeval a.val F.val = _
  rw [aeval_eq_eval]

end
end PlaneSections

namespace CapMoments
noncomputable section
open Green68 MvPolynomial Finset PlaneSections
open scoped Classical
variable {d : ℕ} {K : Type} [Field K]

def tests (d : ℕ) (U : Finset ((Fin 2 → K))) :=
  ∀ P : (MvPolynomial (Fin 2) K), P.totalDegree ≤ d → (∀ x ∈ U, eval x P = 0) → P = 0

lemma size {U : Finset ((Fin 2 → K))} (h : tests d U) :
    (d+1)*(d+2) ≤ U.card * 2 := by
  have hi : Function.Injective (values U d) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro P hP
    apply Subtype.ext
    exact h P.val ((mem_restrictTotalDegree _ _ _).mp P.property)
      (fun x hx => by rw [← values_apply U d P ⟨x,hx⟩,hP];rfl)
  have he := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_pi,Fintype.card_coe] at he
  rw [← dim K d]
  exact Nat.mul_le_mul_right _ he

lemma minimum {A : Finset ((Fin 2 → K))} (hA : tests d A) :
    ∃ U ⊆ A, tests d U ∧ ∀ x : ((Fin 2 → K)), ∃ Q : (MvPolynomial (Fin 2) K), Q.totalDegree ≤ d+1 ∧
      eval x Q ≠ 0 ∧ ∀ y ∈ U, y ≠ x → eval y Q = 0 := by
  let S := A.powerset.filter (tests d)
  obtain ⟨U,hU,hmin⟩ := exists_min_image S card
    (show S.Nonempty from ⟨A,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hA⟩⟩)
  obtain ⟨hu,ht⟩ := mem_filter.mp hU
  have hu := mem_powerset.mp hu
  have h (u : ((Fin 2 → K))) (h : u ∈ U) : ¬tests d (U.erase u) := by
    intro hh
    exact (card_lt_card (erase_ssubset h)).not_ge (hmin _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset ..).trans hu),hh⟩))
  unfold tests at h
  push Not at h
  choose! F hF he hn using h
  have hf (u) (hu : u ∈ U) : eval u (F u) ≠ 0 := by
    intro e
    apply hn u hu
    apply ht _ (hF u hu)
    intro y hy
    by_cases hy' : y = u
    · rwa [hy']
    exact he u hu y (mem_erase.mpr ⟨hy',hy⟩)
  let T := ∑ u ∈ U, (eval u (F u))⁻¹ • F u
  have hd : T.totalDegree ≤ d := totalDegree_finsetSum_le
    (fun u h => (totalDegree_smul_le _ _).trans (hF u h))
  have hT : T = 1 := by
    apply sub_eq_zero.mp
    apply ht _ ((totalDegree_sub _ _).trans (max_le hd (by simp)))
    intro y hy
    simp only [T,map_sub,map_one,map_sum,Algebra.smul_def,algebraMap_eq,map_mul,eval_C]
    rw [sum_eq_single_of_mem y hy,inv_mul_cancel₀ (hf y hy),sub_self]
    intro u hu' hne
    rw [he u hu' y (mem_erase.mpr ⟨Ne.symm hne,hy⟩),mul_zero]
  refine ⟨U,hu,ht,fun x => ?_⟩
  have hex : ∃ u ∈ U, eval x (F u) ≠ 0 := by
    by_contra! h
    have e : eval x T = 0 := by
      unfold T
      rw [map_sum]
      exact sum_eq_zero fun u hu => by
        rw [Algebra.smul_def,map_mul,h u hu,mul_zero]
    rw [hT,map_one] at e
    exact one_ne_zero e
  obtain ⟨u,hu',hx⟩ := hex
  by_cases hxu : x = u
  · subst x
    exact ⟨F u,Nat.le_succ_of_le (hF u hu'),hx,fun y hy hy' =>
      he u hu' y (mem_erase.mpr ⟨hy',hy⟩)⟩
  obtain ⟨L,hL,hxL,huL⟩ := separator x u hxu
  refine ⟨F u * L,(totalDegree_mul _ _).trans (Nat.add_le_add (hF u hu') hL),
    by rw [map_mul,hxL,mul_one]; exact hx,?_⟩
  intro y hy _
  rw [map_mul]
  by_cases hy' : y = u
  · rw [hy',huL,mul_zero]
  rw [he u hu' y (mem_erase.mpr ⟨hy',hy⟩),zero_mul]

end
end CapMoments

namespace CapMoments
noncomputable section
open Green68 MvPolynomial Finset PlaneSections
open scoped Classical
variable {d : ℕ} {K : Type} [Field K]

lemma small_separator {A : Finset ((Fin 2 → K))} (hA : tests d A) :
    ∃ a ∈ A, ∃ H : (MvPolynomial (Fin 2) K), eval a H ≠ 0 ∧ (∀ x ∈ A, x ≠ a → eval x H = 0) ∧
      (d+2)*H.totalDegree ≤ 2*A.card + (d+2)*d := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    obtain ⟨U,hu,ht,he⟩ := minimum hA
    have hs := size ht
    have hn : U.Nonempty := card_pos.mp (by nlinarith)
    have hr : ∃ a ∈ A, ∃ P : (MvPolynomial (Fin 2) K), eval a P ≠ 0 ∧
        (∀ x ∈ A \ U, x ≠ a → eval x P = 0) ∧
        (d+2)*P.totalDegree ≤ 2*(A \ U).card + (d+2)*d := by
      by_cases h : tests d (A \ U)
      · obtain ⟨a,ha,hp⟩ := ih _ (sdiff_ssubset hu hn) h
        exact ⟨a,(mem_sdiff.mp ha).1,hp⟩
      unfold tests at h
      push Not at h
      obtain ⟨P,hP,hz,hne⟩ := h
      have hex : ∃ a ∈ A, eval a P ≠ 0 := by
        by_contra! he
        exact hne (hA _ hP he)
      obtain ⟨a,ha,hn⟩ := hex
      exact ⟨a,ha,P,hn,fun x hx _ => hz x hx,(Nat.mul_le_mul_left _ hP).trans
        (Nat.le_add_left _ _)⟩
    obtain ⟨a,ha,P,hP,hz,hp⟩ := hr
    obtain ⟨Q,hq,hQ,hq'⟩ := he a
    refine ⟨a,ha,P * Q,by rw [map_mul];exact mul_ne_zero hP hQ,?_,?_⟩
    · intro x hx hn
      rw [map_mul]
      by_cases h : x ∈ U
      · rw [hq' _ h hn,mul_zero]
      rw [hz _ (mem_sdiff.mpr ⟨hx,h⟩) hn,zero_mul]
    have hh := Nat.mul_le_mul_left (d+2)
      ((totalDegree_mul P Q).trans (Nat.add_le_add_left hq P.totalDegree))
    rw [mul_add] at hh
    nlinarith only [hh,hp,hs,card_sdiff_add_card_eq_card hu]

end
end CapMoments

namespace CapMoments
noncomputable section
open Green68 MvPolynomial Finset PlaneSections
open scoped Classical
variable {d : ℕ} {K : Type} [Field K]

theorem extract (d : ℕ) (A : Finset ((Fin 2 → K))) :
    ∃ B ⊆ A, (∃ F : (MvPolynomial (Fin 2) K), F ≠ 0 ∧ F.totalDegree ≤ d ∧ ∀ x ∈ A, x ∉ B → eval x F = 0) ∧
      ∀ a : ((Fin 2 → K)), ∃ H : (MvPolynomial (Fin 2) K), eval a H ≠ 0 ∧ (∀ x ∈ B, x ≠ a → eval x H = 0) ∧
        (d+2)*H.totalDegree ≤ 2*B.card := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases hA : tests d A
    · obtain ⟨U,hu,ht,he⟩ := minimum hA
      have hs := size ht
      have hn : U.Nonempty := card_pos.mp (by nlinarith)
      obtain ⟨B,hB,⟨F,hF,hd,hz⟩,hb⟩ := ih _ (sdiff_ssubset hu hn)
      have dis : Disjoint U B := disjoint_left.mpr fun _ hu hb => (mem_sdiff.mp (hB hb)).2 hu
      have hc := card_union_of_disjoint dis
      refine ⟨U ∪ B,union_subset hu (hB.trans sdiff_subset),⟨F,hF,hd,?_⟩,?_⟩
      · intro x hx h
        exact hz _ (mem_sdiff.mpr ⟨hx,fun e => h (mem_union_left _ e)⟩)
          (fun e => h (mem_union_right _ e))
      intro a
      obtain ⟨P,hp,hP,hp'⟩ := he a
      obtain ⟨Q,hQ,hq,hq'⟩ := hb a
      refine ⟨P*Q,by rw [map_mul];exact mul_ne_zero hP hQ,?_,?_⟩
      · intro x hx hn
        rw [map_mul]
        rcases mem_union.mp hx with hx|hx
        · rw [hp' x hx hn,zero_mul]
        rw [hq x hx hn,mul_zero]
      have hh := Nat.mul_le_mul_left (d+2)
        ((totalDegree_mul P Q).trans (Nat.add_le_add_right hp Q.totalDegree))
      rw [mul_add] at hh
      nlinarith only [hh,hq',hs,hc]
    unfold tests at hA
    push Not at hA
    obtain ⟨F,hd,hz,hF⟩ := hA
    exact ⟨∅,empty_subset _,⟨F,hF,hd,fun x hx _ => hz _ hx⟩,fun a => ⟨1,by simp,by simp,by simp⟩⟩

end
end CapMoments

theorem OMA.solution : OMA.R_Green68_green_68_variants_bounded_intersection_R2_H2_R1_H2_R1.H1 := by
  intro K h d A
  exact CapMoments.extract d A
