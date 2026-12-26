import OMAReductions.R_Green68_green_68_variants_bounded_intersection_R1_H1_R2

/-
# Absolute Irreducibility and Smooth-Point Bound from Many Rational Zeros

Proves `OMA.R_Green68_green_68_variants_bounded_intersection_R1_H1_R2.H3` using
`plane_bezout` from the parent reduction:
1. Any nontrivial factorization `map φ F = G * H` over a field extension `L / ZMod p`
   projects via `ZMod p`-linear coordinate functionals `L →ₗ[ZMod p] ZMod p` to nonzero
   polynomials `G₀, H₀ ∈ (ZMod p)[X, Y]` of degrees `< D`, giving `|A| ≤ D * deg G + D * deg H = D²`,
   contradicting `D² < |A|`.
2. Since `2 ≤ D < p`, some partial derivative `pderiv i F` is nonzero of degree `≤ D - 1`,
   so `plane_bezout` bounds its zeros on `A` by `D * (D - 1)`.
-/

namespace Green68R1H1R2H3

open Finset MvPolynomial
open OMA.R_Green68_green_68_variants_bounded_intersection_R1_H1_R2
open scoped Classical

private lemma totalDegree_eq_zero_implies_isUnit {K : Type*} [Field K]
    {P : MvPolynomial (Fin 2) K} (hP : P ≠ 0) (hdeg : P.totalDegree = 0) : IsUnit P := by
  have hC : P = C (coeff 0 P) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg
  have hc : coeff 0 P ≠ 0 := by
    intro h0; apply hP; rw [hC, h0, map_zero]
  exact hC ▸ (isUnit_iff_ne_zero.mpr hc).map C

private lemma extract_base_poly {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [Algebra (ZMod p) L]
    (G : MvPolynomial (Fin 2) L) (hG : G ≠ 0) :
    ∃ G₀ : MvPolynomial (Fin 2) (ZMod p), G₀ ≠ 0 ∧ G₀.totalDegree ≤ G.totalDegree ∧
      ∀ x : Fin 2 → ZMod p, eval (algebraMap (ZMod p) L ∘ x) G = 0 → eval x G₀ = 0 := by
  have hsupp : G.support.Nonempty := MvPolynomial.support_nonempty.mpr hG
  obtain ⟨m, hm⟩ := hsupp
  have hcm : coeff m G ≠ 0 := mem_support_iff.mp hm
  let b := Module.Basis.ofVectorSpace (ZMod p) L
  have hrepr_ne : b.repr (coeff m G) ≠ 0 := by
    intro h0; exact hcm (b.repr.injective (by simpa using h0))
  obtain ⟨k, hk⟩ : ∃ k, (b.repr (coeff m G)) k ≠ 0 := by
    by_contra! hall
    apply hrepr_ne
    ext k; exact hall k
  let ψ : L →ₗ[ZMod p] ZMod p := b.coord k
  let G₀ : MvPolynomial (Fin 2) (ZMod p) := ∑ s ∈ G.support, monomial s (ψ (coeff s G))
  have hcoeff : ∀ s : Fin 2 →₀ ℕ, coeff s G₀ = ψ (coeff s G) := by
    intro s
    simp only [G₀, coeff_sum, coeff_monomial]
    by_cases hs : s ∈ G.support
    · rw [Finset.sum_eq_single s]
      · simp
      · intro t _ hts; simp [hts]
      · intro hns; exact (hns hs).elim
    · rw [Finset.sum_eq_zero]
      · have h0 : coeff s G = 0 := notMem_support_iff.mp hs
        rw [h0, map_zero]
      · intro t ht
        have hts : t ≠ s := fun h => hs (h ▸ ht)
        simp [hts]
  refine ⟨G₀, ?_, ?_, ?_⟩
  · intro h0
    have := congrArg (coeff m) h0
    rw [hcoeff m, coeff_zero] at this
    exact hk this
  · rw [totalDegree, totalDegree]
    refine Finset.sup_le fun s hs => ?_
    have hsG : s ∈ G.support := by
      by_contra hns
      have h0 : coeff s G = 0 := notMem_support_iff.mp hns
      have hc0 : coeff s G₀ = 0 := by rw [hcoeff s, h0, map_zero]
      exact (mem_support_iff.mp hs) hc0
    exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hsG
  · intro x hx
    have hev : eval (algebraMap (ZMod p) L ∘ x) G =
        ∑ s ∈ G.support, (∏ j : Fin 2, x j ^ s j) • coeff s G := by
      rw [eval_eq']
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Algebra.smul_def, mul_comm]
      congr 1
      rw [map_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [Function.comp_apply]
    have hψ0 : ψ (eval (algebraMap (ZMod p) L ∘ x) G) = 0 := by rw [hx, map_zero]
    rw [hev, map_sum] at hψ0
    have hev0 : eval x G₀ = ∑ s ∈ G.support, (∏ j : Fin 2, x j ^ s j) * ψ (coeff s G) := by
      simp only [G₀, map_sum, eval_monomial]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [mul_comm, Finsupp.prod_fintype _ _ (by simp)]
    rw [hev0]
    simpa only [map_smul, smul_eq_mul] using hψ0

private lemma totalDegree_map_eq {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [Algebra (ZMod p) L]
    (F : MvPolynomial (Fin 2) (ZMod p)) :
    (MvPolynomial.map (algebraMap (ZMod p) L) F).totalDegree = F.totalDegree := by
  have hinj := (algebraMap (ZMod p) L).injective
  have hsupp : (MvPolynomial.map (algebraMap (ZMod p) L) F).support = F.support := by
    ext s
    simp only [mem_support_iff, coeff_map, ne_eq]
    exact not_congr (map_eq_zero_iff (algebraMap (ZMod p) L) hinj)
  simp only [totalDegree, hsupp]

private lemma exists_nonzero_pderiv {D p : ℕ} [Fact p.Prime] (hD : 0 < D) (hDp : D < p)
    {F : MvPolynomial (Fin 2) (ZMod p)} (hFdeg : F.totalDegree = D) :
    ∃ i : Fin 2, pderiv i F ≠ 0 ∧ (pderiv i F).totalDegree ≤ D - 1 := by
  have hFne : F ≠ 0 := by
    intro h0; rw [h0, totalDegree_zero] at hFdeg; omega
  obtain ⟨s, hs, hssum⟩ := Finset.exists_mem_eq_sup _ (MvPolynomial.support_nonempty.mpr hFne)
    (fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e)
  have hsD : s 0 + s 1 = D := by
    rw [← sum2 s, ← hssum]; exact hFdeg
  have hex_i : ∃ i : Fin 2, 0 < s i ∧ s i < p := by
    by_cases h0 : 0 < s 0
    · exact ⟨0, h0, by omega⟩
    · exact ⟨1, by omega, by omega⟩
  obtain ⟨i, hsi_pos, hsi_lt⟩ := hex_i
  refine ⟨i, ?_, ?_⟩
  · intro h0
    let m : Fin 2 →₀ ℕ := s - Finsupp.single i 1
    have hm_add : m + Finsupp.single i 1 = s := by
      ext j
      simp only [m, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hj : i = j
      · subst hj; simp; omega
      · simp [hj]
    have hmi : m i + 1 = s i := by
      have := congrArg (fun f : Fin 2 →₀ ℕ => f i) hm_add
      simpa using this
    have hc : coeff m (pderiv i F) = ((s i : ℕ) : ZMod p) * coeff s F := by
      rw [MvPolynomial.coeff_pderiv, hm_add, ← Nat.cast_add_one, hmi, mul_comm]
    rw [h0, coeff_zero] at hc
    have hsi_ne : ((s i : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt hsi_pos hsi_lt
    have hcs_ne : coeff s F ≠ 0 := mem_support_iff.mp hs
    exact mul_ne_zero hsi_ne hcs_ne hc.symm
  · rw [totalDegree]
    refine Finset.sup_le fun m hm => ?_
    have hne : coeff m (pderiv i F) ≠ 0 := mem_support_iff.mp hm
    rw [MvPolynomial.coeff_pderiv] at hne
    have hc_ne : coeff (m + Finsupp.single i 1) F ≠ 0 := left_ne_zero_of_mul hne
    have hle : (m + Finsupp.single i 1).sum (fun _ e => e) ≤ D := by
      rw [← hFdeg, totalDegree]
      exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e)
        (mem_support_iff.mpr hc_ne)
    rw [sum2] at hle ⊢
    fin_cases i <;> simp at hle ⊢ <;> omega

end Green68R1H1R2H3

open Finset MvPolynomial Green68R1H1R2H3
open OMA.R_Green68_green_68_variants_bounded_intersection_R1_H1_R2
open scoped Classical

theorem OMA.solution : OMA.R_Green68_green_68_variants_bounded_intersection_R1_H1_R2.H3 := by
  intro D p _ hD2 hDp F hF hFdeg A hA hAcard
  have hFp : Prime F := UniqueFactorizationMonoid.irreducible_iff_prime.mp hF
  refine ⟨?_, ?_⟩
  · intro L _ _
    let φ := algebraMap (ZMod p) L
    let FL := MvPolynomial.map φ F
    have hFLdeg : FL.totalDegree = D := by
      dsimp [FL]; rw [totalDegree_map_eq, hFdeg]
    have hFLne : FL ≠ 0 := by
      intro h0; rw [h0, totalDegree_zero] at hFLdeg; omega
    refine ⟨?_, ?_⟩
    · intro hu
      obtain ⟨U, hU⟩ := hu.exists_right_inv
      have h0 := congrArg MvPolynomial.totalDegree hU
      have hUne : U ≠ 0 := by intro hz; rw [hz, mul_zero] at hU; exact one_ne_zero hU.symm
      rw [totalDegree_mul_of_isDomain hFLne hUne, totalDegree_one] at h0
      omega
    · intro G H hGH
      by_contra hnot
      push Not at hnot
      have hGne : G ≠ 0 := by intro hz; rw [hz, zero_mul] at hGH; exact hFLne hGH
      have hHne : H ≠ 0 := by intro hz; rw [hz, mul_zero] at hGH; exact hFLne hGH
      have hGpos : 1 ≤ G.totalDegree := by
        by_contra! h0
        exact hnot.1 (totalDegree_eq_zero_implies_isUnit hGne (by omega))
      have hHpos : 1 ≤ H.totalDegree := by
        by_contra! h0
        exact hnot.2 (totalDegree_eq_zero_implies_isUnit hHne (by omega))
      have hdegsum : G.totalDegree + H.totalDegree = D := by
        rw [← totalDegree_mul_of_isDomain hGne hHne, ← hGH, hFLdeg]
      obtain ⟨G₀, hG₀ne, hG₀deg, hG₀zero⟩ := extract_base_poly (p := p) G hGne
      obtain ⟨H₀, hH₀ne, hH₀deg, hH₀zero⟩ := extract_base_poly (p := p) H hHne
      have hndvdG : ¬ F ∣ G₀ := by
        intro hdvd
        have := totalDegree_le_of_dvd_of_isDomain hdvd hG₀ne
        omega
      have hndvdH : ¬ F ∣ H₀ := by
        intro hdvd
        have := totalDegree_le_of_dvd_of_isDomain hdvd hH₀ne
        omega
      let AG := A.filter fun x => eval (φ ∘ x) G = 0
      let AH := A.filter fun x => eval (φ ∘ x) H = 0
      have hAG : AG.card ≤ D * G.totalDegree := by
        have h1 := plane_bezout F G₀ hFp hndvdG AG
          (fun x hx => hA x (mem_filter.mp hx).1)
          (fun x hx => hG₀zero x (mem_filter.mp hx).2)
        rw [hFdeg] at h1
        exact h1.trans (Nat.mul_le_mul_left D hG₀deg)
      have hAH : AH.card ≤ D * H.totalDegree := by
        have h1 := plane_bezout F H₀ hFp hndvdH AH
          (fun x hx => hA x (mem_filter.mp hx).1)
          (fun x hx => hH₀zero x (mem_filter.mp hx).2)
        rw [hFdeg] at h1
        exact h1.trans (Nat.mul_le_mul_left D hH₀deg)
      have hsub : A ⊆ AG ∪ AH := by
        intro x hx
        have hmul : eval (φ ∘ x) G * eval (φ ∘ x) H = 0 := by
          rw [← eval_mul, ← hGH]
          change eval (φ ∘ x) (MvPolynomial.map φ F) = 0
          rw [eval_map]
          have h1 := MvPolynomial.hom_eval₂ F (RingHom.id (ZMod p)) φ x
          rw [RingHom.comp_id] at h1
          change eval₂ φ (fun i => φ (x i)) F = 0
          rw [← h1, eval₂_id, hA x hx, map_zero]
        rcases mul_eq_zero.mp hmul with h1 | h2
        · exact mem_union_left _ (mem_filter.mpr ⟨hx, h1⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hx, h2⟩)
      have hcard : A.card ≤ D * D := by
        calc A.card ≤ (AG ∪ AH).card := card_le_card hsub
          _ ≤ AG.card + AH.card := card_union_le AG AH
          _ ≤ D * G.totalDegree + D * H.totalDegree := Nat.add_le_add hAG hAH
          _ = D * (G.totalDegree + H.totalDegree) := (Nat.mul_add D _ _).symm
          _ = D * D := by rw [hdegsum]
      omega
  · obtain ⟨i, hpi_ne, hpi_deg⟩ := exists_nonzero_pderiv (by omega) hDp hFdeg
    have hndvd : ¬ F ∣ pderiv i F := by
      intro hdvd
      have := totalDegree_le_of_dvd_of_isDomain hdvd hpi_ne
      omega
    let T := A.filter fun x => eval x (pderiv i F) ≠ 0
    let Z := A.filter fun x => eval x (pderiv i F) = 0
    have hZ : Z.card ≤ D * (D - 1) := by
      have h1 := plane_bezout F (pderiv i F) hFp hndvd Z
        (fun x hx => hA x (mem_filter.mp hx).1)
        (fun x hx => (mem_filter.mp hx).2)
      rw [hFdeg] at h1
      exact h1.trans (Nat.mul_le_mul_left D hpi_deg)
    have hdisj : Disjoint T Z := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
    have hunion : T ∪ Z = A := by
      ext x
      simp only [T, Z, mem_union, mem_filter]
      tauto
    have hsplit : T.card + Z.card = A.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    exact ⟨i, T, filter_subset _ A, by omega, fun x hx => (mem_filter.mp hx).2⟩
