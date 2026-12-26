import OMAStatements.S_mo_431114

namespace OMA.P_mo_431114

open OMA.S_mo_431114
open scoped Topology unitInterval

/-! ## Section 0: The witness polynomial and its basic evaluations -/

noncomputable local instance instTopCP2 : TopologicalSpace ComplexProjectivePlane :=
  TopologicalSpace.coinduced (Projectivization.mk' ℂ) inferInstance


lemma mk_prime_surjective (x : ComplexProjectivePlane) :
    ∃ v : {v : Fin 3 → ℂ // v ≠ 0}, Projectivization.mk' ℂ v = x :=
  ⟨⟨x.rep, x.rep_nonzero⟩, Projectivization.mk_rep x⟩

noncomputable def X0 : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 0
noncomputable def X1 : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 1
noncomputable def X2 : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 2

noncomputable def f2 : MvPolynomial (Fin 3) ℂ :=
  X0 ^ 2 + X1 ^ 2 + X2 ^ 2 - MvPolynomial.C 2 * X0 * X1 -
    MvPolynomial.C 2 * X1 * X2 - MvPolynomial.C 2 * X2 * X0

noncomputable def F : MvPolynomial (Fin 3) ℂ :=
  f2 ^ 3 - MvPolynomial.C 108 * (X0 * X1 * X2) ^ 2

def f2Val (v : Fin 3 → ℂ) : ℂ :=
  (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 - 2 * v 0 * v 1 - 2 * v 1 * v 2 - 2 * v 2 * v 0

def FVal (v : Fin 3 → ℂ) : ℂ :=
  (f2Val v) ^ 3 - 108 * (v 0 * v 1 * v 2) ^ 2

lemma eval_f2 (v : Fin 3 → ℂ) : MvPolynomial.eval v f2 = f2Val v := by
  simp only [f2, X0, X1, X2, f2Val, map_sub, map_add, map_mul, map_pow,
    MvPolynomial.eval_X, MvPolynomial.eval_C]

lemma eval_F (v : Fin 3 → ℂ) : MvPolynomial.eval v F = FVal v := by
  simp only [F, X0, X1, X2, FVal, map_sub, map_mul, map_pow,
    eval_f2, MvPolynomial.eval_X, MvPolynomial.eval_C]

lemma f2Val_smul (c : ℂ) (v : Fin 3 → ℂ) : f2Val (c • v) = c ^ 2 * f2Val v := by
  simp only [f2Val, Pi.smul_apply, smul_eq_mul]
  ring

lemma FVal_smul (c : ℂ) (v : Fin 3 → ℂ) : FVal (c • v) = c ^ 6 * FVal v := by
  simp only [FVal, f2Val_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-! ## Section 1: Homogeneity and irreducibility of `F` -/

lemma isHomogeneous_f2 : f2.IsHomogeneous 2 := by
  unfold f2 X0 X1 X2
  have h0 : (MvPolynomial.X (R := ℂ) (0 : Fin 3)).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X ℂ 0
  have h1 : (MvPolynomial.X (R := ℂ) (1 : Fin 3)).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X ℂ 1
  have h2 : (MvPolynomial.X (R := ℂ) (2 : Fin 3)).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X ℂ 2
  have hc2 : (MvPolynomial.C (2 : ℂ) : MvPolynomial (Fin 3) ℂ).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C _ 2
  refine (((((h0.pow 2).add (h1.pow 2)).add (h2.pow 2)).sub ?_).sub ?_).sub ?_
  · simpa using (hc2.mul h0).mul h1
  · simpa using (hc2.mul h1).mul h2
  · simpa using (hc2.mul h2).mul h0

lemma isHomogeneous_F : F.IsHomogeneous 6 := by
  unfold F X0 X1 X2
  have h0 : (MvPolynomial.X (R := ℂ) (0 : Fin 3)).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X ℂ 0
  have h1 : (MvPolynomial.X (R := ℂ) (1 : Fin 3)).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X ℂ 1
  have h2 : (MvPolynomial.X (R := ℂ) (2 : Fin 3)).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X ℂ 2
  have hc : (MvPolynomial.C (108 : ℂ) : MvPolynomial (Fin 3) ℂ).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C _ 108
  refine (isHomogeneous_f2.pow 3).sub ?_
  have hprod : (MvPolynomial.X (R := ℂ) (0 : Fin 3) * MvPolynomial.X 1 * MvPolynomial.X 2).IsHomogeneous 3 := by
    simpa using (h0.mul h1).mul h2
  simpa using hc.mul (hprod.pow 2)

lemma F_ne_zero : F ≠ 0 := by
  intro h
  have h1 := congrArg (MvPolynomial.eval (![1, 0, 0] : Fin 3 → ℂ)) h
  rw [eval_F] at h1
  simp [FVal, f2Val] at h1

lemma totalDegree_F : F.totalDegree = 6 :=
  isHomogeneous_F.totalDegree F_ne_zero

lemma F_isHomogeneous_totalDegree : F.IsHomogeneous F.totalDegree := by
  rw [totalDegree_F]
  exact isHomogeneous_F

/-- Every factor of a nonzero homogeneous polynomial in `MvPolynomial (Fin 3) ℂ` is homogeneous. -/
lemma isHomogeneous_of_mul {P Q : MvPolynomial (Fin 3) ℂ} {n : ℕ}
    (hPQ : (P * Q).IsHomogeneous n) (hne : P * Q ≠ 0) :
    ∃ a b : ℕ, a + b = n ∧ P.IsHomogeneous a ∧ Q.IsHomogeneous b := by
  have hP0 : P ≠ 0 := left_ne_zero_of_mul hne
  have hQ0 : Q ≠ 0 := right_ne_zero_of_mul hne
  have exists_min (R : MvPolynomial (Fin 3) ℂ) (hR : R ≠ 0) :
      ∃ m : ℕ, MvPolynomial.homogeneousComponent m R ≠ 0 ∧
        ∀ k < m, MvPolynomial.homogeneousComponent k R = 0 := by
    have hneS : ({k : ℕ | MvPolynomial.homogeneousComponent k R ≠ 0}).Nonempty := by
      by_contra h
      apply hR
      rw [← MvPolynomial.sum_homogeneousComponent R]
      apply Finset.sum_eq_zero
      intro k _
      by_contra hk
      exact h ⟨k, hk⟩
    exact ⟨Nat.find hneS, Nat.find_spec hneS, fun k hk => by_contra (Nat.find_min hneS hk)⟩
  have exists_max (R : MvPolynomial (Fin 3) ℂ) (hR : R ≠ 0) :
      ∃ M : ℕ, MvPolynomial.homogeneousComponent M R ≠ 0 ∧
        ∀ k, M < k → MvPolynomial.homogeneousComponent k R = 0 := by
    refine ⟨R.totalDegree, ?_, fun k hk => MvPolynomial.homogeneousComponent_eq_zero k R hk⟩
    intro h0
    have hdeg : ∃ d ∈ R.support, ∑ i ∈ d.support, d i = R.totalDegree := by
      have hs : R.support.Nonempty := MvPolynomial.support_nonempty.mpr hR
      obtain ⟨d, hd, hmax⟩ := Finset.exists_max_image R.support (fun d => ∑ i ∈ d.support, d i) hs
      refine ⟨d, hd, le_antisymm ?_ ?_⟩
      · exact Finset.le_sup (f := fun s : Fin 3 →₀ ℕ => s.sum fun _ e => e) hd
      · unfold MvPolynomial.totalDegree
        exact Finset.sup_le fun s hs' => hmax s hs'
    obtain ⟨d, hd, hsum⟩ := hdeg
    have hcoeff : MvPolynomial.coeff d (MvPolynomial.homogeneousComponent R.totalDegree R) =
        MvPolynomial.coeff d R := by
      rw [MvPolynomial.coeff_homogeneousComponent]
      rw [if_pos]
      exact hsum
    rw [h0, MvPolynomial.coeff_zero] at hcoeff
    exact (MvPolynomial.mem_support_iff.mp hd) hcoeff.symm
  obtain ⟨mP, hmP_ne, hmP_lt⟩ := exists_min P hP0
  obtain ⟨mQ, hmQ_ne, hmQ_lt⟩ := exists_min Q hQ0
  obtain ⟨MP, hMP_ne, hMP_gt⟩ := exists_max P hP0
  obtain ⟨MQ, hMQ_ne, hMQ_gt⟩ := exists_max Q hQ0
  have hleP : mP ≤ MP := by
    by_contra hlt
    exact hmP_ne (hMP_gt mP (by omega))
  have hleQ : mQ ≤ MQ := by
    by_contra hlt
    exact hmQ_ne (hMQ_gt mQ (by omega))
  have hdeg_add : ∀ a b : Fin 3 →₀ ℕ, (a + b).degree = a.degree + b.degree := fun a b => by
    simp [Finsupp.degree, Finsupp.sum_fintype, Finset.sum_add_distrib]
  have hP_lt_coeff : ∀ a : Fin 3 →₀ ℕ, a.degree < mP → P.coeff a = 0 := by
    intro a ha
    have h0 := congrArg (MvPolynomial.coeff a) (hmP_lt a.degree ha)
    rw [MvPolynomial.coeff_homogeneousComponent, if_pos rfl, MvPolynomial.coeff_zero] at h0
    exact h0
  have hQ_lt_coeff : ∀ b : Fin 3 →₀ ℕ, b.degree < mQ → Q.coeff b = 0 := by
    intro b hb
    have h0 := congrArg (MvPolynomial.coeff b) (hmQ_lt b.degree hb)
    rw [MvPolynomial.coeff_homogeneousComponent, if_pos rfl, MvPolynomial.coeff_zero] at h0
    exact h0
  have hP_gt_coeff : ∀ a : Fin 3 →₀ ℕ, MP < a.degree → P.coeff a = 0 := by
    intro a ha
    have h0 := congrArg (MvPolynomial.coeff a) (hMP_gt a.degree ha)
    rw [MvPolynomial.coeff_homogeneousComponent, if_pos rfl, MvPolynomial.coeff_zero] at h0
    exact h0
  have hQ_gt_coeff : ∀ b : Fin 3 →₀ ℕ, MQ < b.degree → Q.coeff b = 0 := by
    intro b hb
    have h0 := congrArg (MvPolynomial.coeff b) (hMQ_gt b.degree hb)
    rw [MvPolynomial.coeff_homogeneousComponent, if_pos rfl, MvPolynomial.coeff_zero] at h0
    exact h0
  have hcomp_min : MvPolynomial.homogeneousComponent (mP + mQ) (P * Q) =
      MvPolynomial.homogeneousComponent mP P * MvPolynomial.homogeneousComponent mQ Q := by
    have hmul_sum : ∀ A B : MvPolynomial (Fin 3) ℂ,
        A * B = ∑ a ∈ A.support, ∑ b ∈ B.support,
          MvPolynomial.monomial (a + b) (A.coeff a * B.coeff b) := by
      intro A B
      conv_lhs => rw [MvPolynomial.as_sum A, MvPolynomial.as_sum B]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [MvPolynomial.monomial_mul]
    have hcoeff_prod : ∀ A B : MvPolynomial (Fin 3) ℂ, ∀ d : Fin 3 →₀ ℕ,
        (A * B).coeff d = ∑ a ∈ A.support, ∑ b ∈ B.support,
          if a + b = d then A.coeff a * B.coeff b else 0 := by
      intro A B d
      rw [hmul_sum A B, MvPolynomial.coeff_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [MvPolynomial.coeff_sum]
      apply Finset.sum_congr rfl
      intro b _
      exact MvPolynomial.coeff_monomial d (a + b) (A.coeff a * B.coeff b)
    ext d
    rw [MvPolynomial.coeff_homogeneousComponent, hcoeff_prod P Q d,
      hcoeff_prod (MvPolynomial.homogeneousComponent mP P) (MvPolynomial.homogeneousComponent mQ Q) d]
    have hsubP : (MvPolynomial.homogeneousComponent mP P).support ⊆ P.support := by
      intro a ha
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent] at ha
      rw [MvPolynomial.mem_support_iff]
      split_ifs at ha with h
      · exact ha
      · exact absurd rfl ha
    have hsubQ : (MvPolynomial.homogeneousComponent mQ Q).support ⊆ Q.support := by
      intro b hb
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent] at hb
      rw [MvPolynomial.mem_support_iff]
      split_ifs at hb with h
      · exact hb
      · exact absurd rfl hb
    have hrhs : (∑ a ∈ (MvPolynomial.homogeneousComponent mP P).support,
        ∑ b ∈ (MvPolynomial.homogeneousComponent mQ Q).support,
          if a + b = d then
            (MvPolynomial.homogeneousComponent mP P).coeff a *
            (MvPolynomial.homogeneousComponent mQ Q).coeff b
          else 0) =
        ∑ a ∈ P.support, ∑ b ∈ Q.support,
          if a + b = d then
            (if a.degree = mP then P.coeff a else 0) *
            (if b.degree = mQ then Q.coeff b else 0)
          else 0 := by
      rw [Finset.sum_subset hsubP]
      · apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_subset hsubQ]
        · apply Finset.sum_congr rfl
          intro b _
          simp only [MvPolynomial.coeff_homogeneousComponent]
        · intro b _ hb
          rw [MvPolynomial.notMem_support_iff] at hb
          simp [hb]
      · intro a _ ha
        rw [MvPolynomial.notMem_support_iff] at ha
        apply Finset.sum_eq_zero
        intro b _
        simp [ha]
    rw [hrhs]
    split_ifs with hd
    · apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      split_ifs with hab h1 h2
      · rfl
      · have hsum_deg : a.degree + b.degree = mP + mQ := by rw [← hdeg_add, hab, hd]
        have : a.degree < mP ∨ b.degree < mQ := by omega
        rcases this with hlt | hlt
        · simp [hP_lt_coeff a hlt]
        · simp [hQ_lt_coeff b hlt]
      · have hsum_deg : a.degree + b.degree = mP + mQ := by rw [← hdeg_add, hab, hd]
        have : a.degree < mP ∨ b.degree < mQ := by omega
        rcases this with hlt | hlt
        · simp [hP_lt_coeff a hlt]
        · simp [hQ_lt_coeff b hlt]
      · have hsum_deg : a.degree + b.degree = mP + mQ := by rw [← hdeg_add, hab, hd]
        have : a.degree < mP ∨ b.degree < mQ := by omega
        rcases this with hlt | hlt
        · simp [hP_lt_coeff a hlt]
        · simp [hQ_lt_coeff b hlt]
      · rfl
    · symm
      apply Finset.sum_eq_zero
      intro a _
      apply Finset.sum_eq_zero
      intro b _
      split_ifs with hab h1 h2
      · exfalso; apply hd; rw [← hab, hdeg_add, h1, h2]
      · simp
      · simp
      · simp
      · rfl
  have hcomp_max : MvPolynomial.homogeneousComponent (MP + MQ) (P * Q) =
      MvPolynomial.homogeneousComponent MP P * MvPolynomial.homogeneousComponent MQ Q := by
    have hmul_sum : ∀ A B : MvPolynomial (Fin 3) ℂ,
        A * B = ∑ a ∈ A.support, ∑ b ∈ B.support,
          MvPolynomial.monomial (a + b) (A.coeff a * B.coeff b) := by
      intro A B
      conv_lhs => rw [MvPolynomial.as_sum A, MvPolynomial.as_sum B]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [MvPolynomial.monomial_mul]
    have hcoeff_prod : ∀ A B : MvPolynomial (Fin 3) ℂ, ∀ d : Fin 3 →₀ ℕ,
        (A * B).coeff d = ∑ a ∈ A.support, ∑ b ∈ B.support,
          if a + b = d then A.coeff a * B.coeff b else 0 := by
      intro A B d
      rw [hmul_sum A B, MvPolynomial.coeff_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [MvPolynomial.coeff_sum]
      apply Finset.sum_congr rfl
      intro b _
      exact MvPolynomial.coeff_monomial d (a + b) (A.coeff a * B.coeff b)
    ext d
    rw [MvPolynomial.coeff_homogeneousComponent, hcoeff_prod P Q d,
      hcoeff_prod (MvPolynomial.homogeneousComponent MP P) (MvPolynomial.homogeneousComponent MQ Q) d]
    have hsubP : (MvPolynomial.homogeneousComponent MP P).support ⊆ P.support := by
      intro a ha
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent] at ha
      rw [MvPolynomial.mem_support_iff]
      split_ifs at ha with h
      · exact ha
      · exact absurd rfl ha
    have hsubQ : (MvPolynomial.homogeneousComponent MQ Q).support ⊆ Q.support := by
      intro b hb
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent] at hb
      rw [MvPolynomial.mem_support_iff]
      split_ifs at hb with h
      · exact hb
      · exact absurd rfl hb
    have hrhs : (∑ a ∈ (MvPolynomial.homogeneousComponent MP P).support,
        ∑ b ∈ (MvPolynomial.homogeneousComponent MQ Q).support,
          if a + b = d then
            (MvPolynomial.homogeneousComponent MP P).coeff a *
            (MvPolynomial.homogeneousComponent MQ Q).coeff b
          else 0) =
        ∑ a ∈ P.support, ∑ b ∈ Q.support,
          if a + b = d then
            (if a.degree = MP then P.coeff a else 0) *
            (if b.degree = MQ then Q.coeff b else 0)
          else 0 := by
      rw [Finset.sum_subset hsubP]
      · apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_subset hsubQ]
        · apply Finset.sum_congr rfl
          intro b _
          simp only [MvPolynomial.coeff_homogeneousComponent]
        · intro b _ hb
          rw [MvPolynomial.notMem_support_iff] at hb
          simp [hb]
      · intro a _ ha
        rw [MvPolynomial.notMem_support_iff] at ha
        apply Finset.sum_eq_zero
        intro b _
        simp [ha]
    rw [hrhs]
    split_ifs with hd
    · apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      split_ifs with hab h1 h2
      · rfl
      · have hsum_deg : a.degree + b.degree = MP + MQ := by rw [← hdeg_add, hab, hd]
        have : MP < a.degree ∨ MQ < b.degree := by omega
        rcases this with hlt | hlt
        · simp [hP_gt_coeff a hlt]
        · simp [hQ_gt_coeff b hlt]
      · have hsum_deg : a.degree + b.degree = MP + MQ := by rw [← hdeg_add, hab, hd]
        have : MP < a.degree ∨ MQ < b.degree := by omega
        rcases this with hlt | hlt
        · simp [hP_gt_coeff a hlt]
        · simp [hQ_gt_coeff b hlt]
      · have hsum_deg : a.degree + b.degree = MP + MQ := by rw [← hdeg_add, hab, hd]
        have : MP < a.degree ∨ MQ < b.degree := by omega
        rcases this with hlt | hlt
        · simp [hP_gt_coeff a hlt]
        · simp [hQ_gt_coeff b hlt]
      · rfl
    · symm
      apply Finset.sum_eq_zero
      intro a _
      apply Finset.sum_eq_zero
      intro b _
      split_ifs with hab h1 h2
      · exfalso; apply hd; rw [← hab, hdeg_add, h1, h2]
      · simp
      · simp
      · simp
      · rfl
  have hwt_eq_deg : ∀ d : Fin 3 →₀ ℕ, (Finsupp.weight 1) d = d.degree := fun d => by
    simp [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum]
  have hmin_eq : mP + mQ = n := by
    by_contra hne'
    have hz : MvPolynomial.homogeneousComponent (mP + mQ) (P * Q) = 0 := by
      ext d
      rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero]
      split_ifs with hd
      · by_contra hc
        have hdeg := hPQ hc
        rw [hwt_eq_deg, hd] at hdeg
        exact hne' hdeg
      · rfl
    rw [hcomp_min] at hz
    exact mul_ne_zero hmP_ne hmQ_ne hz
  have hmax_eq : MP + MQ = n := by
    by_contra hne'
    have hz : MvPolynomial.homogeneousComponent (MP + MQ) (P * Q) = 0 := by
      ext d
      rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero]
      split_ifs with hd
      · by_contra hc
        have hdeg := hPQ hc
        rw [hwt_eq_deg, hd] at hdeg
        exact hne' hdeg
      · rfl
    rw [hcomp_max] at hz
    exact mul_ne_zero hMP_ne hMQ_ne hz
  have hmP_eq : mP = MP := by omega
  have hmQ_eq : mQ = MQ := by omega
  refine ⟨mP, mQ, hmin_eq, ?_, ?_⟩
  · have hPeq : P = MvPolynomial.homogeneousComponent mP P := by
      conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent P]
      rw [Finset.sum_eq_single mP]
      · intro k _ hk
        by_cases hlt : k < mP
        · exact hmP_lt k hlt
        · exact hMP_gt k (by omega)
      · intro hnot
        exfalso
        apply hmP_ne
        exact MvPolynomial.homogeneousComponent_eq_zero mP P (by
          simp only [Finset.mem_range, not_lt] at hnot; omega)
    rw [hPeq]
    exact MvPolynomial.homogeneousComponent_isHomogeneous mP P
  · have hQeq : Q = MvPolynomial.homogeneousComponent mQ Q := by
      conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent Q]
      rw [Finset.sum_eq_single mQ]
      · intro k _ hk
        by_cases hlt : k < mQ
        · exact hmQ_lt k hlt
        · exact hMQ_gt k (by omega)
      · intro hnot
        exfalso
        apply hmQ_ne
        exact MvPolynomial.homogeneousComponent_eq_zero mQ Q (by
          simp only [Finset.mem_range, not_lt] at hnot; omega)
    rw [hQeq]
    exact MvPolynomial.homogeneousComponent_isHomogeneous mQ Q

/-- Every nonzero complex polynomial splits into linear factors over `ℂ`. -/
lemma poly_splits_list (p : Polynomial ℂ) (hp : p ≠ 0) :
    ∃ L : List ℂ, L.length = p.natDegree ∧
      p = Polynomial.C p.leadingCoeff * (L.map fun a => Polynomial.X - Polynomial.C a).prod := by
  suffices h : ∀ n : ℕ, ∀ p : Polynomial ℂ, p ≠ 0 → p.natDegree = n →
      ∃ L : List ℂ, L.length = n ∧
        p = Polynomial.C p.leadingCoeff * (L.map fun a => Polynomial.X - Polynomial.C a).prod by
    exact h p.natDegree p hp rfl
  intro n
  induction n with
  | zero =>
    intro p hp hn
    refine ⟨[], rfl, ?_⟩
    simpa [Polynomial.leadingCoeff, hn] using Polynomial.eq_C_of_natDegree_eq_zero hn
  | succ n ih =>
    intro p hp hn
    have hdeg_ne : p.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hp, hn]
      intro h0
      have h1 : n + 1 = 0 := by
        exact_mod_cast (WithBot.coe_eq_coe.mp (show ((n + 1 : ℕ) : WithBot ℕ) = ((0 : ℕ) : WithBot ℕ) from h0))
      exact Nat.succ_ne_zero n h1
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root p hdeg_ne
    have hdvd : Polynomial.X - Polynomial.C a ∣ p := Polynomial.dvd_iff_isRoot.mpr ha
    obtain ⟨q, hq⟩ := hdvd
    have hq0 : q ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hq; exact hp hq
    have hlin0 : (Polynomial.X - Polynomial.C a : Polynomial ℂ) ≠ 0 := Polynomial.X_sub_C_ne_zero a
    have hqdeg : q.natDegree = n := by
      have hnd := Polynomial.natDegree_mul hlin0 hq0
      rw [← hq, hn, Polynomial.natDegree_X_sub_C] at hnd
      omega
    have hqlc : q.leadingCoeff = p.leadingCoeff := by
      have hlc := Polynomial.leadingCoeff_mul (Polynomial.X - Polynomial.C a) q
      rw [← hq, (Polynomial.monic_X_sub_C a).leadingCoeff, one_mul] at hlc
      exact hlc.symm
    obtain ⟨L, hLlen, hLprod⟩ := ih q hq0 hqdeg
    refine ⟨a :: L, by simp [hLlen], ?_⟩
    conv_lhs => rw [hq, hLprod, hqlc]
    simp only [List.map_cons, List.prod_cons]
    rw [mul_left_comm]

/-- A univariate complex polynomial dividing `(X - 1)^m` has the form `C c * (X - 1)^k`. -/
lemma dvd_X_sub_one_pow {p : Polynomial ℂ} {m : ℕ}
    (hdvd : p ∣ (Polynomial.X - 1 : Polynomial ℂ) ^ m) :
    ∃ c : ℂ, c ≠ 0 ∧ p = Polynomial.C c * (Polynomial.X - 1) ^ p.natDegree := by
  have hp0 : p ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at hdvd
    have h1 := congrArg (Polynomial.eval (0 : ℂ)) hdvd
    simp at h1
  obtain ⟨L, hLlen, hLprod⟩ := poly_splits_list p hp0
  have hall : ∀ a ∈ L, a = 1 := by
    intro a ha
    have hpa : Polynomial.eval a p = 0 := by
      rw [hLprod, Polynomial.eval_mul, Polynomial.eval_list_prod]
      have hmem : (0 : ℂ) ∈ (L.map fun r => Polynomial.X - Polynomial.C r).map (Polynomial.eval a) := by
        rw [List.mem_map]
        refine ⟨Polynomial.X - Polynomial.C a, List.mem_map.mpr ⟨a, ha, rfl⟩, by simp⟩
      rw [List.prod_eq_zero hmem, mul_zero]
    obtain ⟨q, hq⟩ := hdvd
    have h1 : Polynomial.eval a ((Polynomial.X - 1 : Polynomial ℂ) ^ m) = 0 := by
      rw [hq, Polynomial.eval_mul, hpa, zero_mul]
    simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one] at h1
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h1)
  have hmap : (L.map fun a => Polynomial.X - Polynomial.C a) =
      List.replicate p.natDegree (Polynomial.X - 1) := by
    rw [List.eq_replicate_iff]
    refine ⟨by simp [hLlen], fun q hq => ?_⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
    rw [hall a ha, map_one]
  rw [hmap, List.prod_replicate] at hLprod
  exact ⟨p.leadingCoeff, Polynomial.leadingCoeff_ne_zero.mpr hp0, hLprod⟩

/-- Univariate restriction `X i ↦ X`, `X j ↦ 1`, `X k ↦ 0`. -/
noncomputable def restrictLine (i j k : Fin 3) : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] Polynomial ℂ :=
  MvPolynomial.aeval (fun t : Fin 3 =>
    if t = i then Polynomial.X else if t = j then 1 else 0)

lemma fin3_cases {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (t : Fin 3) :
    t = i ∨ t = j ∨ t = k := by
  have hi := i.2; have hj := j.2; have hk := k.2; have ht := t.2
  have h1 : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
  have h2 : i.1 ≠ k.1 := fun h => hik (Fin.ext h)
  have h3 : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
  by_cases hti : t.1 = i.1
  · exact Or.inl (Fin.ext hti)
  · by_cases htj : t.1 = j.1
    · exact Or.inr (Or.inl (Fin.ext htj))
    · exact Or.inr (Or.inr (Fin.ext (by omega)))

lemma fin3_univ_eq {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (Finset.univ : Finset (Fin 3)) = {i, j, k} := by
  ext t
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact fin3_cases hij hik hjk t

lemma restrictLine_F {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    restrictLine i j k F = (Polynomial.X - 1) ^ 6 := by
  have hc2 : (Polynomial.C (2 : ℂ) : Polynomial ℂ) = 2 := rfl
  have hc108 : (Polynomial.C (108 : ℂ) : Polynomial ℂ) = 108 := rfl
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first
    | exact absurd rfl hij
    | exact absurd rfl hik
    | exact absurd rfl hjk
    | (simp [F, f2, X0, X1, X2, restrictLine, hc2, hc108]; ring)

lemma restrictLine_coeff_of_isHomogeneous {G : MvPolynomial (Fin 3) ℂ} {d : ℕ}
    (hG : G.IsHomogeneous d) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a : ℕ) :
    (restrictLine i j k G).coeff a =
      if a ≤ d then G.coeff (Finsupp.single i a + Finsupp.single j (d - a)) else 0 := by
  conv_lhs => rw [MvPolynomial.as_sum G]
  rw [map_sum, Polynomial.finset_sum_coeff]
  have huniv := fin3_univ_eq hij hik hjk
  have hmon : ∀ s ∈ G.support,
      (restrictLine i j k (MvPolynomial.monomial s (G.coeff s))).coeff a =
        if s k = 0 ∧ s i = a then G.coeff s else 0 := by
    intro s _
    rw [restrictLine, MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq]
    have hprod : (s.prod fun t e =>
        (if t = i then Polynomial.X else if t = j then (1 : Polynomial ℂ) else 0) ^ e) =
        if s k = 0 then Polynomial.X ^ s i else 0 := by
      rw [Finsupp.prod]
      have h3 : (∏ t : Fin 3,
          (if t = i then Polynomial.X else if t = j then (1 : Polynomial ℂ) else 0) ^ s t) =
          ∏ t ∈ s.support,
            (if t = i then Polynomial.X else if t = j then (1 : Polynomial ℂ) else 0) ^ s t := by
        symm
        apply Finset.prod_subset (Finset.subset_univ _)
        intro t _ ht
        have hst : s t = 0 := Finsupp.notMem_support_iff.mp ht
        rw [hst, pow_zero]
      rw [← h3, huniv, Finset.prod_insert (by simp [hij, hik]),
        Finset.prod_insert (by simp [hjk]), Finset.prod_singleton]
      simp only [if_pos rfl, if_neg hij.symm, if_neg hik.symm, if_neg hjk.symm, one_pow, mul_one]
      by_cases hsk : s k = 0
      · simp [hsk]
      · simp [hsk, zero_pow hsk]
    rw [hprod]
    by_cases hsk : s k = 0
    · rw [if_pos hsk, Polynomial.coeff_C_mul_X_pow]
      by_cases hsi : s i = a
      · rw [if_pos hsi.symm, if_pos ⟨hsk, hsi⟩]
      · rw [if_neg (Ne.symm hsi), if_neg (fun h => hsi h.2)]
    · rw [if_neg hsk, mul_zero, Polynomial.coeff_zero, if_neg (fun h => hsk h.1)]
  rw [Finset.sum_congr rfl hmon]
  split_ifs with had
  · let m : Fin 3 →₀ ℕ := Finsupp.single i a + Finsupp.single j (d - a)
    change (∑ x ∈ G.support, if x k = 0 ∧ x i = a then MvPolynomial.coeff x G else 0) = G.coeff m
    by_cases hm : m ∈ G.support
    · rw [Finset.sum_eq_single m]
      · have hmk : m k = 0 := by simp [m, hik.symm, hjk.symm]
        have hmi : m i = a := by simp [m, hij]
        rw [if_pos ⟨hmk, hmi⟩]
      · intro s hs hsm
        rw [if_neg]
        rintro ⟨hsk, hsi⟩
        apply hsm
        have hsum : s i + s j + s k = d := by
          have hdeg := hG (MvPolynomial.mem_support_iff.mp hs)
          have : ∑ t : Fin 3, s t = d := by
            simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hdeg
          rw [huniv, Finset.sum_insert (by simp [hij, hik]),
            Finset.sum_insert (by simp [hjk]), Finset.sum_singleton] at this
          omega
        ext t
        rcases fin3_cases hij hik hjk t with rfl | rfl | rfl
        · simp [m, hij, hsi]
        · simp [m, hij.symm]; omega
        · simp [m, hik.symm, hjk.symm, hsk]
      · intro hnot; exact absurd hm hnot
    · rw [MvPolynomial.notMem_support_iff.mp hm]
      apply Finset.sum_eq_zero
      intro s hs
      rw [if_neg]
      rintro ⟨hsk, hsi⟩
      have hsum : s i + s j + s k = d := by
        have hdeg := hG (MvPolynomial.mem_support_iff.mp hs)
        have : ∑ t : Fin 3, s t = d := by
          simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hdeg
        rw [huniv, Finset.sum_insert (by simp [hij, hik]),
          Finset.sum_insert (by simp [hjk]), Finset.sum_singleton] at this
        omega
      have hseq : s = m := by
        ext t
        rcases fin3_cases hij hik hjk t with rfl | rfl | rfl
        · simp [m, hij, hsi]
        · simp [m, hij.symm]; omega
        · simp [m, hik.symm, hjk.symm, hsk]
      exact hm (hseq ▸ hs)
  · apply Finset.sum_eq_zero
    intro s hs
    rw [if_neg]
    rintro ⟨hsk, hsi⟩
    have hdeg := hG (MvPolynomial.mem_support_iff.mp hs)
    have hle : s i ≤ d := by
      have : ∑ t : Fin 3, s t = d := by
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hdeg
      calc s i ≤ ∑ t : Fin 3, s t :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        _ = d := this
    omega

lemma restrictLine_natDegree_le {G : MvPolynomial (Fin 3) ℂ} {d : ℕ}
    (hG : G.IsHomogeneous d) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (restrictLine i j k G).natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro a ha
  rw [restrictLine_coeff_of_isHomogeneous hG hij hik hjk a, if_neg (by omega)]

lemma restrictLine_eq_C_mul_pow {G H : MvPolynomial (Fin 3) ℂ} {d : ℕ}
    (hGH : G * H = F) (hG : G.IsHomogeneous d) (hH : H.IsHomogeneous (6 - d)) (hd : d ≤ 6)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ c : ℂ, c ≠ 0 ∧ restrictLine i j k G = Polynomial.C c * (Polynomial.X - 1) ^ d := by
  have hmul : restrictLine i j k G * restrictLine i j k H = (Polynomial.X - 1) ^ 6 := by
    rw [← map_mul, hGH, restrictLine_F hij hik hjk]
  have hdvd : restrictLine i j k G ∣ (Polynomial.X - 1) ^ 6 := ⟨restrictLine i j k H, hmul.symm⟩
  obtain ⟨c, hc, hGeq⟩ := dvd_X_sub_one_pow hdvd
  have hGne : restrictLine i j k G ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hmul
    have h1 := congrArg (Polynomial.eval (0 : ℂ)) hmul; simp at h1; norm_num at h1
  have hHne : restrictLine i j k H ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hmul
    have h1 := congrArg (Polynomial.eval (0 : ℂ)) hmul; simp at h1; norm_num at h1
  have hdeg_sum : (restrictLine i j k G).natDegree + (restrictLine i j k H).natDegree = 6 := by
    rw [← Polynomial.natDegree_mul hGne hHne, hmul]
    have hX1 : (Polynomial.X - 1 : Polynomial ℂ).natDegree = 1 := by
      simpa using Polynomial.natDegree_X_sub_C (1 : ℂ)
    rw [Polynomial.natDegree_pow, hX1, mul_one]
  have hle1 := restrictLine_natDegree_le hG hij hik hjk
  have hle2 := restrictLine_natDegree_le hH hij hik hjk
  have hdegG : (restrictLine i j k G).natDegree = d := by omega
  rw [hdegG] at hGeq
  exact ⟨c, hc, hGeq⟩

lemma isUnit_of_factor_le_three {G H : MvPolynomial (Fin 3) ℂ} {d : ℕ}
    (hGH : G * H = F) (hG : G.IsHomogeneous d) (hH : H.IsHomogeneous (6 - d)) (hd : d ≤ 3) :
    IsUnit G := by
  have hd6 : d ≤ 6 := by omega
  obtain ⟨cz, hcz, hz⟩ := restrictLine_eq_C_mul_pow hGH hG hH hd6
    (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)
  obtain ⟨cy, hcy, hy⟩ := restrictLine_eq_C_mul_pow hGH hG hH hd6
    (by decide : (0 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 1) (by decide : (2 : Fin 3) ≠ 1)
  obtain ⟨cx, hcx, hx⟩ := restrictLine_eq_C_mul_pow hGH hG hH hd6
    (by decide : (1 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 0)
  have coeff_top (c : ℂ) : (Polynomial.C c * (Polynomial.X - 1 : Polynomial ℂ) ^ d).coeff d = c := by
    have hm : ((Polynomial.X - 1 : Polynomial ℂ) ^ d).Monic :=
      (Polynomial.monic_X_sub_C 1).pow d
    have hX1 : (Polynomial.X - 1 : Polynomial ℂ).natDegree = 1 := by
      simpa using Polynomial.natDegree_X_sub_C (1 : ℂ)
    have hnd : ((Polynomial.X - 1 : Polynomial ℂ) ^ d).natDegree = d := by
      rw [Polynomial.natDegree_pow, hX1, mul_one]
    have h1 : ((Polynomial.X - 1 : Polynomial ℂ) ^ d).coeff d = 1 := by
      have hlc := hm.leadingCoeff
      rw [Polynomial.leadingCoeff, hnd] at hlc
      exact hlc
    rw [Polynomial.coeff_C_mul, h1, mul_one]
  have coeff_zero (c : ℂ) :
      (Polynomial.C c * (Polynomial.X - 1 : Polynomial ℂ) ^ d).coeff 0 = c * (-1) ^ d := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, zero_sub]
  have hx_d_z : G.coeff (Finsupp.single 0 d) = cz := by
    have h := congrArg (fun p : Polynomial ℂ => p.coeff d) hz
    rw [restrictLine_coeff_of_isHomogeneous hG (by decide) (by decide) (by decide) d,
      if_pos le_rfl, Nat.sub_self, Finsupp.single_zero, add_zero, coeff_top] at h
    exact h
  have hx_d_y : G.coeff (Finsupp.single 0 d) = cy := by
    have h := congrArg (fun p : Polynomial ℂ => p.coeff d) hy
    rw [restrictLine_coeff_of_isHomogeneous hG (by decide) (by decide) (by decide) d,
      if_pos le_rfl, Nat.sub_self, Finsupp.single_zero, add_zero, coeff_top] at h
    exact h
  have hy_d_z : G.coeff (Finsupp.single 1 d) = cz * (-1) ^ d := by
    have h := congrArg (fun p : Polynomial ℂ => p.coeff 0) hz
    rw [restrictLine_coeff_of_isHomogeneous hG (by decide) (by decide) (by decide) 0,
      if_pos (Nat.zero_le d), Nat.sub_zero, Finsupp.single_zero, zero_add, coeff_zero] at h
    exact h
  have hy_d_x : G.coeff (Finsupp.single 1 d) = cx := by
    have h := congrArg (fun p : Polynomial ℂ => p.coeff d) hx
    rw [restrictLine_coeff_of_isHomogeneous hG (by decide) (by decide) (by decide) d,
      if_pos le_rfl, Nat.sub_self, Finsupp.single_zero, add_zero, coeff_top] at h
    exact h
  have hz_d_y : G.coeff (Finsupp.single 2 d) = cy * (-1) ^ d := by
    have h := congrArg (fun p : Polynomial ℂ => p.coeff 0) hy
    rw [restrictLine_coeff_of_isHomogeneous hG (by decide) (by decide) (by decide) 0,
      if_pos (Nat.zero_le d), Nat.sub_zero, Finsupp.single_zero, zero_add, coeff_zero] at h
    exact h
  have hz_d_x : G.coeff (Finsupp.single 2 d) = cx * (-1) ^ d := by
    have h := congrArg (fun p : Polynomial ℂ => p.coeff 0) hx
    rw [restrictLine_coeff_of_isHomogeneous hG (by decide) (by decide) (by decide) 0,
      if_pos (Nat.zero_le d), Nat.sub_zero, Finsupp.single_zero, zero_add, coeff_zero] at h
    exact h
  have hcy_eq : cy = cz := hx_d_y.symm.trans hx_d_z
  have hcx_eq : cx = cy := by
    have h := hz_d_x.symm.trans hz_d_y
    exact mul_right_cancel₀ (pow_ne_zero d (by norm_num : (-1 : ℂ) ≠ 0)) h
  have hsign : (-1 : ℂ) ^ d = 1 := by
    have h : cz * (-1) ^ d = cz * 1 := by
      rw [mul_one, ← hy_d_z, hy_d_x, hcx_eq, hcy_eq]
    exact mul_left_cancel₀ hcz h
  have hd_cases : d = 0 ∨ d = 2 := by
    interval_cases d
    · exact Or.inl rfl
    · norm_num at hsign
    · exact Or.inr rfl
    · norm_num at hsign
  rcases hd_cases with rfl | rfl
  · have hGconst : G = MvPolynomial.C cz := by
      ext s
      by_cases hs : s = 0
      · subst hs
        rw [MvPolynomial.coeff_C, if_pos rfl]
        simpa using hx_d_z
      · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hs)]
        by_contra hne
        have hdeg := hG hne
        have hzero : ∀ i : Fin 3, s i = 0 := by
          have : ∑ i : Fin 3, s i = 0 := by
            simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hdeg
          intro i
          exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq this)
        exact hs (Finsupp.ext hzero)
    rw [hGconst]
    exact (IsUnit.mk0 cz hcz).map MvPolynomial.C
  · exfalso
    have hcoeff1 (c : ℂ) :
        (Polynomial.C c * (Polynomial.X - 1 : Polynomial ℂ) ^ 2).coeff 1 = -2 * c := by
      have hpoly : Polynomial.C c * (Polynomial.X - 1 : Polynomial ℂ) ^ 2 =
          Polynomial.C c * Polynomial.X ^ 2 + Polynomial.C (-2 * c) * Polynomial.X + Polynomial.C c := by
        simp only [map_neg, map_mul, map_ofNat]
        ring
      rw [hpoly, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
      simp
    have hc110 : G.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = -2 * cz := by
      have h := congrArg (fun p : Polynomial ℂ => p.coeff 1) hz
      rw [restrictLine_coeff_of_isHomogeneous hG (by decide) (by decide) (by decide) 1,
        if_pos (by decide), hcoeff1] at h
      exact h
    have hc101 : G.coeff (Finsupp.single 0 1 + Finsupp.single 2 1) = -2 * cz := by
      have h := congrArg (fun p : Polynomial ℂ => p.coeff 1) hy
      rw [restrictLine_coeff_of_isHomogeneous hG (by decide) (by decide) (by decide) 1,
        if_pos (by decide), hcoeff1, hcy_eq] at h
      exact h
    have hc011 : G.coeff (Finsupp.single 1 1 + Finsupp.single 2 1) = -2 * cz := by
      have h := congrArg (fun p : Polynomial ℂ => p.coeff 1) hx
      rw [restrictLine_coeff_of_isHomogeneous hG (by decide) (by decide) (by decide) 1,
        if_pos (by decide), hcoeff1, hcx_eq, hcy_eq] at h
      exact h
    have hGeq : G = MvPolynomial.C cz * f2 := by
      ext s
      by_cases hsum : s 0 + s 1 + s 2 = 2
      · have hcases :
            s = Finsupp.single 0 2 ∨ s = Finsupp.single 1 2 ∨ s = Finsupp.single 2 2 ∨
            s = Finsupp.single 0 1 + Finsupp.single 1 1 ∨
            s = Finsupp.single 0 1 + Finsupp.single 2 1 ∨
            s = Finsupp.single 1 1 + Finsupp.single 2 1 := by
          have hs0 : s 0 ≤ 2 := by omega
          have hs1 : s 1 ≤ 2 := by omega
          have hs2 : s 2 ≤ 2 := by omega
          interval_cases h0 : s 0 <;> interval_cases h1 : s 1 <;> interval_cases h2 : s 2 <;> try omega
          · right; right; left; ext t; fin_cases t <;> simp [h0, h1, h2]
          · right; right; right; right; right; ext t; fin_cases t <;> simp [h0, h1, h2]
          · right; left; ext t; fin_cases t <;> simp [h0, h1, h2]
          · right; right; right; right; left; ext t; fin_cases t <;> simp [h0, h1, h2]
          · right; right; right; left; ext t; fin_cases t <;> simp [h0, h1, h2]
          · left; ext t; fin_cases t <;> simp [h0, h1, h2]
        have hf2c : ∀ t : Fin 3 →₀ ℕ,
            (MvPolynomial.C cz * f2).coeff t = cz * f2.coeff t := fun t => MvPolynomial.coeff_C_mul t cz f2
        rw [hf2c]
        have hX0 : (X0 ^ 2 : MvPolynomial (Fin 3) ℂ) = MvPolynomial.monomial (Finsupp.single 0 2) 1 := by
          simp [X0, MvPolynomial.X_pow_eq_monomial]
        have hX1 : (X1 ^ 2 : MvPolynomial (Fin 3) ℂ) = MvPolynomial.monomial (Finsupp.single 1 2) 1 := by
          simp [X1, MvPolynomial.X_pow_eq_monomial]
        have hX2 : (X2 ^ 2 : MvPolynomial (Fin 3) ℂ) = MvPolynomial.monomial (Finsupp.single 2 2) 1 := by
          simp [X2, MvPolynomial.X_pow_eq_monomial]
        have hX01 : (MvPolynomial.C 2 * X0 * X1 : MvPolynomial (Fin 3) ℂ) =
            MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 2 := by
          rw [X0, X1, MvPolynomial.X, MvPolynomial.X, mul_assoc, MvPolynomial.monomial_mul,
            MvPolynomial.C_mul_monomial]; ring_nf
        have hX12 : (MvPolynomial.C 2 * X1 * X2 : MvPolynomial (Fin 3) ℂ) =
            MvPolynomial.monomial (Finsupp.single 1 1 + Finsupp.single 2 1) 2 := by
          rw [X1, X2, MvPolynomial.X, MvPolynomial.X, mul_assoc, MvPolynomial.monomial_mul,
            MvPolynomial.C_mul_monomial]; ring_nf
        have hX20 : (MvPolynomial.C 2 * X2 * X0 : MvPolynomial (Fin 3) ℂ) =
            MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 2 1) 2 := by
          rw [X2, X0, MvPolynomial.X, MvPolynomial.X, mul_assoc, MvPolynomial.monomial_mul,
            MvPolynomial.C_mul_monomial, add_comm]; ring_nf
        have hf2m : f2 = MvPolynomial.monomial (Finsupp.single 0 2) 1 +
            MvPolynomial.monomial (Finsupp.single 1 2) 1 +
            MvPolynomial.monomial (Finsupp.single 2 2) 1 -
            MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 2 -
            MvPolynomial.monomial (Finsupp.single 1 1 + Finsupp.single 2 1) 2 -
            MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 2 1) 2 := by
          rw [f2, hX0, hX1, hX2, hX01, hX12, hX20]
        rw [hf2m]
        have hne_s (u v : Fin 3 →₀ ℕ) (idx : Fin 3) (h : u idx ≠ v idx) : u ≠ v :=
          fun e => h (e ▸ rfl)
        have hcm (u v : Fin 3 →₀ ℕ) (a : ℂ) :
            MvPolynomial.coeff v (MvPolynomial.monomial u a) = if u = v then a else 0 :=
          MvPolynomial.coeff_monomial v u a
        simp only [MvPolynomial.coeff_sub, MvPolynomial.coeff_add, hcm]
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hx_d_z]
          rw [if_pos rfl,
            if_neg (hne_s _ _ 0 (by simp)), if_neg (hne_s _ _ 0 (by simp)),
            if_neg (hne_s _ _ 0 (by simp)), if_neg (hne_s _ _ 0 (by simp)),
            if_neg (hne_s _ _ 0 (by simp))]
          ring
        · rw [hy_d_x, hcx_eq, hcy_eq]
          rw [if_neg (hne_s _ _ 1 (by simp)), if_pos rfl,
            if_neg (hne_s _ _ 1 (by simp)), if_neg (hne_s _ _ 1 (by simp)),
            if_neg (hne_s _ _ 1 (by simp)), if_neg (hne_s _ _ 1 (by simp))]
          ring
        · rw [hz_d_y, hcy_eq]
          rw [if_neg (hne_s _ _ 2 (by simp)), if_neg (hne_s _ _ 2 (by simp)),
            if_pos rfl, if_neg (hne_s _ _ 2 (by simp)),
            if_neg (hne_s _ _ 2 (by simp)), if_neg (hne_s _ _ 2 (by simp))]
          ring
        · rw [hc110]
          rw [if_neg (hne_s _ _ 0 (by simp)), if_neg (hne_s _ _ 0 (by simp)),
            if_neg (hne_s _ _ 0 (by simp)), if_pos rfl,
            if_neg (hne_s _ _ 0 (by simp)), if_neg (hne_s _ _ 1 (by simp))]
          ring
        · rw [hc101]
          rw [if_neg (hne_s _ _ 0 (by simp)), if_neg (hne_s _ _ 0 (by simp)),
            if_neg (hne_s _ _ 0 (by simp)), if_neg (hne_s _ _ 1 (by simp)),
            if_neg (hne_s _ _ 0 (by simp)), if_pos rfl]
          ring
        · rw [hc011]
          rw [if_neg (hne_s _ _ 1 (by simp)), if_neg (hne_s _ _ 1 (by simp)),
            if_neg (hne_s _ _ 1 (by simp)), if_neg (hne_s _ _ 0 (by simp)),
            if_pos rfl, if_neg (hne_s _ _ 0 (by simp))]
          ring
      · have hnotdeg : (Finsupp.weight 1) s ≠ 2 := by
          simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using hsum
        have h1 : G.coeff s = 0 := by_contra fun hc => hnotdeg (hG hc)
        have h2 : (MvPolynomial.C cz * f2).coeff s = 0 := by
          have hf2hom : (MvPolynomial.C cz * f2).IsHomogeneous 2 := by
            simpa using (MvPolynomial.isHomogeneous_C _ cz).mul isHomogeneous_f2
          exact by_contra fun hc => hnotdeg (hf2hom hc)
        rw [h1, h2]
    have hev := congrArg (MvPolynomial.eval (![1, 4, 1] : Fin 3 → ℂ)) hGH
    rw [hGeq, map_mul, map_mul, MvPolynomial.eval_C, eval_f2, eval_F] at hev
    simp [f2Val, FVal] at hev
    norm_num at hev

lemma irreducible_F : Irreducible F := by
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu⟩
    have h1 := congrArg (MvPolynomial.eval (0 : Fin 3 → ℂ)) u.mul_inv
    rw [hu, map_mul, eval_F, map_one] at h1
    simp [FVal, f2Val] at h1
  · intro G H hGH
    have hF : G * H = F := hGH.symm
    obtain ⟨a, b, hab, hG, hH⟩ := isHomogeneous_of_mul (hF.symm ▸ isHomogeneous_F) (hF.symm ▸ F_ne_zero)
    by_cases ha : a ≤ 3
    · left
      have hb : b = 6 - a := by omega
      exact isUnit_of_factor_le_three hF hG (hb ▸ hH) ha
    · right
      have hb : b ≤ 3 := by omega
      have ha' : a = 6 - b := by omega
      exact isUnit_of_factor_le_three (mul_comm H G ▸ hF) hH (ha' ▸ hG) hb

/-! ## Section 2: `HasSmoothBranches` on all three affine charts -/

def qAff (a b : ℂ) : ℂ :=
  a ^ 2 + b ^ 2 + 1 - 2 * a * b - 2 * a - 2 * b

def GAff (a b : ℂ) : ℂ :=
  (qAff a b) ^ 3 - 108 * a ^ 2 * b ^ 2

def GAffFun (z : Fin 2 → ℂ) : ℂ := GAff (z 0) (z 1)

def dGa (a b : ℂ) : ℂ := 6 * ((qAff a b) ^ 2 * (a - b - 1) - 36 * a * b ^ 2)
def dGb (a b : ℂ) : ℂ := 6 * ((qAff a b) ^ 2 * (b - a - 1) - 36 * a ^ 2 * b)

lemma affineZeroLocus_eq (i : Fin 3) :
    affineZeroLocus F i = {z : Fin 2 → ℂ | GAffFun z = 0} := by
  ext z
  simp only [affineZeroLocus, Set.mem_setOf_eq, GAffFun, GAff]
  rw [eval_F]
  suffices h : FVal (Fin.insertNth i (1 : ℂ) z) = (qAff (z 0) (z 1)) ^ 3 - 108 * (z 0) ^ 2 * (z 1) ^ 2 by
    rw [h]
  fin_cases i
  · have hvec : Fin.insertNth (α := fun _ => ℂ) (0 : Fin 3) 1 z = ![1, z 0, z 1] := by
      ext k; fin_cases k
      · exact Fin.insertNth_apply_same (α := fun _ => ℂ) 0 1 z
      · exact Fin.insertNth_apply_succAbove (α := fun _ => ℂ) 0 1 z 0
      · exact Fin.insertNth_apply_succAbove (α := fun _ => ℂ) 0 1 z 1
    change FVal (Fin.insertNth (α := fun _ => ℂ) (0 : Fin 3) 1 z) = _
    rw [hvec]
    change (1 ^ 2 + z 0 ^ 2 + z 1 ^ 2 - 2 * 1 * z 0 - 2 * z 0 * z 1 - 2 * z 1 * 1) ^ 3 -
      108 * (1 * z 0 * z 1) ^ 2 = _
    unfold qAff; ring
  · have hvec : Fin.insertNth (α := fun _ => ℂ) (1 : Fin 3) 1 z = ![z 0, 1, z 1] := by
      ext k; fin_cases k
      · exact Fin.insertNth_apply_succAbove (α := fun _ => ℂ) 1 1 z 0
      · exact Fin.insertNth_apply_same (α := fun _ => ℂ) 1 1 z
      · exact Fin.insertNth_apply_succAbove (α := fun _ => ℂ) 1 1 z 1
    change FVal (Fin.insertNth (α := fun _ => ℂ) (1 : Fin 3) 1 z) = _
    rw [hvec]
    change (z 0 ^ 2 + 1 ^ 2 + z 1 ^ 2 - 2 * z 0 * 1 - 2 * 1 * z 1 - 2 * z 1 * z 0) ^ 3 -
      108 * (z 0 * 1 * z 1) ^ 2 = _
    unfold qAff; ring
  · have hvec : Fin.insertNth (α := fun _ => ℂ) (2 : Fin 3) 1 z = ![z 0, z 1, 1] := by
      ext k; fin_cases k
      · exact Fin.insertNth_apply_succAbove (α := fun _ => ℂ) 2 1 z 0
      · exact Fin.insertNth_apply_succAbove (α := fun _ => ℂ) 2 1 z 1
      · exact Fin.insertNth_apply_same (α := fun _ => ℂ) 2 1 z
    change FVal (Fin.insertNth (α := fun _ => ℂ) (2 : Fin 3) 1 z) = _
    rw [hvec]
    change (z 0 ^ 2 + z 1 ^ 2 + 1 ^ 2 - 2 * z 0 * z 1 - 2 * z 1 * 1 - 2 * 1 * z 0) ^ 3 -
      108 * (z 0 * z 1 * 1) ^ 2 = _
    unfold qAff; ring

lemma singular_points_G {a b : ℂ} (hG : GAff a b = 0) (hda : dGa a b = 0) (hdb : dGb a b = 0) :
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
  by_cases hq : qAff a b = 0
  · have hab : a * b = 0 := by
      have h1 : 108 * (a * b) ^ 2 = 0 := by
        unfold GAff at hG
        linear_combination -hG + (qAff a b) ^ 2 * hq
      have h2 : (a * b) ^ 2 = 0 := by
        apply mul_left_cancel₀ (by norm_num : (108 : ℂ) ≠ 0)
        simpa using h1
      exact eq_zero_of_pow_eq_zero h2
    rcases mul_eq_zero.mp hab with rfl | rfl
    · left
      refine ⟨rfl, ?_⟩
      have hb : (b - 1) ^ 2 = 0 := by
        unfold qAff at hq; linear_combination hq
      exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hb)
    · right
      refine ⟨?_, rfl⟩
      have ha : (a - 1) ^ 2 = 0 := by
        unfold qAff at hq; linear_combination hq
      exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero ha)
  · exfalso
    have hq3 : (qAff a b) ^ 3 = 108 * a ^ 2 * b ^ 2 := sub_eq_zero.mp hG
    have ha0 : a ≠ 0 := by
      intro h; subst h; simp at hq3; exact hq hq3
    have hb0 : b ≠ 0 := by
      intro h; subst h; simp at hq3; exact hq hq3
    have hda' : (qAff a b) ^ 2 * (a - b - 1) = 36 * a * b ^ 2 := by
      unfold dGa at hda
      have h1 : (qAff a b) ^ 2 * (a - b - 1) - 36 * a * b ^ 2 = 0 :=
        mul_left_cancel₀ (by norm_num : (6 : ℂ) ≠ 0) (by simpa using hda)
      exact sub_eq_zero.mp h1
    have hdb' : (qAff a b) ^ 2 * (b - a - 1) = 36 * a ^ 2 * b := by
      unfold dGb at hdb
      have h1 : (qAff a b) ^ 2 * (b - a - 1) - 36 * a ^ 2 * b = 0 :=
        mul_left_cancel₀ (by norm_num : (6 : ℂ) ≠ 0) (by simpa using hdb)
      exact sub_eq_zero.mp h1
    have h3a : 3 * a * (a - b - 1) = qAff a b := by
      have hmul : 36 * a * b ^ 2 * (3 * a * (a - b - 1)) = 36 * a * b ^ 2 * qAff a b := by
        calc 36 * a * b ^ 2 * (3 * a * (a - b - 1))
            = 108 * a ^ 2 * b ^ 2 * (a - b - 1) := by ring
          _ = (qAff a b) ^ 3 * (a - b - 1) := by rw [← hq3]
          _ = (qAff a b) ^ 2 * (a - b - 1) * qAff a b := by ring
          _ = 36 * a * b ^ 2 * qAff a b := by rw [hda']
      exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num) ha0) (pow_ne_zero 2 hb0)) hmul
    have h3b : 3 * b * (b - a - 1) = qAff a b := by
      have hmul : 36 * a ^ 2 * b * (3 * b * (b - a - 1)) = 36 * a ^ 2 * b * qAff a b := by
        calc 36 * a ^ 2 * b * (3 * b * (b - a - 1))
            = 108 * a ^ 2 * b ^ 2 * (b - a - 1) := by ring
          _ = (qAff a b) ^ 3 * (b - a - 1) := by rw [← hq3]
          _ = (qAff a b) ^ 2 * (b - a - 1) * qAff a b := by ring
          _ = 36 * a ^ 2 * b * qAff a b := by rw [hdb']
      exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 ha0)) hb0) hmul
    have hfac : (a - b) * (a + b - 1) = 0 := by
      have h1 : 3 * ((a - b) * (a + b - 1)) = 0 := by linear_combination h3a - h3b
      exact mul_left_cancel₀ (by norm_num : (3 : ℂ) ≠ 0) (by simpa using h1)
    rcases mul_eq_zero.mp hfac with hab | hab
    · have hba : b = a := (sub_eq_zero.mp hab).symm
      rw [hba] at h3a hq3
      have ha1 : a = 1 := by
        unfold qAff at h3a
        linear_combination h3a
      rw [ha1] at hq3
      simp [qAff] at hq3
      norm_num at hq3
    · have hba : b = 1 - a := by linear_combination hab
      rw [hba] at h3a hb0
      have h0 : 2 * a * (1 - a) = 0 := by
        unfold qAff at h3a
        linear_combination -h3a
      have h1 : a * (1 - a) = 0 :=
        mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (by linear_combination h0)
      rcases mul_eq_zero.mp h1 with h | h
      · exact ha0 h
      · exact hb0 h

lemma hasFDerivAt_GAffFun (x : Fin 2 → ℂ) :
    HasFDerivAt GAffFun
      (dGa (x 0) (x 1) • ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2) +
       dGb (x 0) (x 1) • ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)) x := by
  let p0 : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 0
  let p1 : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 1
  have h0 : HasFDerivAt (fun z : Fin 2 → ℂ => z 0) p0 x := p0.hasFDerivAt
  have h1 : HasFDerivAt (fun z : Fin 2 → ℂ => z 1) p1 x := p1.hasFDerivAt
  have hq : HasFDerivAt (fun z : Fin 2 → ℂ => qAff (z 0) (z 1))
      ((2 * (x 0 - x 1 - 1)) • p0 + (2 * (x 1 - x 0 - 1)) • p1) x := by
    have hr := (((((h0.pow 2).add (h1.pow 2)).add (hasFDerivAt_const (1 : ℂ) x)).sub
      (((hasFDerivAt_const (2 : ℂ) x).mul h0).mul h1)).sub
      ((hasFDerivAt_const (2 : ℂ) x).mul h0)).sub
      ((hasFDerivAt_const (2 : ℂ) x).mul h1)
    exact hr.congr_fderiv (by ext v; simp [p0, p1]; ring)
  have hG := (hq.pow 3).sub (((hasFDerivAt_const (108 : ℂ) x).mul (h0.pow 2)).mul (h1.pow 2))
  exact hG.congr_fderiv (by ext v; simp [p0, p1, dGa, dGb, qAff]; ring)

lemma analyticOnNhd_GAffFun : AnalyticOnNhd ℂ GAffFun Set.univ := by
  intro x _
  have h0 : AnalyticAt ℂ (fun z : Fin 2 → ℂ => z 0) x :=
    (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)).analyticAt x
  have h1 : AnalyticAt ℂ (fun z : Fin 2 → ℂ => z 1) x :=
    (ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)).analyticAt x
  have hq : AnalyticAt ℂ (fun z : Fin 2 → ℂ => qAff (z 0) (z 1)) x := by
    unfold qAff
    exact (((((h0.pow 2).add (h1.pow 2)).add analyticAt_const).sub
      ((analyticAt_const.mul h0).mul h1)).sub (analyticAt_const.mul h0)).sub
      (analyticAt_const.mul h1)
  unfold GAffFun GAff
  exact (hq.pow 3).sub ((analyticAt_const.mul (h0.pow 2)).mul (h1.pow 2))

/-! ### Local analytic branches at `(0, 1)` via the complex inverse function theorem -/

def RBranch (p : ℂ × ℂ) : ℂ :=
  12 * p.1 ^ 2 + 4 * p.1 * (p.1 + 1) * p.2 - p.2 ^ 4

noncomputable def sBranch (p : ℂ × ℂ) : ℂ :=
  Complex.exp (Complex.log (RBranch p) / 2)

noncomputable def HBranch (ε : ℂ) (p : ℂ × ℂ) : ℂ :=
  2 * p.1 * (p.1 - 1) - ε * p.2 * sBranch p

noncomputable def PhiBranch (ε : ℂ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (p.1, HBranch ε p)

def dR_b (p : ℂ × ℂ) : ℂ := 24 * p.1 + 4 * (2 * p.1 + 1) * p.2
def dR_u (p : ℂ × ℂ) : ℂ := 4 * p.1 * (p.1 + 1) - 4 * p.2 ^ 3

noncomputable def dH_b (ε : ℂ) (p : ℂ × ℂ) : ℂ :=
  4 * p.1 - 2 - ε * p.2 * (sBranch p * (dR_b p / (2 * RBranch p)))

noncomputable def dH_u (ε : ℂ) (p : ℂ × ℂ) : ℂ :=
  -ε * (sBranch p + p.2 * (sBranch p * (dR_u p / (2 * RBranch p))))

/-- Invertible 2x2 lower-triangular linear equivalence `(db, du) ↦ (db, α * db + β * du)`. -/
noncomputable def lowerTriEquiv (α β : ℂ) (hβ : β ≠ 0) : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => (v.1, α * v.1 + β * v.2)
      invFun := fun w => (w.1, β⁻¹ * (w.2 - α * w.1))
      map_add' := fun x y => by ext <;> simp <;> ring
      map_smul' := fun c x => by ext <;> simp <;> ring
      left_inv := fun v => by
        ext
        · rfl
        · simp [hβ]
      right_inv := fun w => by
        ext
        · rfl
        · simp [hβ] }

lemma sBranch_sq {p : ℂ × ℂ} (hre : 0 < (RBranch p).re) :
    (sBranch p) ^ 2 = RBranch p := by
  have hne : RBranch p ≠ 0 := by
    intro h; rw [h] at hre; simp at hre
  unfold sBranch
  rw [sq, ← Complex.exp_add]
  have hhalf : Complex.log (RBranch p) / 2 + Complex.log (RBranch p) / 2 = Complex.log (RBranch p) := by
    ring
  rw [hhalf, Complex.exp_log hne]

lemma hasStrictFDerivAt_PhiBranch (ε : ℂ) {p : ℂ × ℂ} (hre : 0 < (RBranch p).re) :
    HasStrictFDerivAt (PhiBranch ε)
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).prod
        (dH_b ε p • ContinuousLinearMap.fst ℂ ℂ ℂ +
         dH_u ε p • ContinuousLinearMap.snd ℂ ℂ ℂ)) p := by
  let f1 : (ℂ × ℂ) →L[ℂ] ℂ := ContinuousLinearMap.fst ℂ ℂ ℂ
  let f2 : (ℂ × ℂ) →L[ℂ] ℂ := ContinuousLinearMap.snd ℂ ℂ ℂ
  have h1 : HasStrictFDerivAt (fun x : ℂ × ℂ => x.1) f1 p := f1.hasStrictFDerivAt
  have h2 : HasStrictFDerivAt (fun x : ℂ × ℂ => x.2) f2 p := f2.hasStrictFDerivAt
  have hR : HasStrictFDerivAt RBranch (dR_b p • f1 + dR_u p • f2) p := by
    have htmp := (((hasStrictFDerivAt_const (12 : ℂ) p).mul (h1.pow 2)).add
      ((((hasStrictFDerivAt_const (4 : ℂ) p).mul h1).mul
        (h1.add (hasStrictFDerivAt_const (1 : ℂ) p))).mul h2)).sub (h2.pow 4)
    exact htmp.congr_fderiv (ContinuousLinearMap.ext fun v => by simp [f1, f2, dR_b, dR_u]; ring)
  have hslit : RBranch p ∈ Complex.slitPlane := Or.inl hre
  have hlog : HasStrictDerivAt Complex.log (RBranch p)⁻¹ (RBranch p) :=
    Complex.hasStrictDerivAt_log hslit
  have hlogR : HasStrictFDerivAt (fun x => Complex.log (RBranch x) / 2)
      (((2 * RBranch p)⁻¹ * dR_b p) • f1 + ((2 * RBranch p)⁻¹ * dR_u p) • f2) p := by
    have h1' : HasStrictFDerivAt (fun x => (2 : ℂ)⁻¹ * Complex.log (RBranch x))
        ((2 : ℂ)⁻¹ • ((RBranch p)⁻¹ • (dR_b p • f1 + dR_u p • f2))) p :=
      (hlog.comp_hasStrictFDerivAt p hR).const_mul (2 : ℂ)⁻¹
    have h2' : (fun x : ℂ × ℂ => Complex.log (RBranch x) / 2) =
        fun x => (2 : ℂ)⁻¹ * Complex.log (RBranch x) := by
      ext x; rw [div_eq_inv_mul]
    rw [h2']
    exact h1'.congr_fderiv (ContinuousLinearMap.ext fun v => by simp [f1, f2]; ring)
  have hs : HasStrictFDerivAt sBranch
      ((sBranch p * (dR_b p / (2 * RBranch p))) • f1 +
       (sBranch p * (dR_u p / (2 * RBranch p))) • f2) p := by
    have hc := (Complex.hasStrictDerivAt_exp (Complex.log (RBranch p) / 2)).comp_hasStrictFDerivAt p hlogR
    exact hc.congr_fderiv (ContinuousLinearMap.ext fun v => by simp [sBranch, f1, f2, div_eq_mul_inv]; ring)
  have hH : HasStrictFDerivAt (HBranch ε) (dH_b ε p • f1 + dH_u ε p • f2) p := by
    have htmp := (((hasStrictFDerivAt_const (2 : ℂ) p).mul h1).mul
      (h1.sub (hasStrictFDerivAt_const (1 : ℂ) p))).sub
      (((hasStrictFDerivAt_const ε p).mul h2).mul hs)
    exact htmp.congr_fderiv (ContinuousLinearMap.ext fun v => by simp [f1, f2, dH_b, dH_u]; ring)
  exact h1.prodMk hH

lemma exists_analytic_branch (ε : ℂ) (hε : ε = 1 ∨ ε = -1) :
    ∃ (δ ρ : ℝ) (φ : ℂ → ℂ),
      0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < ρ ∧
      φ 1 = 0 ∧
      AnalyticOnNhd ℂ φ (Metric.ball 1 δ) ∧
      (∀ b ∈ Metric.ball (1 : ℂ) δ, 0 < (RBranch (b, φ b)).re ∧ HBranch ε (b, φ b) = 0) ∧
      (∀ b u : ℂ, b ∈ Metric.ball (1 : ℂ) δ → u ∈ Metric.ball (0 : ℂ) ρ →
        HBranch ε (b, u) = 0 → u = φ b) := by
  have hR10 : RBranch (1, 0) = 12 := by simp [RBranch]
  have hre10 : 0 < (RBranch (1, 0)).re := by rw [hR10]; norm_num
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hs10 : sBranch (1, 0) ≠ 0 := Complex.exp_ne_zero _
  have hdHu10 : dH_u ε (1, 0) ≠ 0 := by
    unfold dH_u
    simp [mul_ne_zero, hε0, hs10]
  have hPhi10 : PhiBranch ε (1, 0) = (1, 0) := by
    simp [PhiBranch, HBranch]
  let L0 := lowerTriEquiv (dH_b ε (1, 0)) (dH_u ε (1, 0)) hdHu10
  have hderiv10 : HasStrictFDerivAt (PhiBranch ε) (L0 : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (1, 0) := by
    convert hasStrictFDerivAt_PhiBranch ε hre10 using 1
    ext v <;> simp [L0, lowerTriEquiv]
  let e := hderiv10.toOpenPartialHomeomorph (PhiBranch ε)
  have h10_src : ((1 : ℂ), (0 : ℂ)) ∈ e.source := hderiv10.mem_toOpenPartialHomeomorph_source
  have h10_tgt : ((1 : ℂ), (0 : ℂ)) ∈ e.target := by
    rw [← hPhi10]; exact hderiv10.image_mem_toOpenPartialHomeomorph_target
  have hcontR : Continuous RBranch := by
    unfold RBranch; fun_prop
  have hopen_re : IsOpen {p : ℂ × ℂ | 0 < (RBranch p).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp hcontR)
  have hcont_dHu : ContinuousOn (dH_u ε) {p : ℂ × ℂ | 0 < (RBranch p).re} := by
    intro p hp
    have hpre : 0 < (RBranch p).re := hp
    have hslit : RBranch p ∈ Complex.slitPlane := Or.inl hpre
    have hRne : RBranch p ≠ 0 := by intro h; rw [h] at hpre; simp at hpre
    have hclog : ContinuousAt (fun x => Complex.log (RBranch x)) p :=
      (Complex.hasStrictDerivAt_log hslit).hasDerivAt.continuousAt.comp hcontR.continuousAt
    have hcs : ContinuousAt sBranch p := by
      unfold sBranch
      exact Complex.continuous_exp.continuousAt.comp (hclog.div_const 2)
    have hcdRu : ContinuousAt dR_u p := by unfold dR_u; fun_prop
    unfold dH_u
    exact (continuousAt_const.mul (hcs.add (continuous_snd.continuousAt.mul
      (hcs.mul (hcdRu.div (continuousAt_const.mul hcontR.continuousAt)
        (mul_ne_zero (by norm_num) hRne)))))).continuousWithinAt
  have hopen_good : IsOpen ({p : ℂ × ℂ | 0 < (RBranch p).re} ∩ {p | dH_u ε p ≠ 0}) := by
    rw [isOpen_iff_mem_nhds]
    intro p ⟨hpre, hne⟩
    have h1 : {x | 0 < (RBranch x).re} ∈ 𝓝 p := hopen_re.mem_nhds hpre
    have hcont_at : ContinuousAt (dH_u ε) p := (hcont_dHu p hpre).continuousAt h1
    have h2 : {x | dH_u ε x ≠ 0} ∈ 𝓝 p := hcont_at.eventually_ne hne
    exact Filter.inter_mem h1 h2
  have h10_good : ((1 : ℂ), (0 : ℂ)) ∈ e.source ∩ ({p | 0 < (RBranch p).re} ∩ {p | dH_u ε p ≠ 0}) :=
    ⟨h10_src, hre10, hdHu10⟩
  have hopen_src_good : IsOpen (e.source ∩ ({p | 0 < (RBranch p).re} ∩ {p | dH_u ε p ≠ 0})) :=
    e.open_source.inter hopen_good
  have hopen_W : IsOpen (e.target ∩ e.symm ⁻¹' (e.source ∩ ({p | 0 < (RBranch p).re} ∩ {p | dH_u ε p ≠ 0}))) :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target hopen_src_good
  have h10_W : ((1 : ℂ), (0 : ℂ)) ∈
      e.target ∩ e.symm ⁻¹' (e.source ∩ ({p | 0 < (RBranch p).re} ∩ {p | dH_u ε p ≠ 0})) := by
    refine ⟨h10_tgt, ?_⟩
    have hsym : e.symm (1, 0) = (1, 0) := by
      have := e.left_inv h10_src
      simpa [e, HasStrictFDerivAt.toOpenPartialHomeomorph_coe, hPhi10] using this
    simpa [hsym] using h10_good
  obtain ⟨r1, hr1_pos, hr1_sub⟩ := Metric.isOpen_iff.mp hopen_src_good (1, 0) h10_good
  obtain ⟨r2, hr2_pos, hr2_sub⟩ := Metric.isOpen_iff.mp hopen_W (1, 0) h10_W
  let δ := min (min r1 r2) (1 / 2)
  let ρ := r1
  have hδ_pos : 0 < δ := lt_min (lt_min hr1_pos hr2_pos) (by norm_num)
  have hδ_le : δ ≤ 1 / 2 := min_le_right _ _
  let φ : ℂ → ℂ := fun b => (e.symm (b, 0)).2
  have hmemW : ∀ b ∈ Metric.ball (1 : ℂ) δ,
      (b, (0 : ℂ)) ∈ e.target ∩ e.symm ⁻¹' (e.source ∩ ({p | 0 < (RBranch p).re} ∩ {p | dH_u ε p ≠ 0})) := by
    intro b hb
    apply hr2_sub
    rw [Metric.mem_ball, Prod.dist_eq]
    simp only [dist_self, max_eq_left dist_nonneg]
    exact lt_of_lt_of_le (Metric.mem_ball.mp hb) (le_trans (min_le_left _ _) (min_le_right _ _))
  have hsym_eq : ∀ b ∈ Metric.ball (1 : ℂ) δ, e.symm (b, 0) = (b, φ b) := by
    intro b hb
    have hW := hmemW b hb
    have hinv := e.right_inv hW.1
    change PhiBranch ε (e.symm (b, 0)) = (b, 0) at hinv
    have h1eq : (e.symm (b, 0)).1 = b := congrArg Prod.fst hinv
    exact Prod.ext h1eq rfl
  have hφ1 : φ 1 = 0 := by
    have h1 : e.symm (1, 0) = (1, 0) := by
      have := e.left_inv h10_src
      simpa [e, HasStrictFDerivAt.toOpenPartialHomeomorph_coe, hPhi10] using this
    simp [φ, h1]
  have hdiff : DifferentiableOn ℂ φ (Metric.ball 1 δ) := by
    intro b hb
    have hW := hmemW b hb
    set p := e.symm (b, 0) with hp_def
    have hpre : 0 < (RBranch p).re := hW.2.2.1
    have hne : dH_u ε p ≠ 0 := hW.2.2.2
    let Lp := lowerTriEquiv (dH_b ε p) (dH_u ε p) hne
    have hdp : HasFDerivAt (PhiBranch ε) (Lp : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) p := by
      convert (hasStrictFDerivAt_PhiBranch ε hpre).hasFDerivAt using 1
      ext v <;> simp [Lp, lowerTriEquiv]
    have hcont_symm : ContinuousAt e.symm (b, 0) :=
      (e.continuousOn_symm (b, 0) hW.1).continuousAt (e.open_target.mem_nhds hW.1)
    have hfg : ∀ᶠ y in 𝓝 (b, (0 : ℂ)), PhiBranch ε (e.symm y) = y :=
      Filter.eventually_of_mem (e.open_target.mem_nhds hW.1) fun y hy => e.right_inv hy
    have hdsymm : HasFDerivAt e.symm (Lp.symm : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (b, 0) :=
      hdp.of_local_left_inverse hcont_symm hfg
    have hline : HasFDerivAt (fun z : ℂ => (z, (0 : ℂ)))
        ((ContinuousLinearMap.id ℂ ℂ).prod (0 : ℂ →L[ℂ] ℂ)) b :=
      (hasFDerivAt_id b).prodMk (hasFDerivAt_const (0 : ℂ) b)
    have hcomp := (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp b (hdsymm.comp b hline)
    exact hcomp.differentiableAt.differentiableWithinAt
  have hana : AnalyticOnNhd ℂ φ (Metric.ball 1 δ) :=
    hdiff.analyticOnNhd Metric.isOpen_ball
  refine ⟨δ, ρ, φ, hδ_pos, hδ_le, hr1_pos, hφ1, hana, ?_, ?_⟩
  · intro b hb
    have hW := hmemW b hb
    have hse := hsym_eq b hb
    refine ⟨by simpa [hse] using hW.2.2.1, ?_⟩
    have hinv := e.right_inv hW.1
    change PhiBranch ε (e.symm (b, 0)) = (b, 0) at hinv
    rw [hse] at hinv
    exact congrArg Prod.snd hinv
  · intro b u hb hu hH0
    have hbu_src : (b, u) ∈ e.source := by
      have h1 : (b, u) ∈ Metric.ball ((1 : ℂ), (0 : ℂ)) r1 := by
        rw [Metric.mem_ball, Prod.dist_eq]
        exact max_lt
          (lt_of_lt_of_le (Metric.mem_ball.mp hb) (le_trans (min_le_left _ _) (min_le_left _ _)))
          (Metric.mem_ball.mp hu)
      exact (hr1_sub h1).1
    have hPhi : PhiBranch ε (b, u) = (b, 0) := Prod.ext rfl hH0
    have hleft := e.left_inv hbu_src
    change e.symm (PhiBranch ε (b, u)) = (b, u) at hleft
    rw [hPhi] at hleft
    exact (congrArg Prod.snd hleft).symm

lemma hasSmoothBranches_at_01 :
    ∃ U : Set (Fin 2 → ℂ), IsOpen U ∧ (![0, 1] : Fin 2 → ℂ) ∈ U ∧
      ∃ (k : ℕ) (g : Fin (k + 1) → (Fin 2 → ℂ) → ℂ),
        (∀ j, AnalyticOnNhd ℂ (g j) U ∧ g j ![0, 1] = 0 ∧ fderiv ℂ (g j) ![0, 1] ≠ 0) ∧
        (∀ y ∈ U, (GAffFun y = 0 ↔ ∃ j, g j y = 0)) := by
  obtain ⟨δ1, ρ1, φ1, hδ1, hδ1le, hρ1, hφ1_1, hana1, hgood1, huniq1⟩ :=
    exists_analytic_branch 1 (Or.inl rfl)
  obtain ⟨δ2, ρ2, φ2, hδ2, hδ2le, hρ2, hφ2_1, hana2, hgood2, huniq2⟩ :=
    exists_analytic_branch (-1) (Or.inr rfl)
  let δ := min δ1 δ2
  let ρ := min ρ1 ρ2
  have hδ : 0 < δ := lt_min hδ1 hδ2
  have hδle : δ ≤ 1 / 2 := le_trans (min_le_left _ _) hδ1le
  have hρ : 0 < ρ := lt_min hρ1 hρ2
  -- Also ensure `0 < (RBranch (b, u)).re` on `ball 1 δ' × ball 0 ρ'`
  have hcontR : Continuous RBranch := by unfold RBranch; fun_prop
  have hopen_re : IsOpen {p : ℂ × ℂ | 0 < (RBranch p).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp hcontR)
  obtain ⟨rR, hrR_pos, hrR_sub⟩ :=
    Metric.isOpen_iff.mp hopen_re (1, 0) (by simp [RBranch])
  let δ' := min δ rR
  let ρ' := min ρ rR
  have hδ' : 0 < δ' := lt_min hδ hrR_pos
  have hδ'le : δ' ≤ 1 / 2 := le_trans (min_le_left _ _) hδle
  have hρ' : 0 < ρ' := lt_min hρ hrR_pos
  let η := ρ' ^ 3 / 4
  have hη : 0 < η := div_pos (pow_pos hρ' 3) (by norm_num)
  let U : Set (Fin 2 → ℂ) :=
    ((fun y : Fin 2 → ℂ => y 0) ⁻¹' Metric.ball (0 : ℂ) η) ∩
    ((fun y : Fin 2 → ℂ => y 1) ⁻¹' Metric.ball (1 : ℂ) δ')
  have hUopen : IsOpen U :=
    (Metric.isOpen_ball.preimage (continuous_apply (0 : Fin 2))).inter
      (Metric.isOpen_ball.preimage (continuous_apply (1 : Fin 2)))
  have h01U : (![0, 1] : Fin 2 → ℂ) ∈ U := by
    simp [U, Metric.mem_ball, hη, hδ']
  let g1 : (Fin 2 → ℂ) → ℂ := fun y => y 0 - (φ1 (y 1)) ^ 3 / (2 * y 1)
  let g2 : (Fin 2 → ℂ) → ℂ := fun y => y 0 - (φ2 (y 1)) ^ 3 / (2 * y 1)
  let g : Fin 2 → (Fin 2 → ℂ) → ℂ := ![g1, g2]
  have hy1_ne : ∀ y ∈ U, y 1 ≠ 0 := by
    intro y hy h0
    have hd : dist (y 1) 1 < δ' := Metric.mem_ball.mp hy.2
    rw [h0, dist_zero_left, norm_one] at hd
    linarith
  have hbranch_ana (φ : ℂ → ℂ) (hφa : AnalyticOnNhd ℂ φ (Metric.ball 1 δ')) :
      AnalyticOnNhd ℂ (fun y : Fin 2 → ℂ => y 0 - (φ (y 1)) ^ 3 / (2 * y 1)) U := by
    intro y hy
    have h0 : AnalyticAt ℂ (fun z : Fin 2 → ℂ => z 0) y :=
      (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)).analyticAt y
    have h1 : AnalyticAt ℂ (fun z : Fin 2 → ℂ => z 1) y :=
      (ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)).analyticAt y
    have hφy : AnalyticAt ℂ (fun z : Fin 2 → ℂ => φ (z 1)) y :=
      AnalyticAt.comp (g := φ) (f := fun z : Fin 2 → ℂ => z 1) (hφa (y 1) hy.2) h1
    exact h0.sub ((hφy.pow 3).div (analyticAt_const.mul h1)
      (mul_ne_zero (by norm_num) (hy1_ne y hy)))
  have hbranch_fderiv (φ : ℂ → ℂ) (hφ1 : φ 1 = 0)
      (hφa : AnalyticOnNhd ℂ φ (Metric.ball 1 δ')) :
      fderiv ℂ (fun y : Fin 2 → ℂ => y 0 - (φ (y 1)) ^ 3 / (2 * y 1)) ![0, 1] ≠ 0 := by
    have hφd : DifferentiableAt ℂ φ 1 := (hφa 1 (Metric.mem_ball_self hδ')).differentiableAt
    have hcube : HasDerivAt (fun b : ℂ => (φ b) ^ 3) 0 1 := by
      have h := (hφd.hasDerivAt).pow 3
      exact h.congr_deriv (by simp [hφ1])
    have hquot : HasDerivAt (fun b : ℂ => (φ b) ^ 3 / (2 * b)) 0 1 := by
      have hden : HasDerivAt (fun b : ℂ => 2 * b) 2 1 := by
        simpa using (hasDerivAt_id (1 : ℂ)).const_mul (2 : ℂ)
      have h := hcube.div hden (by norm_num)
      exact h.congr_deriv (by simp [hφ1])
    have hcomp : HasFDerivAt (fun y : Fin 2 → ℂ => (φ (y 1)) ^ 3 / (2 * y 1))
        (0 : (Fin 2 → ℂ) →L[ℂ] ℂ) ![0, 1] := by
      have h := hquot.comp_hasFDerivAt (![0, 1] : Fin 2 → ℂ)
        (ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)).hasFDerivAt
      exact h.congr_fderiv (ContinuousLinearMap.ext fun v => by simp)
    have hfd : HasFDerivAt (fun y : Fin 2 → ℂ => y 0 - (φ (y 1)) ^ 3 / (2 * y 1))
        (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)) ![0, 1] := by
      have h := (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)).hasFDerivAt.sub hcomp
      exact h.congr_fderiv (by simp)
    rw [hfd.fderiv]
    intro heq
    have := congrArg (fun L : (Fin 2 → ℂ) →L[ℂ] ℂ => L ![1, 0]) heq
    simp at this
  have hsub1 : Metric.ball (1 : ℂ) δ' ⊆ Metric.ball (1 : ℂ) δ1 :=
    Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_left _ _))
  have hsub2 : Metric.ball (1 : ℂ) δ' ⊆ Metric.ball (1 : ℂ) δ2 :=
    Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_right _ _))
  refine ⟨U, hUopen, h01U, 1, g, ?_, ?_⟩
  · intro j
    fin_cases j
    · refine ⟨hbranch_ana φ1 (hana1.mono hsub1), by simp [g, g1, hφ1_1],
        hbranch_fderiv φ1 hφ1_1 (hana1.mono hsub1)⟩
    · refine ⟨hbranch_ana φ2 (hana2.mono hsub2), by simp [g, g2, hφ2_1],
        hbranch_fderiv φ2 hφ2_1 (hana2.mono hsub2)⟩
  · intro y hy
    have hbne : y 1 ≠ 0 := hy1_ne y hy
    constructor
    · intro hG0
      by_cases ha0 : y 0 = 0
      · have hb1 : y 1 = 1 := by
          unfold GAffFun GAff qAff at hG0
          rw [ha0] at hG0
          have h1 : (y 1 - 1) ^ 6 = 0 := by linear_combination hG0
          exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h1)
        refine ⟨0, ?_⟩
        simp [g, g1, ha0, hb1, hφ1_1]
      · have hq3 : (qAff (y 0) (y 1)) ^ 3 = 108 * (y 0) ^ 2 * (y 1) ^ 2 := sub_eq_zero.mp hG0
        have hqne : qAff (y 0) (y 1) ≠ 0 := by
          intro hq0
          rw [hq0] at hq3
          have h0 : (y 0) ^ 2 * (y 1) ^ 2 = 0 :=
            mul_left_cancel₀ (by norm_num : (108 : ℂ) ≠ 0) (by linear_combination -hq3)
          rcases mul_eq_zero.mp h0 with h | h
          · exact ha0 (eq_zero_of_pow_eq_zero h)
          · exact hbne (eq_zero_of_pow_eq_zero h)
        let u : ℂ := 6 * y 0 * y 1 / qAff (y 0) (y 1)
        have hu2 : qAff (y 0) (y 1) = 3 * u ^ 2 := by
          unfold u
          field_simp [hqne]
          linear_combination hq3
        have hu3 : u ^ 3 = 2 * y 0 * y 1 := by
          have h1 : (6 * y 0 * y 1) ^ 3 = 2 * y 0 * y 1 * (qAff (y 0) (y 1)) ^ 3 := by
            rw [hq3]; ring
          unfold u
          rw [div_pow, h1, mul_div_cancel_right₀ _ (pow_ne_zero 3 hqne)]
        have hu_norm : ‖u‖ < ρ' := by
          have h3 : ‖u‖ ^ 3 = 2 * ‖y 0‖ * ‖y 1‖ := by
            rw [← norm_pow, hu3, norm_mul, norm_mul]
            norm_num
          have hy0 : ‖y 0‖ < η := by simpa [Metric.mem_ball] using hy.1
          have hy1 : ‖y 1‖ < 3 / 2 := by
            have hd : ‖y 1 - 1‖ < δ' := by simpa [Metric.mem_ball, dist_eq_norm] using hy.2
            calc ‖y 1‖ = ‖(y 1 - 1) + 1‖ := by ring_nf
              _ ≤ ‖y 1 - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
              _ < δ' + 1 := by simp [hd]
              _ ≤ 3 / 2 := by linarith
          have hlt : ‖u‖ ^ 3 < ρ' ^ 3 := by
            calc ‖u‖ ^ 3 = 2 * ‖y 0‖ * ‖y 1‖ := h3
              _ < 2 * η * (3 / 2) := by
                  have hnn0 : 0 ≤ ‖y 0‖ := norm_nonneg _
                  have hnn1 : 0 ≤ ‖y 1‖ := norm_nonneg _
                  nlinarith
              _ = 3 / 4 * ρ' ^ 3 := by unfold η; ring
              _ < ρ' ^ 3 := by nlinarith [pow_pos hρ' 3]
          by_contra hge
          push_neg at hge
          have hge3 : ρ' ^ 3 ≤ ‖u‖ ^ 3 := pow_le_pow_left₀ (le_of_lt hρ') hge 3
          linarith
        have hre_bu : 0 < (RBranch (y 1, u)).re := by
          apply hrR_sub
          rw [Metric.mem_ball, Prod.dist_eq]
          exact max_lt
            (lt_of_lt_of_le (Metric.mem_ball.mp hy.2) (min_le_right _ _))
            (by simpa [Metric.mem_ball, dist_eq_norm] using lt_of_lt_of_le hu_norm (min_le_right _ _))
        have hsq : (2 * y 1 * (y 1 - 1)) ^ 2 = (u * sBranch (y 1, u)) ^ 2 := by
          conv_rhs => rw [mul_pow, sBranch_sq hre_bu]
          unfold RBranch
          have hq_id : 4 * (y 1) ^ 2 * qAff (y 0) (y 1) =
              4 * (y 1) ^ 2 * (y 1 - 1) ^ 2 - 4 * y 1 * (y 1 + 1) * (2 * y 0 * y 1) +
                (2 * y 0 * y 1) ^ 2 := by
            unfold qAff; ring
          rw [hu2, ← hu3] at hq_id
          linear_combination -hq_id
        have hfac : HBranch 1 (y 1, u) * HBranch (-1) (y 1, u) = 0 := by
          unfold HBranch
          linear_combination hsq
        rcases mul_eq_zero.mp hfac with hH1 | hH2
        · have hu_eq : u = φ1 (y 1) :=
            huniq1 (y 1) u (hsub1 hy.2)
              (by simpa [Metric.mem_ball] using lt_of_lt_of_le hu_norm (le_trans (min_le_left _ _) (min_le_left _ _)))
              hH1
          refine ⟨0, ?_⟩
          change y 0 - (φ1 (y 1)) ^ 3 / (2 * y 1) = 0
          rw [← hu_eq, hu3]
          field_simp [hbne]
          ring
        · have hu_eq : u = φ2 (y 1) :=
            huniq2 (y 1) u (hsub2 hy.2)
              (by simpa [Metric.mem_ball] using lt_of_lt_of_le hu_norm (le_trans (min_le_left _ _) (min_le_right _ _)))
              hH2
          refine ⟨1, ?_⟩
          change y 0 - (φ2 (y 1)) ^ 3 / (2 * y 1) = 0
          rw [← hu_eq, hu3]
          field_simp [hbne]
          ring
    · rintro ⟨j, hj⟩
      have hsolve (ε : ℂ) (hε2 : ε ^ 2 = 1) (φ : ℂ → ℂ)
          (hre : 0 < (RBranch (y 1, φ (y 1))).re)
          (hH0 : HBranch ε (y 1, φ (y 1)) = 0)
          (hy0 : y 0 - (φ (y 1)) ^ 3 / (2 * y 1) = 0) : GAffFun y = 0 := by
        set u := φ (y 1)
        have hu3 : 2 * y 0 * y 1 = u ^ 3 := by
          have h1 : y 0 = u ^ 3 / (2 * y 1) := sub_eq_zero.mp hy0
          rw [h1]; field_simp [hbne]
        have hsq : (2 * y 1 * (y 1 - 1)) ^ 2 = u ^ 2 * RBranch (y 1, u) := by
          have h1 : 2 * y 1 * (y 1 - 1) = ε * u * sBranch (y 1, u) := sub_eq_zero.mp hH0
          rw [h1, mul_pow, mul_pow, hε2, one_mul, sBranch_sq hre]
        have hq4 : 4 * (y 1) ^ 2 * qAff (y 0) (y 1) = 4 * (y 1) ^ 2 * (3 * u ^ 2) := by
          have hq_id : 4 * (y 1) ^ 2 * qAff (y 0) (y 1) =
              (2 * y 1 * (y 1 - 1)) ^ 2 - 4 * y 1 * (y 1 + 1) * (2 * y 0 * y 1) +
                (2 * y 0 * y 1) ^ 2 := by
            unfold qAff; ring
          rw [hq_id, hsq, hu3]
          unfold RBranch
          ring
        have hq : qAff (y 0) (y 1) = 3 * u ^ 2 :=
          mul_left_cancel₀ (mul_ne_zero (by norm_num) (pow_ne_zero 2 hbne)) hq4
        unfold GAffFun GAff
        rw [hq]
        have h108 : 108 * (y 0) ^ 2 * (y 1) ^ 2 = 27 * (2 * y 0 * y 1) ^ 2 := by ring
        rw [h108, hu3]
        ring
      fin_cases j
      · exact hsolve 1 (by norm_num) φ1 (hgood1 (y 1) (hsub1 hy.2)).1
          (hgood1 (y 1) (hsub1 hy.2)).2 hj
      · exact hsolve (-1) (by norm_num) φ2 (hgood2 (y 1) (hsub2 hy.2)).1
          (hgood2 (y 1) (hsub2 hy.2)).2 hj

noncomputable def swapFin2 : (Fin 2 → ℂ) ≃L[ℂ] (Fin 2 → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => ![z 1, z 0]
      invFun := fun z => ![z 1, z 0]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun c x => by ext i; fin_cases i <;> simp
      left_inv := fun z => by ext i; fin_cases i <;> simp
      right_inv := fun z => by ext i; fin_cases i <;> simp }

lemma GAffFun_swap (z : Fin 2 → ℂ) : GAffFun (swapFin2 z) = GAffFun z := by
  simp only [GAffFun, GAff, qAff, swapFin2, LinearEquiv.coe_toContinuousLinearEquiv',
    LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons]
  ring

lemma hasSmoothBranches_all : ∀ i : Fin 3, HasSmoothBranches (affineZeroLocus F i) := by
  intro i
  rw [affineZeroLocus_eq i]
  intro x hx
  simp only [Set.mem_setOf_eq] at hx
  by_cases hgrad : dGa (x 0) (x 1) = 0 ∧ dGb (x 0) (x 1) = 0
  · rcases singular_points_G hx hgrad.1 hgrad.2 with ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩
    · have hxeq : x = ![0, 1] := by ext j; fin_cases j <;> simp [hx0, hx1]
      rw [hxeq]
      simpa [Set.mem_setOf_eq] using hasSmoothBranches_at_01
    · have hxeq : x = ![1, 0] := by ext j; fin_cases j <;> simp [hx0, hx1]
      rw [hxeq]
      obtain ⟨U, hUopen, h01U, k, g, hg, hiff⟩ := hasSmoothBranches_at_01
      refine ⟨swapFin2 ⁻¹' U, hUopen.preimage swapFin2.continuous, ?_, k,
        fun j y => g j (swapFin2 y), ?_, ?_⟩
      · have hsw : swapFin2 ![1, 0] = ![0, 1] := by
          ext j; fin_cases j <;> simp [swapFin2]
        simpa [hsw] using h01U
      · intro j
        have hsw : swapFin2 ![1, 0] = ![0, 1] := by
          ext j; fin_cases j <;> simp [swapFin2]
        refine ⟨fun y hy => ((hg j).1 (swapFin2 y) hy).comp (swapFin2.toContinuousLinearMap.analyticAt y),
          by simpa [hsw] using (hg j).2.1, ?_⟩
        have hdg : HasFDerivAt (g j) (fderiv ℂ (g j) ![0, 1]) ![0, 1] :=
          ((hg j).1 ![0, 1] h01U).differentiableAt.hasFDerivAt
        have hcomp : HasFDerivAt (fun y => g j (swapFin2 y))
            ((fderiv ℂ (g j) ![0, 1]).comp swapFin2.toContinuousLinearMap) ![1, 0] := by
          rw [← hsw] at hdg
          exact hdg.comp ![1, 0] swapFin2.hasFDerivAt
        rw [hcomp.fderiv]
        intro hzero
        apply (hg j).2.2
        ext v
        have hv := congrArg (fun L : (Fin 2 → ℂ) →L[ℂ] ℂ => L (swapFin2.symm v)) hzero
        simpa using hv
      · intro y hy
        simp only [Set.mem_setOf_eq]
        rw [← GAffFun_swap y]
        exact hiff (swapFin2 y) hy
  · refine ⟨Set.univ, isOpen_univ, Set.mem_univ x, 0, fun _ => GAffFun, ?_, ?_⟩
    · intro j
      refine ⟨analyticOnNhd_GAffFun, hx, ?_⟩
      rw [(hasFDerivAt_GAffFun x).fderiv]
      intro hzero
      apply hgrad
      have h0 := congrArg (fun L : (Fin 2 → ℂ) →L[ℂ] ℂ => L ![1, 0]) hzero
      have h1 := congrArg (fun L : (Fin 2 → ℂ) →L[ℂ] ℂ => L ![0, 1]) hzero
      simp at h0 h1
      exact ⟨h0, h1⟩
    · intro y _
      simp

/-! ## Section 3: The `S_3` covering space and noncommutativity of `π_1(ℙ² \ C)` -/

abbrev UCompl := ↥((projectiveZeroLocus F)ᶜ)

def ESet : Set ((Fin 3 → ℂ) × (Fin 3 → ℂ)) :=
  {p | p.2 0 - p.2 1 = 1 ∧
       p.2 0 + p.2 1 + p.2 2 = 0 ∧
       (p.2 0) ^ 2 + (p.2 1) ^ 2 + (p.2 2) ^ 2 = 2 * f2Val p.1 ∧
       p.2 0 * p.2 1 * p.2 2 = -4 * (p.1 0 * p.1 1 * p.1 2) ∧
       Function.Injective p.2}

abbrev ESpace := ↥ESet

lemma disc_identity {v r : Fin 3 → ℂ}
    (hsum : r 0 + r 1 + r 2 = 0)
    (hsq : (r 0) ^ 2 + (r 1) ^ 2 + (r 2) ^ 2 = 2 * f2Val v)
    (hprod : r 0 * r 1 * r 2 = -4 * (v 0 * v 1 * v 2)) :
    4 * FVal v = ((r 0 - r 1) * (r 1 - r 2) * (r 2 - r 0)) ^ 2 := by
  have hr2 : r 2 = -(r 0 + r 1) := by linear_combination hsum
  have hf2 : f2Val v = (r 0) ^ 2 + r 0 * r 1 + (r 1) ^ 2 := by
    rw [hr2] at hsq; linear_combination -hsq / 2
  have hxyz : v 0 * v 1 * v 2 = r 0 * r 1 * (r 0 + r 1) / 4 := by
    rw [hr2] at hprod; linear_combination hprod / 4
  unfold FVal
  rw [hf2, hxyz, hr2]
  ring

lemma FVal_ne_zero_of_mem_E {p : (Fin 3 → ℂ) × (Fin 3 → ℂ)} (hp : p ∈ ESet) :
    FVal p.1 ≠ 0 := by
  have hdisc := disc_identity hp.2.1 hp.2.2.1 hp.2.2.2.1
  intro hF0
  rw [hF0, mul_zero] at hdisc
  have h0 := eq_zero_of_pow_eq_zero hdisc.symm
  rcases mul_eq_zero.mp h0 with h01 | h20
  · rcases mul_eq_zero.mp h01 with h1 | h2
    · exact (by decide : (0 : Fin 3) ≠ 1) (hp.2.2.2.2 (sub_eq_zero.mp h1))
    · exact (by decide : (1 : Fin 3) ≠ 2) (hp.2.2.2.2 (sub_eq_zero.mp h2))
  · exact (by decide : (2 : Fin 3) ≠ 0) (hp.2.2.2.2 (sub_eq_zero.mp h20))

lemma vec_ne_zero_of_FVal_ne_zero {v : Fin 3 → ℂ} (hv : FVal v ≠ 0) : v ≠ 0 := by
  intro h0
  apply hv
  simp [h0, FVal, f2Val]

lemma mk_not_mem_locus {v : Fin 3 → ℂ} (hv : FVal v ≠ 0) :
    Projectivization.mk' ℂ ⟨v, vec_ne_zero_of_FVal_ne_zero hv⟩ ∈ (projectiveZeroLocus F)ᶜ := by
  rintro ⟨⟨w, hw⟩, hwF, hmk⟩
  have heq : Projectivization.mk ℂ w hw = Projectivization.mk ℂ v (vec_ne_zero_of_FVal_ne_zero hv) := hmk
  rw [Projectivization.mk_eq_mk_iff] at heq
  obtain ⟨c, hc⟩ := heq
  have hFw : FVal w = (c : ℂ) ^ 6 * FVal v := by
    rw [← hc, Units.smul_def, FVal_smul]
  rw [Set.mem_setOf_eq, eval_F] at hwF
  rw [hwF] at hFw
  exact hv ((mul_eq_zero.mp hFw.symm).resolve_left (pow_ne_zero 6 c.ne_zero))

noncomputable def projE (e : ESpace) : UCompl :=
  ⟨Projectivization.mk' ℂ ⟨e.1.1, vec_ne_zero_of_FVal_ne_zero (FVal_ne_zero_of_mem_E e.2)⟩,
    mk_not_mem_locus (FVal_ne_zero_of_mem_E e.2)⟩

lemma continuous_projE : Continuous projE := by
  refine Continuous.subtype_mk ?_ _
  have hmk : Continuous (Projectivization.mk' ℂ : {v : Fin 3 → ℂ // v ≠ 0} → ComplexProjectivePlane) :=
    continuous_coinduced_rng
  refine hmk.comp ?_
  exact (continuous_fst.comp continuous_subtype_val).subtype_mk _

/-! ### Free, continuous, fiber-transitive left action of `S_3` on `ESpace` -/

abbrev S3 := Equiv.Perm (Fin 3)

noncomputable def actE (perm : S3) (e : ESpace) : ESpace :=
  let v := e.1.1
  let r := e.1.2
  let μ : ℂ := (r (perm⁻¹ 0) - r (perm⁻¹ 1))⁻¹
  ⟨(μ • v, fun i => μ * r (perm⁻¹ i)), by
    have hdiff : r (perm⁻¹ 0) - r (perm⁻¹ 1) ≠ 0 := by
      intro h
      have hinj := e.2.2.2.2.2 (sub_eq_zero.mp h)
      exact (by decide : (0 : Fin 3) ≠ 1) (perm⁻¹.injective hinj)
    have hμ : μ ≠ 0 := inv_ne_zero hdiff
    have hsum_perm : r (perm⁻¹ 0) + r (perm⁻¹ 1) + r (perm⁻¹ 2) = r 0 + r 1 + r 2 := by
      have h := Equiv.sum_comp perm⁻¹ r
      simpa [Fin.sum_univ_three] using h
    have hsq_perm : (r (perm⁻¹ 0)) ^ 2 + (r (perm⁻¹ 1)) ^ 2 + (r (perm⁻¹ 2)) ^ 2 =
        (r 0) ^ 2 + (r 1) ^ 2 + (r 2) ^ 2 := by
      have h := Equiv.sum_comp perm⁻¹ (fun i => (r i) ^ 2)
      simpa [Fin.sum_univ_three] using h
    have hprod_perm : r (perm⁻¹ 0) * r (perm⁻¹ 1) * r (perm⁻¹ 2) = r 0 * r 1 * r 2 := by
      have h := Equiv.prod_comp perm⁻¹ r
      simpa [Fin.prod_univ_three] using h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [μ]; field_simp [hdiff]
    · calc μ * r (perm⁻¹ 0) + μ * r (perm⁻¹ 1) + μ * r (perm⁻¹ 2)
          = μ * (r (perm⁻¹ 0) + r (perm⁻¹ 1) + r (perm⁻¹ 2)) := by ring
        _ = μ * (r 0 + r 1 + r 2) := by rw [hsum_perm]
        _ = 0 := by rw [e.2.2.1, mul_zero]
    · rw [f2Val_smul]
      calc (μ * r (perm⁻¹ 0)) ^ 2 + (μ * r (perm⁻¹ 1)) ^ 2 + (μ * r (perm⁻¹ 2)) ^ 2
          = μ ^ 2 * ((r (perm⁻¹ 0)) ^ 2 + (r (perm⁻¹ 1)) ^ 2 + (r (perm⁻¹ 2)) ^ 2) := by ring
        _ = μ ^ 2 * ((r 0) ^ 2 + (r 1) ^ 2 + (r 2) ^ 2) := by rw [hsq_perm]
        _ = μ ^ 2 * (2 * f2Val v) := by rw [e.2.2.2.1]
        _ = 2 * (μ ^ 2 * f2Val v) := by ring
    · simp only [Pi.smul_apply, smul_eq_mul]
      calc (μ * r (perm⁻¹ 0)) * (μ * r (perm⁻¹ 1)) * (μ * r (perm⁻¹ 2))
          = μ ^ 3 * (r (perm⁻¹ 0) * r (perm⁻¹ 1) * r (perm⁻¹ 2)) := by ring
        _ = μ ^ 3 * (r 0 * r 1 * r 2) := by rw [hprod_perm]
        _ = μ ^ 3 * (-4 * (v 0 * v 1 * v 2)) := by rw [e.2.2.2.2.1]
        _ = -4 * (μ * v 0 * (μ * v 1) * (μ * v 2)) := by ring
    · intro i j hij
      exact perm⁻¹.injective (e.2.2.2.2.2 (mul_left_cancel₀ hμ hij))⟩

lemma actE_one (e : ESpace) : actE 1 e = e := by
  ext i <;> simp [actE, e.2.1]

lemma actE_mul (τ perm : S3) (e : ESpace) : actE (τ * perm) e = actE τ (actE perm e) := by
  have hdiff1 : e.1.2 (perm⁻¹ 0) - e.1.2 (perm⁻¹ 1) ≠ 0 := by
    intro h; exact (by decide : (0 : Fin 3) ≠ 1) (perm⁻¹.injective (e.2.2.2.2.2 (sub_eq_zero.mp h)))
  have hdiff2 : e.1.2 (perm⁻¹ (τ⁻¹ 0)) - e.1.2 (perm⁻¹ (τ⁻¹ 1)) ≠ 0 := by
    intro h; exact (by decide : (0 : Fin 3) ≠ 1) (τ⁻¹.injective (perm⁻¹.injective (e.2.2.2.2.2 (sub_eq_zero.mp h))))
  have hμ : (e.1.2 ((τ * perm)⁻¹ 0) - e.1.2 ((τ * perm)⁻¹ 1))⁻¹ =
      ((e.1.2 (perm⁻¹ 0) - e.1.2 (perm⁻¹ 1))⁻¹ * e.1.2 (perm⁻¹ (τ⁻¹ 0)) -
       (e.1.2 (perm⁻¹ 0) - e.1.2 (perm⁻¹ 1))⁻¹ * e.1.2 (perm⁻¹ (τ⁻¹ 1)))⁻¹ *
      (e.1.2 (perm⁻¹ 0) - e.1.2 (perm⁻¹ 1))⁻¹ := by
    simp only [mul_inv_rev, Equiv.Perm.mul_apply]
    field_simp [hdiff1, hdiff2]
  apply Subtype.ext
  apply Prod.ext
  · ext i
    simp only [actE, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, hμ]
  · ext i
    simp only [actE, mul_inv_rev, Equiv.Perm.mul_apply]
    rw [← mul_assoc]
    congr 1

lemma projE_actE (perm : S3) (e : ESpace) : projE (actE perm e) = projE e := by
  apply Subtype.ext
  have hdiff : e.1.2 (perm⁻¹ 0) - e.1.2 (perm⁻¹ 1) ≠ 0 := by
    intro h; exact (by decide : (0 : Fin 3) ≠ 1) (perm⁻¹.injective (e.2.2.2.2.2 (sub_eq_zero.mp h)))
  have hμ : (e.1.2 (perm⁻¹ 0) - e.1.2 (perm⁻¹ 1))⁻¹ ≠ 0 := inv_ne_zero hdiff
  change Projectivization.mk ℂ _ _ = Projectivization.mk ℂ _ _
  rw [Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 _ hμ, ?_⟩
  simp [actE]

lemma continuous_actE (perm : S3) : Continuous (actE perm) := by
  refine Continuous.subtype_mk ?_ _
  have hμ : Continuous (fun e : ESpace => (e.1.2 (perm⁻¹ 0) - e.1.2 (perm⁻¹ 1))⁻¹) := by
    refine Continuous.inv₀ ?_ fun e h =>
      (by decide : (0 : Fin 3) ≠ 1) (perm⁻¹.injective (e.2.2.2.2.2 (sub_eq_zero.mp h)))
    exact ((continuous_apply (perm⁻¹ 0)).comp (continuous_snd.comp continuous_subtype_val)).sub
      ((continuous_apply (perm⁻¹ 1)).comp (continuous_snd.comp continuous_subtype_val))
  refine Continuous.prodMk ?_ ?_
  · exact hμ.smul (continuous_fst.comp continuous_subtype_val)
  · exact continuous_pi fun i =>
      hμ.mul ((continuous_apply (perm⁻¹ i)).comp (continuous_snd.comp continuous_subtype_val))

lemma actE_free {perm τ : S3} {e : ESpace} (h : actE perm e = actE τ e) : perm = τ := by
  have h1 := congrArg (fun x : ESpace => x.1.1) h
  have h2 := congrArg (fun x : ESpace => x.1.2) h
  simp only [actE] at h1 h2
  have hv : e.1.1 ≠ 0 := vec_ne_zero_of_FVal_ne_zero (FVal_ne_zero_of_mem_E e.2)
  have hμ_eq : (e.1.2 (perm⁻¹ 0) - e.1.2 (perm⁻¹ 1))⁻¹ = (e.1.2 (τ⁻¹ 0) - e.1.2 (τ⁻¹ 1))⁻¹ := by
    have : ((e.1.2 (perm⁻¹ 0) - e.1.2 (perm⁻¹ 1))⁻¹ - (e.1.2 (τ⁻¹ 0) - e.1.2 (τ⁻¹ 1))⁻¹) • e.1.1 = 0 := by
      rw [sub_smul, h1, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hv)
  have hμ0 : (e.1.2 (perm⁻¹ 0) - e.1.2 (perm⁻¹ 1))⁻¹ ≠ 0 := inv_ne_zero fun h0 =>
    (by decide : (0 : Fin 3) ≠ 1) (perm⁻¹.injective (e.2.2.2.2.2 (sub_eq_zero.mp h0)))
  have hinv : perm⁻¹ = τ⁻¹ := by
    apply Equiv.ext
    intro i
    have hi := congrFun h2 i
    rw [hμ_eq] at hi
    exact e.2.2.2.2.2 (mul_left_cancel₀ (hμ_eq ▸ hμ0) hi)
  exact inv_injective hinv

lemma cubic_roots_unique {a b : ℂ} {r r' : Fin 3 → ℂ}
    (hr : Function.Injective r) (hr' : Function.Injective r')
    (hs1 : r 0 + r 1 + r 2 = 0) (hs2 : (r 0) ^ 2 + (r 1) ^ 2 + (r 2) ^ 2 = 2 * a)
    (hs3 : r 0 * r 1 * r 2 = -b)
    (hs1' : r' 0 + r' 1 + r' 2 = 0) (hs2' : (r' 0) ^ 2 + (r' 1) ^ 2 + (r' 2) ^ 2 = 2 * a)
    (hs3' : r' 0 * r' 1 * r' 2 = -b) :
    ∃ perm : S3, ∀ i, r' i = r (perm⁻¹ i) := by
  have heval : ∀ t : ℂ, (t - r 0) * (t - r 1) * (t - r 2) = t ^ 3 - a * t + b := by
    intro t
    have he2 : r 0 * r 1 + r 1 * r 2 + r 2 * r 0 = -a := by
      linear_combination ((r 0 + r 1 + r 2) * hs1 - hs2) / 2
    linear_combination -t ^ 2 * hs1 + t * he2 - hs3
  have heval' : ∀ t : ℂ, (t - r' 0) * (t - r' 1) * (t - r' 2) = t ^ 3 - a * t + b := by
    intro t
    have he2 : r' 0 * r' 1 + r' 1 * r' 2 + r' 2 * r' 0 = -a := by
      linear_combination ((r' 0 + r' 1 + r' 2) * hs1' - hs2') / 2
    linear_combination -t ^ 2 * hs1' + t * he2 - hs3'
  have hmem : ∀ i : Fin 3, ∃ j : Fin 3, r' i = r j := by
    intro i
    have h0 : (r' i - r 0) * (r' i - r 1) * (r' i - r 2) = 0 := by
      rw [heval, ← heval']
      fin_cases i <;> simp
    rcases mul_eq_zero.mp h0 with h01 | h2
    · rcases mul_eq_zero.mp h01 with h0' | h1
      · exact ⟨0, sub_eq_zero.mp h0'⟩
      · exact ⟨1, sub_eq_zero.mp h1⟩
    · exact ⟨2, sub_eq_zero.mp h2⟩
  choose f hf using hmem
  have hfinj : Function.Injective f := by
    intro i j hij
    apply hr'
    rw [hf i, hf j, hij]
  let e : S3 := (Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)).symm
  refine ⟨e, fun i => ?_⟩
  simpa [e] using hf i

lemma actE_fiber_transitive {e1 e2 : ESpace} (h : projE e1 = projE e2) :
    ∃ perm : S3, actE perm e1 = e2 := by
  have hmk : Projectivization.mk ℂ e2.1.1 _ = Projectivization.mk ℂ e1.1.1 _ :=
    (congrArg Subtype.val h).symm
  rw [Projectivization.mk_eq_mk_iff] at hmk
  obtain ⟨c, hc⟩ := hmk
  let c' : ℂ := (c : ℂ)⁻¹
  have hc' : c' ≠ 0 := inv_ne_zero c.ne_zero
  let r' : Fin 3 → ℂ := fun i => c' * e2.1.2 i
  have hv2 : e2.1.1 = (c : ℂ) • e1.1.1 := hc.symm
  have hr'_inj : Function.Injective r' := fun i j hij =>
    e2.2.2.2.2.2 (mul_left_cancel₀ hc' hij)
  have hr'_sum : r' 0 + r' 1 + r' 2 = 0 := by
    dsimp only [r']; linear_combination c' * e2.2.2.1
  have hr'_sq : (r' 0) ^ 2 + (r' 1) ^ 2 + (r' 2) ^ 2 = 2 * f2Val e1.1.1 := by
    dsimp only [r']
    have h2 := e2.2.2.2.1
    rw [hv2, f2Val_smul] at h2
    calc (c' * e2.1.2 0) ^ 2 + (c' * e2.1.2 1) ^ 2 + (c' * e2.1.2 2) ^ 2
        = c' ^ 2 * ((e2.1.2 0) ^ 2 + (e2.1.2 1) ^ 2 + (e2.1.2 2) ^ 2) := by ring
      _ = c' ^ 2 * (2 * ((c : ℂ) ^ 2 * f2Val e1.1.1)) := by rw [h2]
      _ = 2 * f2Val e1.1.1 := by dsimp only [c']; field_simp [c.ne_zero]
  have hr'_prod : r' 0 * r' 1 * r' 2 = -4 * (e1.1.1 0 * e1.1.1 1 * e1.1.1 2) := by
    dsimp only [r']
    have h3 := e2.2.2.2.2.1
    rw [hv2] at h3
    simp only [Pi.smul_apply, smul_eq_mul] at h3
    calc (c' * e2.1.2 0) * (c' * e2.1.2 1) * (c' * e2.1.2 2)
        = c' ^ 3 * (e2.1.2 0 * e2.1.2 1 * e2.1.2 2) := by ring
      _ = c' ^ 3 * (-4 * ((c : ℂ) * e1.1.1 0 * ((c : ℂ) * e1.1.1 1) * ((c : ℂ) * e1.1.1 2))) := by
          rw [h3]
      _ = -4 * (e1.1.1 0 * e1.1.1 1 * e1.1.1 2) := by dsimp only [c']; field_simp [c.ne_zero]
  obtain ⟨perm, hperm⟩ := cubic_roots_unique (a := f2Val e1.1.1) (b := 4 * (e1.1.1 0 * e1.1.1 1 * e1.1.1 2))
    e1.2.2.2.2.2 hr'_inj e1.2.2.1 e1.2.2.2.1
    (by linear_combination e1.2.2.2.2.1) hr'_sum hr'_sq (by linear_combination hr'_prod)
  have hceq : (c : ℂ) = (e1.1.2 (perm⁻¹ 0) - e1.1.2 (perm⁻¹ 1))⁻¹ := by
    have h01 : r' 0 - r' 1 = c' := by
      dsimp only [r']; linear_combination c' * e2.2.1
    rw [hperm 0, hperm 1] at h01
    have h1 : (c : ℂ) * (e1.1.2 (perm⁻¹ 0) - e1.1.2 (perm⁻¹ 1)) = 1 := by
      rw [h01]; dsimp only [c']; exact mul_inv_cancel₀ c.ne_zero
    exact eq_inv_of_mul_eq_one_left (mul_comm (c : ℂ) _ ▸ h1)
  refine ⟨perm, ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · simp only [actE, ← hceq, hv2]
  · ext i
    simp only [actE, ← hceq, ← hperm i, r', c']
    field_simp [c.ne_zero]

/-! ### Local continuous sections of `projE` via simple-root implicit function theorem -/

def cubicPoly (p : (Fin 3 → ℂ) × ℂ) : ℂ :=
  p.2 ^ 3 - f2Val p.1 * p.2 + 4 * (p.1 0 * p.1 1 * p.1 2)

def PhiCubic (p : (Fin 3 → ℂ) × ℂ) : (Fin 3 → ℂ) × ℂ :=
  (p.1, cubicPoly p)

def dCubic_s (p : (Fin 3 → ℂ) × ℂ) : ℂ :=
  3 * p.2 ^ 2 - f2Val p.1

noncomputable def dCubic_v (p : (Fin 3 → ℂ) × ℂ) : (Fin 3 → ℂ) →L[ℂ] ℂ :=
  (-p.2 * (2 * (p.1 0 - p.1 1 - p.1 2)) + 4 * p.1 1 * p.1 2) • ContinuousLinearMap.proj 0 +
  (-p.2 * (2 * (p.1 1 - p.1 0 - p.1 2)) + 4 * p.1 0 * p.1 2) • ContinuousLinearMap.proj 1 +
  (-p.2 * (2 * (p.1 2 - p.1 0 - p.1 1)) + 4 * p.1 0 * p.1 1) • ContinuousLinearMap.proj 2

noncomputable def blockLowerEquiv (A : (Fin 3 → ℂ) →L[ℂ] ℂ) (β : ℂ) (hβ : β ≠ 0) :
    ((Fin 3 → ℂ) × ℂ) ≃L[ℂ] ((Fin 3 → ℂ) × ℂ) :=
  { toFun := fun x => (x.1, A x.1 + β * x.2)
    invFun := fun y => (y.1, β⁻¹ * (y.2 - A y.1))
    map_add' := fun x y => by ext <;> simp <;> ring
    map_smul' := fun c x => by ext <;> simp <;> ring
    left_inv := fun x => by
      ext
      · rfl
      · simp [hβ]
    right_inv := fun y => by
      ext
      · rfl
      · simp [hβ]
    continuous_toFun := continuous_fst.prodMk
      ((A.continuous.comp continuous_fst).add (continuous_const.mul continuous_snd))
    continuous_invFun := continuous_fst.prodMk
      (continuous_const.mul (continuous_snd.sub (A.continuous.comp continuous_fst))) }

lemma hasStrictFDerivAt_PhiCubic (p : (Fin 3 → ℂ) × ℂ) :
    HasStrictFDerivAt PhiCubic
      ((ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) ℂ).prod
        ((dCubic_v p).comp (ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) ℂ) +
         dCubic_s p • ContinuousLinearMap.snd ℂ (Fin 3 → ℂ) ℂ)) p := by
  let f1 : ((Fin 3 → ℂ) × ℂ) →L[ℂ] (Fin 3 → ℂ) := ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) ℂ
  let f2 : ((Fin 3 → ℂ) × ℂ) →L[ℂ] ℂ := ContinuousLinearMap.snd ℂ (Fin 3 → ℂ) ℂ
  let c0 : ((Fin 3 → ℂ) × ℂ) →L[ℂ] ℂ := (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp f1
  let c1 : ((Fin 3 → ℂ) × ℂ) →L[ℂ] ℂ := (ContinuousLinearMap.proj (R := ℂ) (1 : Fin 3)).comp f1
  let c2 : ((Fin 3 → ℂ) × ℂ) →L[ℂ] ℂ := (ContinuousLinearMap.proj (R := ℂ) (2 : Fin 3)).comp f1
  have h0 : HasStrictFDerivAt (fun x : (Fin 3 → ℂ) × ℂ => x.1 0) c0 p := c0.hasStrictFDerivAt
  have h1 : HasStrictFDerivAt (fun x : (Fin 3 → ℂ) × ℂ => x.1 1) c1 p := c1.hasStrictFDerivAt
  have h2 : HasStrictFDerivAt (fun x : (Fin 3 → ℂ) × ℂ => x.1 2) c2 p := c2.hasStrictFDerivAt
  have hs : HasStrictFDerivAt (fun x : (Fin 3 → ℂ) × ℂ => x.2) f2 p := f2.hasStrictFDerivAt
  have hf2v : HasStrictFDerivAt (fun x : (Fin 3 → ℂ) × ℂ => f2Val x.1)
      ((2 * (p.1 0 - p.1 1 - p.1 2)) • c0 +
       (2 * (p.1 1 - p.1 0 - p.1 2)) • c1 +
       (2 * (p.1 2 - p.1 0 - p.1 1)) • c2) p := by
    have hr := (((((h0.pow 2).add (h1.pow 2)).add (h2.pow 2)).sub
      (((hasStrictFDerivAt_const (2 : ℂ) p).mul h0).mul h1)).sub
      (((hasStrictFDerivAt_const (2 : ℂ) p).mul h1).mul h2)).sub
      (((hasStrictFDerivAt_const (2 : ℂ) p).mul h2).mul h0)
    exact hr.congr_fderiv (ContinuousLinearMap.ext fun x => by simp [c0, c1, c2, f1]; ring)
  have hcub : HasStrictFDerivAt cubicPoly
      ((dCubic_v p).comp f1 + dCubic_s p • f2) p := by
    have hr := ((hs.pow 3).sub (hf2v.mul hs)).add
      ((hasStrictFDerivAt_const (4 : ℂ) p).mul ((h0.mul h1).mul h2))
    exact hr.congr_fderiv (ContinuousLinearMap.ext fun x => by simp [c0, c1, c2, f1, f2, dCubic_v, dCubic_s]; ring)
  exact f1.hasStrictFDerivAt.prodMk hcub

lemma exists_local_root {v₀ : Fin 3 → ℂ} {s₀ : ℂ}
    (hroot : cubicPoly (v₀, s₀) = 0) (hsimple : dCubic_s (v₀, s₀) ≠ 0) :
    ∃ (B : Set (Fin 3 → ℂ)) (ρ : (Fin 3 → ℂ) → ℂ),
      IsOpen B ∧ v₀ ∈ B ∧ ContinuousOn ρ B ∧ ρ v₀ = s₀ ∧
      ∀ v ∈ B, cubicPoly (v, ρ v) = 0 := by
  let L := blockLowerEquiv (dCubic_v (v₀, s₀)) (dCubic_s (v₀, s₀)) hsimple
  have hd : HasStrictFDerivAt PhiCubic (L : ((Fin 3 → ℂ) × ℂ) →L[ℂ] ((Fin 3 → ℂ) × ℂ)) (v₀, s₀) := by
    convert hasStrictFDerivAt_PhiCubic (v₀, s₀) using 1
    ext x <;> simp [L, blockLowerEquiv]
  let e := hd.toOpenPartialHomeomorph PhiCubic
  have hPhi : PhiCubic (v₀, s₀) = (v₀, 0) := Prod.ext rfl hroot
  have hsrc : (v₀, s₀) ∈ e.source := hd.mem_toOpenPartialHomeomorph_source
  have htgt : (v₀, (0 : ℂ)) ∈ e.target := by
    rw [← hPhi]; exact hd.image_mem_toOpenPartialHomeomorph_target
  let B : Set (Fin 3 → ℂ) := {v | (v, (0 : ℂ)) ∈ e.target}
  let ρ : (Fin 3 → ℂ) → ℂ := fun v => (e.symm (v, 0)).2
  refine ⟨B, ρ, e.open_target.preimage (continuous_id.prodMk continuous_const), htgt, ?_, ?_, ?_⟩
  · exact continuous_snd.comp_continuousOn
      (e.continuousOn_symm.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun v hv => hv))
  · have hleft := e.left_inv hsrc
    change e.symm (PhiCubic (v₀, s₀)) = (v₀, s₀) at hleft
    rw [hPhi] at hleft
    exact congrArg Prod.snd hleft
  · intro v hv
    have hright := e.right_inv hv
    change PhiCubic (e.symm (v, 0)) = (v, 0) at hright
    have h1 : (e.symm (v, 0)).1 = v := congrArg Prod.fst hright
    have h2 : cubicPoly (e.symm (v, 0)) = 0 := congrArg Prod.snd hright
    have hpair : e.symm (v, 0) = (v, ρ v) := Prod.ext h1 rfl
    rwa [hpair] at h2

lemma exists_fiber_point (x : UCompl) : ∃ e : ESpace, projE e = x := by
  obtain ⟨⟨v, hv⟩, hmk⟩ := mk_prime_surjective x.1
  have hFv : FVal v ≠ 0 := by
    intro h0
    apply x.2
    refine ⟨⟨v, hv⟩, ?_, hmk⟩
    rw [Set.mem_setOf_eq, eval_F]
    exact h0
  let P : Polynomial ℂ :=
    Polynomial.X ^ 3 - Polynomial.C (f2Val v) * Polynomial.X +
      Polynomial.C (4 * (v 0 * v 1 * v 2))
  have hPmonic : P.Monic := by
    have hdeg1 : (Polynomial.C (f2Val v) * Polynomial.X : Polynomial ℂ).degree < (3 : WithBot ℕ) := by
      calc (Polynomial.C (f2Val v) * Polynomial.X).degree
          ≤ (Polynomial.C (f2Val v)).degree + Polynomial.X.degree := Polynomial.degree_mul_le _ _
        _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by simp)
        _ < 3 := by decide
    have hdeg0 : (Polynomial.C (4 * (v 0 * v 1 * v 2)) : Polynomial ℂ).degree < (3 : WithBot ℕ) :=
      lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    have hdegX3 : (Polynomial.X ^ 3 : Polynomial ℂ).degree = 3 := by simp
    have hsub : (Polynomial.X ^ 3 - Polynomial.C (f2Val v) * Polynomial.X : Polynomial ℂ).Monic :=
      (Polynomial.monic_X_pow 3).sub_of_left (hdegX3 ▸ hdeg1)
    have hdegSub : (Polynomial.X ^ 3 - Polynomial.C (f2Val v) * Polynomial.X : Polynomial ℂ).degree = 3 := by
      rw [Polynomial.degree_sub_eq_left_of_degree_lt (hdegX3 ▸ hdeg1), hdegX3]
    exact hsub.add_of_left (hdegSub ▸ hdeg0)
  have hPdeg : P.natDegree = 3 := by
    have hdeg1 : (Polynomial.C (f2Val v) * Polynomial.X : Polynomial ℂ).degree < (3 : WithBot ℕ) := by
      calc (Polynomial.C (f2Val v) * Polynomial.X).degree
          ≤ (Polynomial.C (f2Val v)).degree + Polynomial.X.degree := Polynomial.degree_mul_le _ _
        _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by simp)
        _ < 3 := by decide
    have hdeg0 : (Polynomial.C (4 * (v 0 * v 1 * v 2)) : Polynomial ℂ).degree < (3 : WithBot ℕ) :=
      lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    have hdegX3 : (Polynomial.X ^ 3 : Polynomial ℂ).degree = 3 := by simp
    have hdegSub : (Polynomial.X ^ 3 - Polynomial.C (f2Val v) * Polynomial.X : Polynomial ℂ).degree = 3 := by
      rw [Polynomial.degree_sub_eq_left_of_degree_lt (hdegX3 ▸ hdeg1), hdegX3]
    have hdegP : P.degree = 3 := by
      rw [Polynomial.degree_add_eq_left_of_degree_lt (hdegSub ▸ hdeg0), hdegSub]
    exact Polynomial.natDegree_eq_of_degree_eq_some hdegP
  have hPne : P ≠ 0 := hPmonic.ne_zero
  obtain ⟨L, hLlen, hLprod⟩ := poly_splits_list P hPne
  rw [hPdeg] at hLlen
  rcases L with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩⟩ <;> simp at hLlen
  have hPprod : P = (Polynomial.X - Polynomial.C a0) *
      (Polynomial.X - Polynomial.C a1) * (Polynomial.X - Polynomial.C a2) := by
    rw [hPmonic.leadingCoeff, map_one, one_mul] at hLprod
    simpa [mul_assoc] using hLprod
  have hexp : (Polynomial.X - Polynomial.C a0) * (Polynomial.X - Polynomial.C a1) *
      (Polynomial.X - Polynomial.C a2) =
      Polynomial.X ^ 3 - Polynomial.C (a0 + a1 + a2) * Polynomial.X ^ 2 +
        Polynomial.C (a0 * a1 + a1 * a2 + a2 * a0) * Polynomial.X -
        Polynomial.C (a0 * a1 * a2) := by
    simp only [map_add, map_mul]; ring
  have hsum : a0 + a1 + a2 = 0 := by
    have hc := congrArg (fun q : Polynomial ℂ => q.coeff 2) hPprod
    have hL2 : P.coeff 2 = 0 := by
      simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X]
    have hR2 : ((Polynomial.X - Polynomial.C a0) * (Polynomial.X - Polynomial.C a1) *
        (Polynomial.X - Polynomial.C a2)).coeff 2 = -(a0 + a1 + a2) := by
      rw [hexp, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_sub,
        Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
      simp
    rw [hL2, hR2] at hc
    linear_combination hc
  have he2 : a0 * a1 + a1 * a2 + a2 * a0 = -f2Val v := by
    have hc := congrArg (fun q : Polynomial ℂ => q.coeff 1) hPprod
    have hL1 : P.coeff 1 = -f2Val v := by
      simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X]
    have hR1 : ((Polynomial.X - Polynomial.C a0) * (Polynomial.X - Polynomial.C a1) *
        (Polynomial.X - Polynomial.C a2)).coeff 1 = a0 * a1 + a1 * a2 + a2 * a0 := by
      rw [hexp, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_sub,
        Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
      simp
    rw [hL1, hR1] at hc
    exact hc.symm
  have hprod : a0 * a1 * a2 = -4 * (v 0 * v 1 * v 2) := by
    have hc := congrArg (fun q : Polynomial ℂ => q.coeff 0) hPprod
    have hL0 : P.coeff 0 = 4 * (v 0 * v 1 * v 2) := by
      simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X]
    have hR0 : ((Polynomial.X - Polynomial.C a0) * (Polynomial.X - Polynomial.C a1) *
        (Polynomial.X - Polynomial.C a2)).coeff 0 = -(a0 * a1 * a2) := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      simp
    rw [hL0, hR0] at hc
    linear_combination hc
  have hsq : a0 ^ 2 + a1 ^ 2 + a2 ^ 2 = 2 * f2Val v := by
    linear_combination (a0 + a1 + a2) * hsum - 2 * he2
  let r : Fin 3 → ℂ := ![a0, a1, a2]
  have hr0 : r 0 = a0 := rfl
  have hr1 : r 1 = a1 := rfl
  have hr2 : r 2 = a2 := rfl
  have hdisc := disc_identity (v := v) (r := r) (by simpa [hr0, hr1, hr2] using hsum)
    (by simpa [hr0, hr1, hr2] using hsq) (by simpa [hr0, hr1, hr2] using hprod)
  rw [hr0, hr1, hr2] at hdisc
  have hdistinct : a0 ≠ a1 ∧ a1 ≠ a2 ∧ a2 ≠ a0 := by
    have hne : ((a0 - a1) * (a1 - a2) * (a2 - a0)) ^ 2 ≠ 0 := by
      rw [← hdisc]
      exact mul_ne_zero (by norm_num) hFv
    have hne' : (a0 - a1) * (a1 - a2) * (a2 - a0) ≠ 0 := fun h => hne (by simp [h])
    refine ⟨sub_ne_zero.mp (left_ne_zero_of_mul (left_ne_zero_of_mul hne')),
      sub_ne_zero.mp (right_ne_zero_of_mul (left_ne_zero_of_mul hne')),
      sub_ne_zero.mp (right_ne_zero_of_mul hne')⟩
  let μ : ℂ := (a0 - a1)⁻¹
  have hμ : μ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hdistinct.1)
  let e : ESpace := ⟨(μ • v, fun i => μ * r i), by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · dsimp only; rw [hr0, hr1]; dsimp only [μ]
      have h01 : a0 - a1 ≠ 0 := sub_ne_zero.mpr hdistinct.1
      field_simp [h01]
    · dsimp only; rw [hr0, hr1, hr2]
      linear_combination μ * hsum
    · dsimp only; rw [f2Val_smul, hr0, hr1, hr2]
      linear_combination μ ^ 2 * hsq
    · dsimp only; rw [hr0, hr1, hr2]; simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination μ ^ 3 * hprod
    · intro i j hij
      have hrij : r i = r j := mul_left_cancel₀ hμ hij
      fin_cases i <;> fin_cases j <;> simp [r] at hrij ⊢
      · exact absurd hrij hdistinct.1
      · exact absurd hrij.symm hdistinct.2.2
      · exact absurd hrij.symm hdistinct.1
      · exact absurd hrij hdistinct.2.1
      · exact absurd hrij hdistinct.2.2
      · exact absurd hrij.symm hdistinct.2.1⟩
  refine ⟨e, ?_⟩
  apply Subtype.ext
  rw [← hmk]
  change Projectivization.mk ℂ (μ • v) _ = Projectivization.mk ℂ v hv
  rw [Projectivization.mk_eq_mk_iff]
  exact ⟨Units.mk0 μ hμ, rfl⟩

lemma exists_local_section (x₀ : UCompl) :
    ∃ (W : Set UCompl) (sec : UCompl → ESpace),
      IsOpen W ∧ x₀ ∈ W ∧ ContinuousOn sec W ∧ ∀ x ∈ W, projE (sec x) = x := by
  obtain ⟨e₀, he₀⟩ := exists_fiber_point x₀
  let v₀ := e₀.1.1
  let r₀ := e₀.1.2
  have hv₀_ne : v₀ ≠ 0 := vec_ne_zero_of_FVal_ne_zero (FVal_ne_zero_of_mem_E e₀.2)
  have hexk : ∃ k : Fin 3, v₀ k ≠ 0 := by
    by_contra h
    push_neg at h
    exact hv₀_ne (funext h)
  obtain ⟨k, hvk⟩ := hexk
  -- Roots `r₀ i` are simple roots of `cubicPoly (v₀, ·)`
  have hroot : ∀ i : Fin 3, cubicPoly (v₀, r₀ i) = 0 := by
    intro i
    have hsum := e₀.2.2.1
    have hsq := e₀.2.2.2.1
    have hprod := e₀.2.2.2.2.1
    have he2 : r₀ 0 * r₀ 1 + r₀ 1 * r₀ 2 + r₀ 2 * r₀ 0 = -f2Val v₀ := by
      linear_combination ((r₀ 0 + r₀ 1 + r₀ 2) * hsum - hsq) / 2
    have hfac : (r₀ i - r₀ 0) * (r₀ i - r₀ 1) * (r₀ i - r₀ 2) = 0 := by
      fin_cases i <;> simp
    unfold cubicPoly
    linear_combination hfac + (r₀ i) ^ 2 * hsum - r₀ i * he2 + hprod
  have hsimple : ∀ i : Fin 3, dCubic_s (v₀, r₀ i) ≠ 0 := by
    intro i
    have hsum : r₀ 0 + r₀ 1 + r₀ 2 = 0 := e₀.2.2.1
    have hsq : (r₀ 0) ^ 2 + (r₀ 1) ^ 2 + (r₀ 2) ^ 2 = 2 * f2Val v₀ := e₀.2.2.2.1
    have hinj : Function.Injective r₀ := e₀.2.2.2.2.2
    dsimp only [dCubic_s]
    fin_cases i
    · have h : 3 * (r₀ 0) ^ 2 - f2Val v₀ = (r₀ 0 - r₀ 1) * (r₀ 0 - r₀ 2) := by
        linear_combination hsq / 2 + (3 * r₀ 0 - r₀ 1 - r₀ 2) * hsum / 2
      change 3 * (r₀ 0) ^ 2 - f2Val v₀ ≠ 0
      rw [h]
      exact mul_ne_zero (sub_ne_zero.mpr fun heq => (by decide : (0 : Fin 3) ≠ 1) (hinj heq))
        (sub_ne_zero.mpr fun heq => (by decide : (0 : Fin 3) ≠ 2) (hinj heq))
    · have h : 3 * (r₀ 1) ^ 2 - f2Val v₀ = (r₀ 1 - r₀ 0) * (r₀ 1 - r₀ 2) := by
        linear_combination hsq / 2 + (3 * r₀ 1 - r₀ 0 - r₀ 2) * hsum / 2
      change 3 * (r₀ 1) ^ 2 - f2Val v₀ ≠ 0
      rw [h]
      exact mul_ne_zero (sub_ne_zero.mpr fun heq => (by decide : (1 : Fin 3) ≠ 0) (hinj heq))
        (sub_ne_zero.mpr fun heq => (by decide : (1 : Fin 3) ≠ 2) (hinj heq))
    · have h : 3 * (r₀ 2) ^ 2 - f2Val v₀ = (r₀ 2 - r₀ 0) * (r₀ 2 - r₀ 1) := by
        linear_combination hsq / 2 + (3 * r₀ 2 - r₀ 0 - r₀ 1) * hsum / 2
      change 3 * (r₀ 2) ^ 2 - f2Val v₀ ≠ 0
      rw [h]
      exact mul_ne_zero (sub_ne_zero.mpr fun heq => (by decide : (2 : Fin 3) ≠ 0) (hinj heq))
        (sub_ne_zero.mpr fun heq => (by decide : (2 : Fin 3) ≠ 1) (hinj heq))
  obtain ⟨B0, ρ0, hB0o, hvB0, hρ0c, hρ00, hρ0r⟩ := exists_local_root (hroot 0) (hsimple 0)
  obtain ⟨B1, ρ1, hB1o, hvB1, hρ1c, hρ10, hρ1r⟩ := exists_local_root (hroot 1) (hsimple 1)
  obtain ⟨B2, ρ2, hB2o, hvB2, hρ2c, hρ20, hρ2r⟩ := exists_local_root (hroot 2) (hsimple 2)
  let B_int := B0 ∩ B1 ∩ B2
  have hB_int_o : IsOpen B_int := (hB0o.inter hB1o).inter hB2o
  have hvB_int : v₀ ∈ B_int := ⟨⟨hvB0, hvB1⟩, hvB2⟩
  let B := B_int ∩ {v | ρ0 v ≠ ρ1 v ∧ ρ1 v ≠ ρ2 v ∧ ρ2 v ≠ ρ0 v}
  have hB_open : IsOpen B := by
    rw [isOpen_iff_mem_nhds]
    intro v ⟨hv, h01, h12, h20⟩
    have hnb : B_int ∈ 𝓝 v := hB_int_o.mem_nhds hv
    have hc0 : ContinuousAt ρ0 v := (hρ0c v hv.1.1).continuousAt (hB0o.mem_nhds hv.1.1)
    have hc1 : ContinuousAt ρ1 v := (hρ1c v hv.1.2).continuousAt (hB1o.mem_nhds hv.1.2)
    have hc2 : ContinuousAt ρ2 v := (hρ2c v hv.2).continuousAt (hB2o.mem_nhds hv.2)
    have e01 : ∀ᶠ w in 𝓝 v, ρ0 w ≠ ρ1 w := (hc0.sub hc1).eventually_ne (sub_ne_zero.mpr h01) |>.mono fun w hw => sub_ne_zero.mp hw
    have e12 : ∀ᶠ w in 𝓝 v, ρ1 w ≠ ρ2 w := (hc1.sub hc2).eventually_ne (sub_ne_zero.mpr h12) |>.mono fun w hw => sub_ne_zero.mp hw
    have e20 : ∀ᶠ w in 𝓝 v, ρ2 w ≠ ρ0 w := (hc2.sub hc0).eventually_ne (sub_ne_zero.mpr h20) |>.mono fun w hw => sub_ne_zero.mp hw
    exact Filter.inter_mem hnb (e01.and (e12.and e20))
  have hvB : v₀ ∈ B := by
    refine ⟨hvB_int, ?_, ?_, ?_⟩
    · rw [hρ00, hρ10]; exact fun h => (by decide : (0 : Fin 3) ≠ 1) (e₀.2.2.2.2.2 h)
    · rw [hρ10, hρ20]; exact fun h => (by decide : (1 : Fin 3) ≠ 2) (e₀.2.2.2.2.2 h)
    · rw [hρ20, hρ00]; exact fun h => (by decide : (2 : Fin 3) ≠ 0) (e₀.2.2.2.2.2 h)
  -- Chart `V_k = {[v] ∈ CP² | v k ≠ 0}` and continuous affine section `sec : CP² → ℂ³`
  let secRaw : {v : Fin 3 → ℂ // v ≠ 0} → (Fin 3 → ℂ) :=
    fun v => (v₀ k / v.1 k) • v.1
  have hsec_inv : ∀ (v w : {v : Fin 3 → ℂ // v ≠ 0}),
      Projectivization.mk' ℂ v = Projectivization.mk' ℂ w → secRaw v = secRaw w := by
    intro ⟨v, hv⟩ ⟨w, hw⟩ hmk
    have heq : Projectivization.mk ℂ v hv = Projectivization.mk ℂ w hw := hmk
    rw [Projectivization.mk_eq_mk_iff] at heq
    obtain ⟨c, hc⟩ := heq
    ext i
    simp only [secRaw, Pi.smul_apply, smul_eq_mul]
    rw [← hc]
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul]
    by_cases hwk : w k = 0
    · simp [hwk]
    · field_simp [c.ne_zero, hwk]
  let secCP2 : ComplexProjectivePlane → (Fin 3 → ℂ) := fun y =>
    secRaw (Classical.choose (mk_prime_surjective y))
  have hsecCP2_mk : ∀ v : {v : Fin 3 → ℂ // v ≠ 0},
      secCP2 (Projectivization.mk' ℂ v) = secRaw v := fun v =>
    hsec_inv _ v (Classical.choose_spec (mk_prime_surjective (Projectivization.mk' ℂ v)))
  let VkCP2 : Set ComplexProjectivePlane :=
    Projectivization.mk' ℂ '' {v : {v : Fin 3 → ℂ // v ≠ 0} | v.1 k ≠ 0}
  have hpreVk : Projectivization.mk' ℂ ⁻¹' VkCP2 = {v : {v : Fin 3 → ℂ // v ≠ 0} | v.1 k ≠ 0} := by
    ext ⟨v, hv⟩
    simp only [Set.mem_preimage, VkCP2, Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨⟨w, hw⟩, hwk, hmk⟩
      have heq : Projectivization.mk ℂ w hw = Projectivization.mk ℂ v hv := hmk
      rw [Projectivization.mk_eq_mk_iff] at heq
      obtain ⟨c, hc⟩ := heq
      intro hv0
      apply hwk
      change w k = 0
      rw [← hc]
      simp [hv0]
    · intro hvk'; exact ⟨⟨v, hv⟩, hvk', rfl⟩
  have hVk_open : IsOpen VkCP2 := by
    change IsOpen (Projectivization.mk' ℂ ⁻¹' VkCP2)
    rw [hpreVk]
    exact isOpen_ne.preimage ((continuous_apply k).comp continuous_subtype_val)
  let WCP2 : Set ComplexProjectivePlane := VkCP2 ∩ secCP2 ⁻¹' B
  have hWCP2_open : IsOpen WCP2 := by
    change IsOpen (Projectivization.mk' ℂ ⁻¹' WCP2)
    have hpre : Projectivization.mk' ℂ ⁻¹' WCP2 =
        {v : {v : Fin 3 → ℂ // v ≠ 0} | v.1 k ≠ 0} ∩ secRaw ⁻¹' B := by
      ext v
      simp only [WCP2, Set.preimage_inter, hpreVk, Set.mem_inter_iff, Set.mem_preimage,
        hsecCP2_mk]
    rw [hpre]
    have hcontRaw : ContinuousOn secRaw {v : {v : Fin 3 → ℂ // v ≠ 0} | v.1 k ≠ 0} := by
      intro v hv
      have hc : ContinuousAt (fun w : {v : Fin 3 → ℂ // v ≠ 0} => v₀ k / w.1 k) v :=
        continuousAt_const.div ((continuous_apply k).comp continuous_subtype_val).continuousAt hv
      exact (hc.smul continuous_subtype_val.continuousAt).continuousWithinAt
    exact hcontRaw.isOpen_inter_preimage
      (isOpen_ne.preimage ((continuous_apply k).comp continuous_subtype_val)) hB_open
  let W : Set UCompl := Subtype.val ⁻¹' WCP2
  have hW_open : IsOpen W := hWCP2_open.preimage continuous_subtype_val
  have hx0_W : x₀ ∈ W := by
    rw [← he₀]
    change Projectivization.mk' ℂ ⟨v₀, hv₀_ne⟩ ∈ WCP2
    refine ⟨⟨⟨v₀, hv₀_ne⟩, hvk, rfl⟩, ?_⟩
    rw [Set.mem_preimage, hsecCP2_mk]
    have hsec0 : secRaw ⟨v₀, hv₀_ne⟩ = v₀ := by
      ext i; simp [secRaw, div_self hvk]
    rwa [hsec0]
  have hsec_cont : ContinuousOn (fun x : UCompl => secCP2 x.1) W := by
    have hcp : ContinuousOn secCP2 WCP2 := by
      rw [continuousOn_open_iff hWCP2_open]
      intro U hU
      change IsOpen (Projectivization.mk' ℂ ⁻¹' (WCP2 ∩ secCP2 ⁻¹' U))
      have hpre : Projectivization.mk' ℂ ⁻¹' (WCP2 ∩ secCP2 ⁻¹' U) =
          ({v : {v : Fin 3 → ℂ // v ≠ 0} | v.1 k ≠ 0} ∩ secRaw ⁻¹' B) ∩ secRaw ⁻¹' U := by
        ext v
        simp only [WCP2, Set.preimage_inter, hpreVk, Set.mem_inter_iff, Set.mem_preimage,
          hsecCP2_mk]
      rw [hpre, Set.inter_assoc, ← Set.preimage_inter]
      have hcontRaw : ContinuousOn secRaw {v : {v : Fin 3 → ℂ // v ≠ 0} | v.1 k ≠ 0} := by
        intro v hv
        have hc : ContinuousAt (fun w : {v : Fin 3 → ℂ // v ≠ 0} => v₀ k / w.1 k) v :=
          continuousAt_const.div ((continuous_apply k).comp continuous_subtype_val).continuousAt hv
        exact (hc.smul continuous_subtype_val.continuousAt).continuousWithinAt
      exact hcontRaw.isOpen_inter_preimage
        (isOpen_ne.preimage ((continuous_apply k).comp continuous_subtype_val)) (hB_open.inter hU)
    exact hcp.comp continuous_subtype_val.continuousOn (fun _ hx => hx)
  -- For `v ∈ B`, Vieta holds for `(ρ0 v, ρ1 v, ρ2 v)` because they are 3 distinct roots of the monic cubic
  have hvieta : ∀ v ∈ B,
      ρ0 v + ρ1 v + ρ2 v = 0 ∧
      (ρ0 v) ^ 2 + (ρ1 v) ^ 2 + (ρ2 v) ^ 2 = 2 * f2Val v ∧
      ρ0 v * ρ1 v * ρ2 v = -4 * (v 0 * v 1 * v 2) := by
    intro v hv
    have hr0 := hρ0r v hv.1.1.1
    have hr1 := hρ1r v hv.1.1.2
    have hr2 := hρ2r v hv.1.2
    unfold cubicPoly at hr0 hr1 hr2
    have h01 : ρ0 v - ρ1 v ≠ 0 := sub_ne_zero.mpr hv.2.1
    have h12 : ρ1 v - ρ2 v ≠ 0 := sub_ne_zero.mpr hv.2.2.1
    have h20 : ρ2 v - ρ0 v ≠ 0 := sub_ne_zero.mpr hv.2.2.2
    have hd01 : (ρ0 v) ^ 2 + ρ0 v * ρ1 v + (ρ1 v) ^ 2 = f2Val v := by
      have h : (ρ0 v - ρ1 v) * ((ρ0 v) ^ 2 + ρ0 v * ρ1 v + (ρ1 v) ^ 2 - f2Val v) = 0 := by
        linear_combination hr0 - hr1
      exact sub_eq_zero.mp (mul_left_cancel₀ h01 (by simpa using h))
    have hd12 : (ρ1 v) ^ 2 + ρ1 v * ρ2 v + (ρ2 v) ^ 2 = f2Val v := by
      have h : (ρ1 v - ρ2 v) * ((ρ1 v) ^ 2 + ρ1 v * ρ2 v + (ρ2 v) ^ 2 - f2Val v) = 0 := by
        linear_combination hr1 - hr2
      exact sub_eq_zero.mp (mul_left_cancel₀ h12 (by simpa using h))
    have hsum : ρ0 v + ρ1 v + ρ2 v = 0 := by
      have h : (ρ2 v - ρ0 v) * (ρ0 v + ρ1 v + ρ2 v) = 0 := by
        linear_combination hd12 - hd01
      exact mul_left_cancel₀ h20 (by simpa using h)
    have hsq : (ρ0 v) ^ 2 + (ρ1 v) ^ 2 + (ρ2 v) ^ 2 = 2 * f2Val v := by
      linear_combination hd01 + hd12 - (ρ1 v) * hsum
    have hprod : ρ0 v * ρ1 v * ρ2 v = -4 * (v 0 * v 1 * v 2) := by
      have hsub : ρ2 v = -(ρ0 v + ρ1 v) := by linear_combination hsum
      have h1 : (ρ0 v) ^ 3 - f2Val v * ρ0 v = -4 * (v 0 * v 1 * v 2) := by linear_combination hr0
      rw [← h1, ← hd01, hsub]; ring
    exact ⟨hsum, hsq, hprod⟩
  let toE (v : Fin 3 → ℂ) (hv : v ∈ B) : ESpace :=
    let μ := (ρ0 v - ρ1 v)⁻¹
    let r : Fin 3 → ℂ := ![ρ0 v, ρ1 v, ρ2 v]
    ⟨(μ • v, fun i => μ * r i), by
      have h01 : ρ0 v - ρ1 v ≠ 0 := sub_ne_zero.mpr hv.2.1
      have hμ : μ ≠ 0 := inv_ne_zero h01
      obtain ⟨hsum, hsq, hprod⟩ := hvieta v hv
      have hr0 : r 0 = ρ0 v := rfl
      have hr1 : r 1 = ρ1 v := rfl
      have hr2 : r 2 = ρ2 v := rfl
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · dsimp only; rw [hr0, hr1]; dsimp only [μ]
        field_simp [h01]
      · dsimp only; rw [hr0, hr1, hr2]
        linear_combination μ * hsum
      · dsimp only; rw [f2Val_smul, hr0, hr1, hr2]
        linear_combination μ ^ 2 * hsq
      · dsimp only; rw [hr0, hr1, hr2]; simp only [Pi.smul_apply, smul_eq_mul]
        linear_combination μ ^ 3 * hprod
      · intro i j hij
        have hrij : r i = r j := mul_left_cancel₀ hμ hij
        fin_cases i <;> fin_cases j <;> simp [r] at hrij ⊢
        · exact absurd hrij hv.2.1
        · exact absurd hrij.symm hv.2.2.2
        · exact absurd hrij.symm hv.2.1
        · exact absurd hrij hv.2.2.1
        · exact absurd hrij hv.2.2.2
        · exact absurd hrij.symm hv.2.2.1⟩
  classical
  let sec : UCompl → ESpace := fun x =>
    if hx : x ∈ W then toE (secCP2 x.1) hx.2 else e₀
  refine ⟨W, sec, hW_open, hx0_W, ?_, ?_⟩
  · have hpair_cont : ContinuousOn (fun x : UCompl =>
        let v := secCP2 x.1
        let μ := (ρ0 v - ρ1 v)⁻¹
        (μ • v, fun i : Fin 3 => μ * (![ρ0 v, ρ1 v, ρ2 v] : Fin 3 → ℂ) i)) W := by
      have hρ0x : ContinuousOn (fun x : UCompl => ρ0 (secCP2 x.1)) W :=
        hρ0c.comp hsec_cont fun x hx => hx.2.1.1.1
      have hρ1x : ContinuousOn (fun x : UCompl => ρ1 (secCP2 x.1)) W :=
        hρ1c.comp hsec_cont fun x hx => hx.2.1.1.2
      have hρ2x : ContinuousOn (fun x : UCompl => ρ2 (secCP2 x.1)) W :=
        hρ2c.comp hsec_cont fun x hx => hx.2.1.2
      have hμx : ContinuousOn (fun x : UCompl => (ρ0 (secCP2 x.1) - ρ1 (secCP2 x.1))⁻¹) W :=
        (hρ0x.sub hρ1x).inv₀ fun x hx => sub_ne_zero.mpr hx.2.2.1
      refine ContinuousOn.prodMk (hμx.smul hsec_cont) ?_
      rw [continuousOn_pi]
      intro i
      fin_cases i
      · change ContinuousOn (fun x : UCompl => (ρ0 (secCP2 x.1) - ρ1 (secCP2 x.1))⁻¹ * ρ0 (secCP2 x.1)) W
        exact hμx.mul hρ0x
      · change ContinuousOn (fun x : UCompl => (ρ0 (secCP2 x.1) - ρ1 (secCP2 x.1))⁻¹ * ρ1 (secCP2 x.1)) W
        exact hμx.mul hρ1x
      · change ContinuousOn (fun x : UCompl => (ρ0 (secCP2 x.1) - ρ1 (secCP2 x.1))⁻¹ * ρ2 (secCP2 x.1)) W
        exact hμx.mul hρ2x
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.subtype_mk ?_ _
    have hc_res := continuousOn_iff_continuous_domRestrict.mp hpair_cont
    refine hc_res.congr fun ⟨x, hx⟩ => ?_
    change _ = (if h : x ∈ W then toE (secCP2 x.1) h.2 else e₀).1
    rw [dif_pos hx]
    rfl
  · intro x hx
    change projE (if h : x ∈ W then toE (secCP2 x.1) h.2 else e₀) = x
    rw [dif_pos hx]
    apply Subtype.ext
    obtain ⟨⟨v, hv⟩, hvk', hmk⟩ := hx.1
    have hsec_x : secCP2 x.1 = (v₀ k / v k) • v := by
      rw [← hmk]; exact hsecCP2_mk ⟨v, hv⟩
    have hμ0 : (ρ0 (secCP2 x.1) - ρ1 (secCP2 x.1))⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hx.2.2.1)
    have hsc0 : v₀ k / v k ≠ 0 := div_ne_zero hvk hvk'
    change Projectivization.mk ℂ ((ρ0 (secCP2 x.1) - ρ1 (secCP2 x.1))⁻¹ • secCP2 x.1) _ = x.1
    refine Eq.trans ?_ hmk
    change Projectivization.mk ℂ ((ρ0 (secCP2 x.1) - ρ1 (secCP2 x.1))⁻¹ • secCP2 x.1) _ =
      Projectivization.mk ℂ v hv
    rw [Projectivization.mk_eq_mk_iff]
    refine ⟨Units.mk0 _ (mul_ne_zero hμ0 hsc0), ?_⟩
    rw [Units.smul_def, Units.val_mk0, ← smul_smul, ← hsec_x]

/-! ### Self-contained homotopy-lifting endpoint invariance -/

/-- Two continuous lifts of the same map from a connected space that agree at one point are equal. -/
lemma lift_eq_of_eq_at {T : Type*} [TopologicalSpace T] [ConnectedSpace T]
    {γ₁ γ₂ : T → ESpace} (h₁ : Continuous γ₁) (h₂ : Continuous γ₂)
    (hproj : ∀ t, projE (γ₁ t) = projE (γ₂ t)) {t₀ : T} (heq : γ₁ t₀ = γ₂ t₀) :
    γ₁ = γ₂ := by
  have hcl : IsClosed {t : T | γ₁ t = γ₂ t} := isClosed_eq h₁ h₂
  have hop : IsOpen {t : T | γ₁ t = γ₂ t} := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    obtain ⟨W, sec, hWo, hWmem, hsecc, hsecp⟩ := exists_local_section (projE (γ₁ t))
    obtain ⟨g, hg⟩ := actE_fiber_transitive (hsecp _ hWmem)
    have hsheet_open : ∀ (γ : T → ESpace) (hγ : Continuous γ) (hgp : ∀ s, projE (γ s) = projE (γ₁ s)),
        γ t = actE g (sec (projE (γ₁ t))) →
        ∀ᶠ s in 𝓝 t, γ s = actE g (sec (projE (γ₁ s))) := by
      intro γ hγ hgp hgt
      let V := (projE ∘ γ₁) ⁻¹' W
      have hVo : IsOpen V := hWo.preimage (continuous_projE.comp h₁)
      have hVt : t ∈ V := hWmem
      have hbad : ∀ h : S3, h ≠ g → ∀ᶠ s in 𝓝 t, γ s ≠ actE h (sec (projE (γ₁ s))) := by
        intro h hne
        have hsec_at : ContinuousAt sec (projE (γ₁ t)) :=
          (hsecc _ hWmem).continuousAt (hWo.mem_nhds hWmem)
        have hcont_h : ContinuousAt (fun s => actE h (sec (projE (γ₁ s)))) t :=
          (continuous_actE h).continuousAt.comp
            (ContinuousAt.comp (g := sec) (f := fun s => projE (γ₁ s)) hsec_at
              (continuous_projE.comp h₁).continuousAt)
        have hne_t : (γ t, actE h (sec (projE (γ₁ t)))) ∈ (Set.diagonal ESpace)ᶜ := by
          simp only [Set.mem_compl_iff, Set.mem_diagonal_iff]
          rw [hgt]; intro heq'; exact hne (actE_free heq').symm
        have hev := (hγ.continuousAt.prodMk hcont_h).eventually
          (isClosed_diagonal.isOpen_compl.mem_nhds hne_t)
        exact hev.mono fun s hs => by simpa [Set.mem_diagonal_iff] using hs
      have hall : ∀ᶠ s in 𝓝 t, s ∈ V ∧ ∀ h : S3, h ≠ g → γ s ≠ actE h (sec (projE (γ₁ s))) :=
        Filter.inter_mem (hVo.mem_nhds hVt) ((Filter.eventually_all).mpr fun h =>
          if hne : h = g then Filter.Eventually.of_forall (fun _ habs => absurd hne habs)
          else (hbad h hne).mono fun _ hs _ => hs)
      refine hall.mono fun s ⟨hsV, hne⟩ => ?_
      have hsame : projE (sec (projE (γ₁ s))) = projE (γ s) :=
        (hsecp _ hsV).trans (hgp s).symm
      obtain ⟨h, hh⟩ := actE_fiber_transitive hsame
      by_cases hhg : h = g
      · rw [← hh, hhg]
      · exact absurd hh.symm (hne h hhg)
    have h1ev := hsheet_open γ₁ h₁ (fun _ => rfl) hg.symm
    have h2ev := hsheet_open γ₂ h₂ (fun s => (hproj s).symm) (ht.symm.trans hg.symm)
    exact (h1ev.and h2ev).mono fun s ⟨h1s, h2s⟩ => h1s.trans h2s.symm
  have hall : {t : T | γ₁ t = γ₂ t} = Set.univ :=
    (isClopen_iff.mp ⟨hcl, hop⟩).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨t₀, heq⟩)
  funext t
  have : t ∈ ({s : T | γ₁ s = γ₂ s} : Set T) := hall.symm ▸ Set.mem_univ t
  exact this

/-- Every path `p : I → UCompl` lifts to `ESpace` starting from any point in the initial fiber. -/
lemma exists_path_lift (p : C(I, UCompl)) (e₀ : ESpace) (h0 : projE e₀ = p 0) :
    ∃ γ : C(I, ESpace), γ 0 = e₀ ∧ ∀ t : I, projE (γ t) = p t := by
  have hcov : ∀ t : I, ∃ (W : Set UCompl) (sec : UCompl → ESpace),
      IsOpen W ∧ p t ∈ W ∧ ContinuousOn sec W ∧ ∀ x ∈ W, projE (sec x) = x :=
    fun t => exists_local_section (p t)
  choose W sec hWo hWp hsecc hsecp using hcov
  have hopen_cov : ∀ t : I, IsOpen (p ⁻¹' W t) := fun t => (hWo t).preimage p.continuous
  have hcover : (Set.univ : Set I) ⊆ ⋃ t : I, p ⁻¹' W t := fun t _ =>
    Set.mem_iUnion.mpr ⟨t, hWp t⟩
  obtain ⟨δ, hδ_pos, hleb⟩ :=
    lebesgue_number_lemma_of_metric isCompact_univ hopen_cov hcover
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : 0 < N := by
    have : (0 : ℝ) < 1 / δ := div_pos one_pos hδ_pos
    exact_mod_cast lt_trans this hN
  have hstep : (1 : ℝ) / N < δ := by
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
    rw [div_lt_iff₀ hN0]
    have := (div_lt_iff₀ hδ_pos).mp hN
    linarith
  -- For each `j < N`, the interval `[j/N, (j+1)/N]` lies inside `p ⁻¹' W (c j)`
  have hsub_int : ∀ j : ℕ, j < N →
      ∃ c : I, ∀ t : I, (j : ℝ) / N ≤ (t : ℝ) → (t : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / N →
        p t ∈ W c := by
    intro j hj
    let t_left : I := ⟨(j : ℝ) / N, by positivity,
      (div_le_one (Nat.cast_pos.mpr hNpos)).mpr (by exact_mod_cast le_of_lt hj)⟩
    obtain ⟨c, hc⟩ := hleb t_left (Set.mem_univ _)
    refine ⟨c, fun t ht1 ht2 => hc ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    have h1 : (t : ℝ) - (j : ℝ) / N ≤ 1 / N := by
      have : ((j + 1 : ℕ) : ℝ) / N = (j : ℝ) / N + 1 / N := by push_cast; ring
      linarith
    constructor <;> linarith
  choose c hc using hsub_int
  -- Build lifts inductively on `[0, k/N]` for `k ≤ N`
  have hind : ∀ k : ℕ, k ≤ N →
      ∃ γ : I → ESpace,
        ContinuousOn γ {t : I | (t : ℝ) ≤ (k : ℝ) / N} ∧
        γ 0 = e₀ ∧
        ∀ t : I, (t : ℝ) ≤ (k : ℝ) / N → projE (γ t) = p t := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ => e₀, continuousOn_const, rfl, fun t ht => ?_⟩
      have ht0 : t = 0 := by
        apply Subtype.ext
        have hge : (0 : ℝ) ≤ t := t.2.1
        simp only [Nat.cast_zero, zero_div] at ht
        rw [Set.Icc.coe_zero]
        linarith
      rw [ht0, h0]
    | succ k ih =>
      intro hk
      obtain ⟨γprev, hγc, hγ0, hγp⟩ := ih (Nat.le_of_succ_le hk)
      have hklt : k < N := Nat.lt_of_succ_le hk
      let tk : I := ⟨(k : ℝ) / N, by positivity,
        (div_le_one (Nat.cast_pos.mpr hNpos)).mpr (by exact_mod_cast le_of_lt hklt)⟩
      have htk_mem : p tk ∈ W (c k hklt) :=
        hc k hklt tk le_rfl (by
          have : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
          exact div_le_div_of_nonneg_right this (Nat.cast_nonneg N))
      have hproj_tk : projE (sec (c k hklt) (p tk)) = projE (γprev tk) := by
        rw [hsecp (c k hklt) _ htk_mem, hγp tk le_rfl]
      obtain ⟨g, hg⟩ := actE_fiber_transitive hproj_tk
      let γnew : I → ESpace := fun t =>
        if (t : ℝ) ≤ (k : ℝ) / N then γprev t else actE g (sec (c k hklt) (p t))
      have hclosed1 : IsClosed {t : I | (t : ℝ) ≤ (k : ℝ) / N} :=
        isClosed_le continuous_subtype_val continuous_const
      have hclosed2 : IsClosed {t : I | (k : ℝ) / N ≤ (t : ℝ) ∧ (t : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / N} :=
        (isClosed_le continuous_const continuous_subtype_val).inter
          (isClosed_le continuous_subtype_val continuous_const)
      have hcont2 : ContinuousOn (fun t : I => actE g (sec (c k hklt) (p t)))
          {t : I | (k : ℝ) / N ≤ (t : ℝ) ∧ (t : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / N} :=
        (continuous_actE g).comp_continuousOn
          ((hsecc (c k hklt)).comp p.continuous.continuousOn fun t ht => hc k hklt t ht.1 ht.2)
      have hagree : ∀ t : I, (t : ℝ) = (k : ℝ) / N →
          γprev t = actE g (sec (c k hklt) (p t)) := by
        intro t ht
        have hteq : t = tk := Subtype.ext ht
        rw [hteq, hg]
      have hcont_new : ContinuousOn γnew {t : I | (t : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / N} := by
        have hunion : {t : I | (t : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / N} =
            {t : I | (t : ℝ) ≤ (k : ℝ) / N} ∪
              {t : I | (k : ℝ) / N ≤ (t : ℝ) ∧ (t : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / N} := by
          ext t
          simp only [Set.mem_setOf_eq, Set.mem_union]
          constructor
          · intro hle
            by_cases h : (t : ℝ) ≤ (k : ℝ) / N
            · exact Or.inl h
            · exact Or.inr ⟨le_of_not_ge h, hle⟩
          · rintro (h | ⟨_, h⟩)
            · have : (k : ℝ) / N ≤ ((k + 1 : ℕ) : ℝ) / N :=
                div_le_div_of_nonneg_right (by push_cast; linarith) (Nat.cast_nonneg N)
              linarith
            · exact h
        rw [hunion]
        refine ContinuousOn.union_of_isClosed ?_ ?_ hclosed1 hclosed2
        · exact hγc.congr fun t ht => if_pos ht
        · refine hcont2.congr fun t ht => ?_
          dsimp only [γnew]
          split_ifs with hle
          · exact hagree t (le_antisymm hle ht.1)
          · rfl
      refine ⟨γnew, hcont_new, ?_, ?_⟩
      · have h0le : (0 : ℝ) ≤ (k : ℝ) / N := div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N)
        simp only [γnew, Set.Icc.coe_zero, if_pos h0le, hγ0]
      · intro t ht
        dsimp only [γnew]
        split_ifs with hle
        · exact hγp t hle
        · rw [projE_actE, hsecp (c k hklt) _ (hc k hklt t (le_of_not_ge hle) ht)]
  obtain ⟨γ, hγc, hγ0, hγp⟩ := hind N le_rfl
  have huniv : {t : I | (t : ℝ) ≤ (N : ℝ) / N} = Set.univ := by
    ext t
    have h1 : (N : ℝ) / N = 1 := div_self (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hNpos))
    simp [h1, t.2.2]
  rw [huniv] at hγc
  refine ⟨⟨γ, continuousOn_univ.mp hγc⟩, hγ0, fun t => ?_⟩
  have h1 : (N : ℝ) / N = 1 := div_self (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hNpos))
  exact hγp t (by rw [h1]; exact t.2.2)

/-- Homotopic loops in `UCompl` have lifts starting at `e₀` with the same endpoint. -/
lemma lift_endpoint_eq_of_homotopy {x₀ : UCompl} {p q : Path x₀ x₀}
    (H : Path.Homotopy p q) {e₀ : ESpace} (h0 : projE e₀ = x₀)
    {γp γq : C(I, ESpace)}
    (hp0 : γp 0 = e₀) (hproj_p : ∀ t, projE (γp t) = p t)
    (hq0 : γq 0 = e₀) (hproj_q : ∀ t, projE (γq t) = q t) :
    γp 1 = γq 1 := by
  let A (e_end : ESpace) : Set I :=
    {s : I | ∃ γ : C(I, ESpace), γ 0 = e₀ ∧ γ 1 = e_end ∧ ∀ t : I, projE (γ t) = H (s, t)}
  have hA_open : ∀ e_end : ESpace, IsOpen (A e_end) := by
    intro e_end
    rw [isOpen_iff_mem_nhds]
    intro s₀ ⟨γ₀, hγ₀0, hγ1, hγp⟩
    have hcov : ∀ t : I, ∃ (W : Set UCompl) (sec : UCompl → ESpace),
        IsOpen W ∧ H (s₀, t) ∈ W ∧ ContinuousOn sec W ∧ ∀ x ∈ W, projE (sec x) = x :=
      fun t => exists_local_section (H (s₀, t))
    choose W sec hWo hWH hsecc hsecp using hcov
    -- For each `t`, pick a box `ball s₀ r_t × ball t r_t` mapped into `W t`
    have hbox : ∀ t : I, ∃ r : ℝ, 0 < r ∧
        ∀ s t' : I, dist s s₀ < r → dist t' t < r → H (s, t') ∈ W t := by
      intro t
      have ho : IsOpen (H ⁻¹' W t) := (hWo t).preimage H.continuous
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp ho (s₀, t) (hWH t)
      exact ⟨r, hr, fun s t' hs ht' => hsub (by rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt hs ht')⟩
    choose r hr_pos hr_sub using hbox
    have hcover : (Set.univ : Set I) ⊆ ⋃ t : I, Metric.ball t (r t) :=
      fun t _ => Set.mem_iUnion.mpr ⟨t, Metric.mem_ball_self (hr_pos t)⟩
    obtain ⟨δ, hδ_pos, hleb⟩ :=
      lebesgue_number_lemma_of_metric isCompact_univ (fun t : I => Metric.isOpen_ball) hcover
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    have hNpos : 0 < N := by
      have : (0 : ℝ) < 1 / δ := div_pos one_pos hδ_pos
      exact_mod_cast lt_trans this hN
    have hstep : (1 : ℝ) / N < δ := by
      have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
      rw [div_lt_iff₀ hN0]
      have := (div_lt_iff₀ hδ_pos).mp hN
      linarith
    have hseg : ∀ j : Fin N, ∃ c : I, ∃ ρ : ℝ, 0 < ρ ∧
        ∀ s t : I, dist s s₀ < ρ →
          (j.1 : ℝ) / N ≤ (t : ℝ) → (t : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) / N →
          H (s, t) ∈ W c := by
      intro j
      let t_left : I := ⟨(j.1 : ℝ) / N, by positivity,
        (div_le_one (Nat.cast_pos.mpr hNpos)).mpr (by exact_mod_cast le_of_lt j.2)⟩
      obtain ⟨c, hc⟩ := hleb t_left (Set.mem_univ _)
      refine ⟨c, r c, hr_pos c, fun s t hs ht1 ht2 => hr_sub c s t hs ?_⟩
      apply hc
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      have h1 : (t : ℝ) - (j.1 : ℝ) / N ≤ 1 / N := by
        have : ((j.1 + 1 : ℕ) : ℝ) / N = (j.1 : ℝ) / N + 1 / N := by push_cast; ring
        linarith
      constructor <;> linarith
    choose c ρ hρ_pos hρ_sub using hseg
    -- On each subinterval `[j/N, (j+1)/N]`, `γ₀` agrees with `h j • sec (c j) (H (s₀, t))`
    have hsheet : ∀ j : Fin N, ∃ h : S3, ∀ t : I,
        (j.1 : ℝ) / N ≤ (t : ℝ) → (t : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) / N →
        γ₀ t = actE h (sec (c j) (H (s₀, t))) := by
      intro j
      let tj : I := ⟨(j.1 : ℝ) / N, by positivity,
        (div_le_one (Nat.cast_pos.mpr hNpos)).mpr (by exact_mod_cast le_of_lt j.2)⟩
      have htjW : H (s₀, tj) ∈ W (c j) :=
        hρ_sub j s₀ tj (by simp [hρ_pos j]) le_rfl
          (div_le_div_of_nonneg_right (by push_cast; linarith) (Nat.cast_nonneg N))
      have hproj_eq : projE (sec (c j) (H (s₀, tj))) = projE (γ₀ tj) :=
        (hsecp (c j) _ htjW).trans (hγp tj).symm
      obtain ⟨h, hh⟩ := actE_fiber_transitive hproj_eq
      refine ⟨h, fun t ht1 ht2 => ?_⟩
      let J : Set I := {u : I | (j.1 : ℝ) / N ≤ (u : ℝ) ∧ (u : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) / N}
      have hJconn : IsConnected J := by
        have hJeq : J = Set.Icc tj ⟨((j.1 + 1 : ℕ) : ℝ) / N, by positivity,
            (div_le_one (Nat.cast_pos.mpr hNpos)).mpr (by exact_mod_cast j.2)⟩ := by
          ext u; rfl
        rw [hJeq]
        exact isConnected_Icc (by
          change (j.1 : ℝ) / N ≤ ((j.1 + 1 : ℕ) : ℝ) / N
          exact div_le_div_of_nonneg_right (by push_cast; linarith) (Nat.cast_nonneg N))
      haveI : ConnectedSpace J := Subtype.connectedSpace hJconn
      have h1c : Continuous (fun u : J => γ₀ u.1) := γ₀.continuous.comp continuous_subtype_val
      have h2c : Continuous (fun u : J => actE h (sec (c j) (H (s₀, u.1)))) := by
        have hHcont : Continuous (fun u : J => H (s₀, u.1)) :=
          H.continuous.comp (continuous_const.prodMk continuous_subtype_val)
        refine (continuous_actE h).comp ?_
        exact continuousOn_iff_continuous_restrict.mp
          ((hsecc (c j)).comp (H.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
            fun u hu => hρ_sub j s₀ u (by simp [hρ_pos j]) hu.1 hu.2)
      have hpeq : ∀ u : J, projE (γ₀ u.1) = projE (actE h (sec (c j) (H (s₀, u.1)))) := fun u => by
        rw [hγp u.1, projE_actE, hsecp (c j) _ (hρ_sub j s₀ u.1 (by simp [hρ_pos j]) u.2.1 u.2.2)]
      have hteq := lift_eq_of_eq_at h1c h2c hpeq
        (t₀ := ⟨tj, le_rfl, div_le_div_of_nonneg_right (by push_cast; linarith) (Nat.cast_nonneg N)⟩)
        hh.symm
      exact congrFun hteq ⟨t, ht1, ht2⟩
    choose h hh using hsheet
    -- Find a single small ball `Metric.ball s₀ ρ_all` where ALL segment boxes hold AND adjacent sheets match
    let ρ_min : ℝ := if hne : (Finset.univ : Finset (Fin N)).Nonempty then
      (Finset.univ.inf' hne ρ) else 1
    have hρ_min_pos : 0 < ρ_min := by
      dsimp only [ρ_min]
      split_ifs with hne
      · rw [Finset.lt_inf'_iff]; intro j _; exact hρ_pos j
      · norm_num
    have hρ_min_le : ∀ j : Fin N, ρ_min ≤ ρ j := by
      intro j
      have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨j, Finset.mem_univ j⟩
      simp only [ρ_min, dif_pos hne]
      exact Finset.inf'_le ρ (Finset.mem_univ j)
    -- For each interior cut `j : Fin N` with `j.1 + 1 < N`, adjacent sheets agree on `Metric.ball s₀ ρ_min`
    -- (because `Metric.ball s₀ ρ_min` is connected and both lift `s ↦ H(s, (j+1)/N)` and agree at `s₀`!)
    have hadj : ∀ (j : Fin N) (hj : j.1 + 1 < N) (s : I), dist s s₀ < ρ_min →
        let tj1 : I := ⟨((j.1 + 1 : ℕ) : ℝ) / N, by positivity,
          (div_le_one (Nat.cast_pos.mpr hNpos)).mpr (by exact_mod_cast le_of_lt hj)⟩
        actE (h j) (sec (c j) (H (s, tj1))) =
          actE (h ⟨j.1 + 1, hj⟩) (sec (c ⟨j.1 + 1, hj⟩) (H (s, tj1))) := by
      intro j hj s hs
      let tj1 : I := ⟨((j.1 + 1 : ℕ) : ℝ) / N, by positivity,
        (div_le_one (Nat.cast_pos.mpr hNpos)).mpr (by exact_mod_cast le_of_lt hj)⟩
      let B_s : Set I := Metric.ball s₀ ρ_min
      have hB_conn : IsConnected B_s := by
        have hconv : Convex ℝ (Subtype.val '' B_s) := by
          rintro x ⟨u, hu, rfl⟩ y ⟨v, hv, rfl⟩ a b ha hb hab
          have hu' : |(u : ℝ) - s₀| < ρ_min := by simpa [B_s, Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] using hu
          have hv' : |(v : ℝ) - s₀| < ρ_min := by simpa [B_s, Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] using hv
          have h0 : 0 ≤ a * (u : ℝ) + b * (v : ℝ) := add_nonneg (mul_nonneg ha u.2.1) (mul_nonneg hb v.2.1)
          have h1 : a * (u : ℝ) + b * (v : ℝ) ≤ 1 := by
            have := add_le_add (mul_le_mul_of_nonneg_left u.2.2 ha) (mul_le_mul_of_nonneg_left v.2.2 hb)
            linarith
          refine ⟨⟨a * u + b * v, h0, h1⟩, ?_, rfl⟩
          simp only [B_s, Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
          have hcomb : a * (u : ℝ) + b * (v : ℝ) - s₀ = a * ((u : ℝ) - s₀) + b * ((v : ℝ) - s₀) := by
            linear_combination (s₀ : ℝ) * hab
          rw [hcomb]
          calc |a * ((u : ℝ) - s₀) + b * ((v : ℝ) - s₀)|
              ≤ |a * ((u : ℝ) - s₀)| + |b * ((v : ℝ) - s₀)| := abs_add_le _ _
            _ = a * |(u : ℝ) - s₀| + b * |(v : ℝ) - s₀| := by
                rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
            _ < a * ρ_min + b * ρ_min := by
                by_cases ha0 : a = 0
                · have hb1 : b = 1 := by linarith
                  rw [ha0, hb1]; linarith
                · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
                  have hlt1 := mul_lt_mul_of_pos_left hu' ha_pos
                  have hle2 := mul_le_mul_of_nonneg_left (le_of_lt hv') hb
                  linarith
            _ = ρ_min := by linear_combination ρ_min * hab
        have hconn_img : IsConnected (Subtype.val '' B_s) :=
          hconv.isConnected ⟨(s₀ : ℝ), ⟨s₀, Metric.mem_ball_self hρ_min_pos, rfl⟩⟩
        have himg : IsPreconnected B_s :=
          Topology.IsInducing.subtypeVal.isPreconnected_image.mp hconn_img.isPreconnected
        exact ⟨⟨s₀, Metric.mem_ball_self hρ_min_pos⟩, himg⟩
      haveI : ConnectedSpace B_s := Subtype.connectedSpace hB_conn
      let j' : Fin N := ⟨j.1 + 1, hj⟩
      have hle_j : (j.1 : ℝ) / N ≤ ((j.1 + 1 : ℕ) : ℝ) / N :=
        div_le_div_of_nonneg_right (by push_cast; linarith) (Nat.cast_nonneg N)
      have hle_j' : ((j'.1 : ℕ) : ℝ) / N ≤ ((j'.1 + 1 : ℕ) : ℝ) / N :=
        div_le_div_of_nonneg_right (by push_cast; linarith) (Nat.cast_nonneg N)
      have h1c : Continuous (fun u : B_s => actE (h j) (sec (c j) (H (u.1, tj1)))) := by
        refine (continuous_actE (h j)).comp ?_
        exact continuousOn_iff_continuous_restrict.mp
          ((hsecc (c j)).comp (H.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
            fun u hu => hρ_sub j u tj1 (lt_of_lt_of_le (Metric.mem_ball.mp hu) (hρ_min_le j))
              hle_j le_rfl)
      have h2c : Continuous (fun u : B_s => actE (h j') (sec (c j') (H (u.1, tj1)))) := by
        refine (continuous_actE (h j')).comp ?_
        exact continuousOn_iff_continuous_restrict.mp
          ((hsecc (c j')).comp (H.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
            fun u hu => hρ_sub j' u tj1 (lt_of_lt_of_le (Metric.mem_ball.mp hu) (hρ_min_le j'))
              le_rfl hle_j')
      have hpeq : ∀ u : B_s,
          projE (actE (h j) (sec (c j) (H (u.1, tj1)))) =
          projE (actE (h j') (sec (c j') (H (u.1, tj1)))) := fun u => by
        rw [projE_actE, projE_actE,
          hsecp (c j) _ (hρ_sub j u.1 tj1 (lt_of_lt_of_le (Metric.mem_ball.mp u.2) (hρ_min_le j))
            hle_j le_rfl),
          hsecp (c j') _ (hρ_sub j' u.1 tj1 (lt_of_lt_of_le (Metric.mem_ball.mp u.2) (hρ_min_le j'))
            le_rfl hle_j')]
      have hat0 : actE (h j) (sec (c j) (H (s₀, tj1))) = actE (h j') (sec (c j') (H (s₀, tj1))) := by
        rw [← hh j tj1 hle_j le_rfl, ← hh j' tj1 le_rfl hle_j']
      exact congrFun (lift_eq_of_eq_at h1c h2c hpeq
        (t₀ := ⟨s₀, Metric.mem_ball_self hρ_min_pos⟩) hat0) ⟨s, hs⟩
    -- Now for every `s ∈ Metric.ball s₀ ρ_min`, glue the `N` pieces to get `γ_s` proving `s ∈ A e_end`
    filter_upwards [Metric.ball_mem_nhds s₀ hρ_min_pos] with s hs
    have hind_s : ∀ k : ℕ, (hk : k ≤ N) →
        ∃ γ : I → ESpace,
          ContinuousOn γ {t : I | (t : ℝ) ≤ (k : ℝ) / N} ∧
          γ 0 = e₀ ∧
          (∀ (j : Fin N), j.1 < k → ∀ t : I,
            (j.1 : ℝ) / N ≤ (t : ℝ) → (t : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) / N →
            γ t = actE (h j) (sec (c j) (H (s, t)))) := by
      intro k
      induction k with
      | zero =>
        intro _
        exact ⟨fun _ => e₀, continuousOn_const, rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
      | succ k ih =>
        intro hk
        obtain ⟨γprev, hγc, hγ0, hγseg⟩ := ih (Nat.le_of_succ_le hk)
        have hklt : k < N := Nat.lt_of_succ_le hk
        let jk : Fin N := ⟨k, hklt⟩
        let γnew : I → ESpace := fun t =>
          if (t : ℝ) ≤ (k : ℝ) / N then γprev t else actE (h jk) (sec (c jk) (H (s, t)))
        have hagree : ∀ t : I, (t : ℝ) = (k : ℝ) / N →
            γprev t = actE (h jk) (sec (c jk) (H (s, t))) := by
          intro t ht
          cases k with
          | zero =>
            have ht0 : t = 0 := Subtype.ext (by simpa using ht)
            rw [ht0, hγ0]
            have hH0 : H (s, 0) = H (s₀, 0) :=
              (H.prop' s 0 (Or.inl rfl)).trans (H.prop' s₀ 0 (Or.inl rfl)).symm
            rw [hH0, ← hh jk 0 (by simp [jk]) (by positivity), hγ₀0]
          | succ m =>
            have hmlt : m < N := by omega
            let jm : Fin N := ⟨m, hmlt⟩
            have hprev := hγseg jm (Nat.lt_succ_self m) t
              (by rw [ht]; exact div_le_div_of_nonneg_right (by push_cast; linarith) (Nat.cast_nonneg N))
              (le_of_eq ht)
            rw [hprev]
            have hteq : t = ⟨((m + 1 : ℕ) : ℝ) / N, by positivity,
                (div_le_one (Nat.cast_pos.mpr hNpos)).mpr (by exact_mod_cast le_of_lt hklt)⟩ :=
              Subtype.ext ht
            rw [hteq]
            exact hadj jm hklt s (Metric.mem_ball.mp hs)
        have hclosed1 : IsClosed {t : I | (t : ℝ) ≤ (k : ℝ) / N} :=
          isClosed_le continuous_subtype_val continuous_const
        have hclosed2 : IsClosed {t : I | (k : ℝ) / N ≤ (t : ℝ) ∧ (t : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / N} :=
          (isClosed_le continuous_const continuous_subtype_val).inter
            (isClosed_le continuous_subtype_val continuous_const)
        have hcont2 : ContinuousOn (fun t : I => actE (h jk) (sec (c jk) (H (s, t))))
            {t : I | (k : ℝ) / N ≤ (t : ℝ) ∧ (t : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / N} :=
          (continuous_actE (h jk)).comp_continuousOn
            ((hsecc (c jk)).comp (H.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
              fun t ht => hρ_sub jk s t (lt_of_lt_of_le (Metric.mem_ball.mp hs) (hρ_min_le jk)) ht.1 ht.2)
        have hcont_new : ContinuousOn γnew {t : I | (t : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / N} := by
          have hunion : {t : I | (t : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / N} =
              {t : I | (t : ℝ) ≤ (k : ℝ) / N} ∪
                {t : I | (k : ℝ) / N ≤ (t : ℝ) ∧ (t : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / N} := by
            ext t; simp only [Set.mem_setOf_eq, Set.mem_union]
            constructor
            · intro hle
              by_cases h' : (t : ℝ) ≤ (k : ℝ) / N
              · exact Or.inl h'
              · exact Or.inr ⟨le_of_not_ge h', hle⟩
            · rintro (h' | ⟨_, h'⟩)
              · exact le_trans h' (div_le_div_of_nonneg_right (by push_cast; linarith) (Nat.cast_nonneg N))
              · exact h'
          rw [hunion]
          refine ContinuousOn.union_of_isClosed ?_ ?_ hclosed1 hclosed2
          · exact hγc.congr fun t ht => if_pos ht
          · refine hcont2.congr fun t ht => ?_
            dsimp only [γnew]
            split_ifs with hle
            · exact hagree t (le_antisymm hle ht.1)
            · rfl
        refine ⟨γnew, hcont_new, ?_, ?_⟩
        · have h0le : (0 : ℝ) ≤ (k : ℝ) / N := div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N)
          simp only [γnew, Set.Icc.coe_zero, if_pos h0le, hγ0]
        · intro j hj t ht1 ht2
          by_cases hjk : j.1 < k
          · have htle : (t : ℝ) ≤ (k : ℝ) / N :=
              le_trans ht2 (div_le_div_of_nonneg_right (by exact_mod_cast hjk) (Nat.cast_nonneg N))
            simp only [γnew, if_pos htle]
            exact hγseg j hjk t ht1 ht2
          · have hj_eq : j = jk := Fin.ext (by dsimp [jk]; omega)
            subst hj_eq
            dsimp only [γnew]
            split_ifs with hle
            · exact hagree t (le_antisymm hle ht1)
            · rfl
    obtain ⟨γs, hγsc, hγs0, hγsseg⟩ := hind_s N le_rfl
    have huniv : {t : I | (t : ℝ) ≤ (N : ℝ) / N} = Set.univ := by
      ext t
      have h1 : (N : ℝ) / N = 1 := div_self (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hNpos))
      simp [h1, t.2.2]
    rw [huniv] at hγsc
    refine ⟨⟨γs, continuousOn_univ.mp hγsc⟩, hγs0, ?_, ?_⟩
    · let jlast : Fin N := ⟨N - 1, Nat.sub_lt hNpos one_pos⟩
      have h1eq : ((jlast.1 + 1 : ℕ) : ℝ) / N = 1 := by
        have : jlast.1 + 1 = N := Nat.sub_add_cancel hNpos
        rw [this]; exact div_self (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hNpos))
      have hle1 : (jlast.1 : ℝ) / N ≤ (1 : I) := by
        change (jlast.1 : ℝ) / N ≤ 1
        exact (div_le_one (Nat.cast_pos.mpr hNpos)).mpr (by exact_mod_cast le_of_lt jlast.2)
      have hval := hγsseg jlast jlast.2 1 hle1 (by change (1 : ℝ) ≤ _; rw [h1eq])
      have hH1 : H (s, 1) = H (s₀, 1) :=
        (H.prop' s 1 (Or.inr rfl)).trans (H.prop' s₀ 1 (Or.inr rfl)).symm
      change γs 1 = e_end
      rw [hval, hH1, ← hh jlast 1 hle1 (by change (1 : ℝ) ≤ _; rw [h1eq]), hγ1]
    · intro t
      have hexj : ∃ j : Fin N, (j.1 : ℝ) / N ≤ (t : ℝ) ∧ (t : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) / N := by
        by_cases ht1 : (t : ℝ) = 1
        · refine ⟨⟨N - 1, Nat.sub_lt hNpos one_pos⟩, ?_, ?_⟩
          · rw [ht1]; exact (div_le_one (Nat.cast_pos.mpr hNpos)).mpr (by exact_mod_cast Nat.sub_le N 1)
          · have : N - 1 + 1 = N := Nat.sub_add_cancel hNpos
            rw [ht1, this, div_self (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hNpos))]
        · have htlt : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 ht1
          let k := Nat.floor ((t : ℝ) * N)
          have hklt : k < N := by
            rw [Nat.floor_lt (mul_nonneg t.2.1 (Nat.cast_nonneg N))]
            have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
            nlinarith
          refine ⟨⟨k, hklt⟩, ?_, ?_⟩
          · rw [div_le_iff₀ (Nat.cast_pos.mpr hNpos)]
            exact Nat.floor_le (mul_nonneg t.2.1 (Nat.cast_nonneg N))
          · rw [le_div_iff₀ (Nat.cast_pos.mpr hNpos)]
            exact le_of_lt (by simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((t : ℝ) * N))
      obtain ⟨j, hj1, hj2⟩ := hexj
      change projE (γs t) = H (s, t)
      rw [hγsseg j j.2 t hj1 hj2, projE_actE,
        hsecp (c j) _ (hρ_sub j s t (lt_of_lt_of_le (Metric.mem_ball.mp hs) (hρ_min_le j)) hj1 hj2)]
  -- `A (γp 1)` is clopen in `I`
  have hclopen : IsClopen (A (γp 1)) := by
    refine ⟨?_, hA_open (γp 1)⟩
    rw [← isOpen_compl_iff]
    have hcomp_eq : (A (γp 1))ᶜ = ⋃ e_end ∈ {e : ESpace | e ≠ γp 1}, A e_end := by
      ext s
      simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_setOf_eq]
      constructor
      · intro hs
        let ps : C(I, UCompl) := ⟨fun t => H (s, t), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
        obtain ⟨γs, hγs0, hγsp⟩ := exists_path_lift ps e₀
          (by simpa [ps, H.prop' s 0 (Or.inl rfl)] using h0)
        refine ⟨γs 1, ?_, ⟨γs, hγs0, rfl, hγsp⟩⟩
        intro heq
        exact hs ⟨γs, hγs0, heq, hγsp⟩
      · rintro ⟨e_end, hne, ⟨γ1, h10, h11, h1p⟩⟩ ⟨γ2, h20, h21, h2p⟩
        have hEq := lift_eq_of_eq_at γ1.continuous γ2.continuous
          (fun t => (h1p t).trans (h2p t).symm) (t₀ := 0) (h10.trans h20.symm)
        exact hne (h11.symm.trans ((congrFun hEq 1).trans h21))
    rw [hcomp_eq]
    exact isOpen_biUnion fun e_end _ => hA_open e_end
  have h0A : (0 : I) ∈ A (γp 1) :=
    ⟨γp, hp0, rfl, fun t => (hproj_p t).trans (H.apply_zero t).symm⟩
  have hall : A (γp 1) = Set.univ :=
    (isClopen_iff.mp hclopen).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨0, h0A⟩)
  have h1A : (1 : I) ∈ A (γp 1) := hall.symm ▸ Set.mem_univ 1
  obtain ⟨γ1, h10, h11, h1p⟩ := h1A
  have hEq := lift_eq_of_eq_at γ1.continuous γq.continuous
    (fun t => (h1p t).trans ((H.apply_one t).trans (hproj_q t).symm)) (t₀ := 0) (h10.trans hq0.symm)
  exact h11.symm.trans (congrFun hEq 1)

/-! ### Explicit basepoint and two explicit lifted paths generating `S_3` -/

noncomputable def eBase : ESpace :=
  ⟨(![0, 1, 0], ![1, 0, -1]), by
    refine ⟨by simp, by simp, by simp [f2Val]; norm_num, by simp, ?_⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num at hij⟩

noncomputable def xBase : UCompl := projE eBase

def g02 : S3 := Equiv.swap 0 2
def g01 : S3 := Equiv.swap 0 1

lemma actE_g02_eBase : (actE g02 eBase).1 = (![0, -1, 0], ![1, 0, -1]) := by
  have h0 : g02.symm 0 = 2 := by decide
  have h1 : g02.symm 1 = 1 := by decide
  have h2 : g02.symm 2 = 0 := by decide
  apply Prod.ext
  · ext i; fin_cases i <;> simp [actE, eBase, h0, h1]
  · ext i; fin_cases i <;> simp [actE, eBase, h0, h1, h2]

lemma actE_g01_eBase : (actE g01 eBase).1 = (![0, -1, 0], ![0, -1, 1]) := by
  have h0 : g01.symm 0 = 1 := by decide
  have h1 : g01.symm 1 = 0 := by decide
  have h2 : g01.symm 2 = 2 := by decide
  apply Prod.ext
  · ext i; fin_cases i <;> simp [actE, eBase, h0, h1]
  · ext i; fin_cases i <;> simp [actE, eBase, h0, h1, h2]

/-- Path 1 in `ESpace`: 3 real segments around the coordinate triangle with constant roots `(1, 0, -1)`. -/
noncomputable def path1Vec (t : I) : Fin 3 → ℂ :=
  if (t : ℝ) ≤ 1 / 3 then
    ![0, (1 - 3 * (t : ℝ) : ℂ), -(3 * (t : ℝ) : ℂ)]
  else if (t : ℝ) ≤ 2 / 3 then
    ![(3 * (t : ℝ) - 1 : ℂ), 0, (3 * (t : ℝ) - 2 : ℂ)]
  else
    ![(3 - 3 * (t : ℝ) : ℂ), (2 - 3 * (t : ℝ) : ℂ), 0]

lemma path1_mem_E (t : I) : (path1Vec t, ![1, 0, -1]) ∈ ESet := by
  have hinj : Function.Injective (![1, 0, -1] : Fin 3 → ℂ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num at hij
  unfold path1Vec
  split_ifs with h1 h2
  · refine ⟨by simp, by simp, ?_, by simp, hinj⟩
    simp [f2Val]; ring
  · refine ⟨by simp, by simp, ?_, by simp, hinj⟩
    simp [f2Val]; ring
  · refine ⟨by simp, by simp, ?_, by simp, hinj⟩
    simp [f2Val]; ring

lemma continuous_path1Vec : Continuous path1Vec := by
  rw [continuous_pi_iff]
  intro i
  have hc1 : Continuous (fun t : I => (![0, (1 - 3 * (t : ℝ) : ℂ), -(3 * (t : ℝ) : ℂ)] : Fin 3 → ℂ) i) := by
    fin_cases i <;> simp <;> fun_prop
  have hc2 : Continuous (fun t : I => (![(3 * (t : ℝ) - 1 : ℂ), 0, (3 * (t : ℝ) - 2 : ℂ)] : Fin 3 → ℂ) i) := by
    fin_cases i <;> simp <;> fun_prop
  have hc3 : Continuous (fun t : I => (![(3 - 3 * (t : ℝ) : ℂ), (2 - 3 * (t : ℝ) : ℂ), 0] : Fin 3 → ℂ) i) := by
    fin_cases i <;> simp <;> fun_prop
  have hcl1 : IsClosed {t : I | (t : ℝ) ≤ 1 / 3} := isClosed_le continuous_subtype_val continuous_const
  have hcl2 : IsClosed {t : I | 1 / 3 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 2 / 3} :=
    (isClosed_le continuous_const continuous_subtype_val).inter (isClosed_le continuous_subtype_val continuous_const)
  have hcl3 : IsClosed {t : I | 2 / 3 ≤ (t : ℝ)} := isClosed_le continuous_const continuous_subtype_val
  rw [← continuousOn_univ]
  have huniv : (Set.univ : Set I) = ({t : I | (t : ℝ) ≤ 1 / 3} ∪
      {t : I | 1 / 3 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 2 / 3}) ∪ {t : I | 2 / 3 ≤ (t : ℝ)} := by
    ext t; simp only [Set.mem_univ, Set.mem_union, Set.mem_setOf_eq, true_iff]
    by_cases h1 : (t : ℝ) ≤ 1 / 3
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : (t : ℝ) ≤ 2 / 3
      · exact Or.inl (Or.inr ⟨le_of_not_ge h1, h2⟩)
      · exact Or.inr (le_of_not_ge h2)
  rw [huniv]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (hcl1.union hcl2) hcl3
  · refine ContinuousOn.union_of_isClosed ?_ ?_ hcl1 hcl2
    · exact hc1.continuousOn.congr fun t ht => by
        have htle : (t : ℝ) ≤ 1 / 3 := ht
        dsimp only [path1Vec]; rw [if_pos htle]
    · refine hc2.continuousOn.congr fun t ht => ?_
      dsimp only [path1Vec]
      split_ifs with h1 h2
      · have ht13 : (t : ℝ) = 1 / 3 := le_antisymm h1 ht.1
        fin_cases i <;> simp [ht13] <;> norm_num
      · rfl
      · exact absurd ht.2 h2
  · refine hc3.continuousOn.congr fun t ht => ?_
    have htge : (2 : ℝ) / 3 ≤ (t : ℝ) := ht
    dsimp only [path1Vec]
    split_ifs with h1 h2
    · linarith
    · have ht23 : (t : ℝ) = 2 / 3 := le_antisymm h2 htge
      fin_cases i <;> simp [ht23] <;> norm_num
    · rfl

noncomputable def γ1 : C(I, ESpace) :=
  ⟨fun t => ⟨(path1Vec t, ![1, 0, -1]), path1_mem_E t⟩,
    (continuous_path1Vec.prodMk continuous_const).subtype_mk _⟩

lemma γ1_zero : γ1 0 = eBase := by
  apply Subtype.ext; apply Prod.ext
  · ext i; fin_cases i <;> simp [γ1, path1Vec, eBase]
  · rfl

lemma γ1_one : γ1 1 = actE g02 eBase := by
  apply Subtype.ext
  rw [actE_g02_eBase]
  apply Prod.ext
  · ext i; fin_cases i <;> (simp [γ1, path1Vec]; try norm_num; try rfl)
  · rfl

/-- Path 2 in `ESpace`: rational parametrization along `x + z = 0` with `k(t) = (1 - 2t) + 2t(1 - t) i`. -/
noncomputable def kParam (t : I) : ℂ :=
  ((1 - 2 * (t : ℝ) : ℝ) : ℂ) + ((2 * (t : ℝ) * (1 - (t : ℝ)) : ℝ) : ℂ) * Complex.I

lemma one_add_kParam_sq_ne_zero (t : I) : 1 + (kParam t) ^ 2 ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  have hRe : (kParam t).re = 1 - 2 * (t : ℝ) := by simp [kParam]
  have hIm : (kParam t).im = 2 * (t : ℝ) * (1 - (t : ℝ)) := by simp [kParam]
  simp only [sq, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.zero_re, hRe, hIm] at hre
  have h1 : 2 * (t : ℝ) * (1 - (t : ℝ)) ≤ 1 / 2 := by nlinarith [sq_nonneg ((t : ℝ) - 1 / 2)]
  have h2 : 0 ≤ 2 * (t : ℝ) * (1 - (t : ℝ)) := by nlinarith [t.2.1, t.2.2]
  nlinarith [sq_nonneg (1 - 2 * (t : ℝ))]

lemma kParam_quad_ne_zero (t : I) :
    (kParam t) ^ 2 + 6 * kParam t + 1 ≠ 0 ∧ (kParam t) ^ 2 - 6 * kParam t + 1 ≠ 0 := by
  have hIm : (kParam t).im = 2 * (t : ℝ) * (1 - (t : ℝ)) := by simp [kParam]
  have hRe : (kParam t).re = 1 - 2 * (t : ℝ) := by simp [kParam]
  constructor
  · intro h0
    have him := congrArg Complex.im h0
    simp only [sq, Complex.add_im, Complex.mul_im, Complex.one_im, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, add_zero, Complex.zero_im, hIm, hRe] at him
    have hfac : 2 * ((t : ℝ) * (1 - (t : ℝ))) * (2 * (4 - 2 * (t : ℝ))) = 0 := by linarith
    have hpos : 2 * (4 - 2 * (t : ℝ)) ≠ 0 := by linarith [t.2.2]
    have hmul0 : (t : ℝ) * (1 - (t : ℝ)) = 0 := by
      have h1 := (mul_eq_zero.mp hfac).resolve_right hpos
      exact (mul_eq_zero.mp h1).resolve_left (by norm_num)
    rcases mul_eq_zero.mp hmul0 with ht0 | ht1
    · have hk : kParam t = 1 := by simp [kParam, ht0]
      rw [hk] at h0; norm_num at h0
    · have ht1' : (t : ℝ) = 1 := by linarith
      have hk : kParam t = -1 := by simp [kParam, ht1']; norm_num
      rw [hk] at h0; norm_num at h0
  · intro h0
    have him := congrArg Complex.im h0
    simp only [sq, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.one_im, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, add_zero, Complex.zero_im, hIm, hRe] at him
    have hfac : 2 * ((t : ℝ) * (1 - (t : ℝ))) * (2 * (-2 - 2 * (t : ℝ))) = 0 := by linarith
    have hneg : 2 * (-2 - 2 * (t : ℝ)) ≠ 0 := by linarith [t.2.1]
    have hmul0 : (t : ℝ) * (1 - (t : ℝ)) = 0 := by
      have h1 := (mul_eq_zero.mp hfac).resolve_right hneg
      exact (mul_eq_zero.mp h1).resolve_left (by norm_num)
    rcases mul_eq_zero.mp hmul0 with ht0 | ht1
    · have hk : kParam t = 1 := by simp [kParam, ht0]
      rw [hk] at h0; norm_num at h0
    · have ht1' : (t : ℝ) = 1 := by linarith
      have hk : kParam t = -1 := by simp [kParam, ht1']; norm_num
      rw [hk] at h0; norm_num at h0

noncomputable def path2Pair (t : I) : (Fin 3 → ℂ) × (Fin 3 → ℂ) :=
  let k := kParam t
  let vx := (1 - k ^ 2) / (4 * (1 + k ^ 2))
  let vy := 2 * k / (1 + k ^ 2)
  (![vx, vy, -vx], ![(vy + 1) / 2, (vy - 1) / 2, -vy])

lemma path2_mem_E (t : I) : path2Pair t ∈ ESet := by
  have hd : 1 + (kParam t) ^ 2 ≠ 0 := one_add_kParam_sq_ne_zero t
  obtain ⟨hq1, hq2⟩ := kParam_quad_ne_zero t
  dsimp only [path2Pair, ESet, Set.mem_setOf_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp; ring
  · simp; ring
  · simp [f2Val]; field_simp [hd]; ring
  · simp; field_simp [hd]; ring
  · intro i j hij
    let vy := 2 * kParam t / (1 + kParam t ^ 2)
    change (![(vy + 1) / 2, (vy - 1) / 2, -vy] : Fin 3 → ℂ) i =
      (![(vy + 1) / 2, (vy - 1) / 2, -vy] : Fin 3 → ℂ) j at hij
    have h01 : (vy + 1) / 2 - (vy - 1) / 2 = 1 := by ring
    have h02 : (vy + 1) / 2 - (-vy) =
        (kParam t ^ 2 + 6 * kParam t + 1) / (2 * (1 + kParam t ^ 2)) := by
      dsimp only [vy]; field_simp [hd]; ring
    have h12 : (vy - 1) / 2 - (-vy) =
        -(kParam t ^ 2 - 6 * kParam t + 1) / (2 * (1 + kParam t ^ 2)) := by
      dsimp only [vy]; field_simp [hd]; ring
    fin_cases i <;> fin_cases j <;> try rfl
    · exfalso
      have h : (vy + 1) / 2 = (vy - 1) / 2 := hij
      have : (1 : ℂ) = 0 := by linear_combination -h01 + h
      norm_num at this
    · exfalso
      have h : (vy + 1) / 2 = -vy := hij
      have : (kParam t ^ 2 + 6 * kParam t + 1) / (2 * (1 + kParam t ^ 2)) = 0 := by
        linear_combination -h02 + h
      exact absurd (div_eq_zero_iff.mp this |>.resolve_right (mul_ne_zero (by norm_num) hd)) hq1
    · exfalso
      have h : (vy - 1) / 2 = (vy + 1) / 2 := hij
      have : (1 : ℂ) = 0 := by linear_combination -h01 - h
      norm_num at this
    · exfalso
      have h : (vy - 1) / 2 = -vy := hij
      have : -(kParam t ^ 2 - 6 * kParam t + 1) / (2 * (1 + kParam t ^ 2)) = 0 := by
        linear_combination -h12 + h
      exact absurd (neg_eq_zero.mp (div_eq_zero_iff.mp this |>.resolve_right (mul_ne_zero (by norm_num) hd))) hq2
    · exfalso
      have h : -vy = (vy + 1) / 2 := hij
      have : (kParam t ^ 2 + 6 * kParam t + 1) / (2 * (1 + kParam t ^ 2)) = 0 := by
        linear_combination -h02 - h
      exact absurd (div_eq_zero_iff.mp this |>.resolve_right (mul_ne_zero (by norm_num) hd)) hq1
    · exfalso
      have h : -vy = (vy - 1) / 2 := hij
      have : -(kParam t ^ 2 - 6 * kParam t + 1) / (2 * (1 + kParam t ^ 2)) = 0 := by
        linear_combination -h12 - h
      exact absurd (neg_eq_zero.mp (div_eq_zero_iff.mp this |>.resolve_right (mul_ne_zero (by norm_num) hd))) hq2

lemma continuous_path2Pair : Continuous path2Pair := by
  have hk : Continuous kParam := by unfold kParam; fun_prop
  have hden : Continuous (fun t : I => 1 + (kParam t) ^ 2) := by fun_prop
  have hvx : Continuous (fun t : I => (1 - (kParam t) ^ 2) / (4 * (1 + (kParam t) ^ 2))) :=
    (continuous_const.sub (hk.pow 2)).div (continuous_const.mul hden)
      fun t => mul_ne_zero (by norm_num) (one_add_kParam_sq_ne_zero t)
  have hvy : Continuous (fun t : I => 2 * kParam t / (1 + (kParam t) ^ 2)) :=
    (continuous_const.mul hk).div hden one_add_kParam_sq_ne_zero
  refine Continuous.prodMk ?_ ?_
  · rw [continuous_pi_iff]; intro i; fin_cases i
    · exact hvx
    · exact hvy
    · exact hvx.neg
  · rw [continuous_pi_iff]; intro i; fin_cases i
    · exact (hvy.add continuous_const).div_const 2
    · exact (hvy.sub continuous_const).div_const 2
    · exact hvy.neg

noncomputable def γ2 : C(I, ESpace) :=
  ⟨fun t => ⟨path2Pair t, path2_mem_E t⟩, continuous_path2Pair.subtype_mk _⟩

lemma γ2_zero : γ2 0 = eBase := by
  apply Subtype.ext; apply Prod.ext
  · ext i; fin_cases i <;> simp [γ2, path2Pair, kParam, eBase] <;> norm_num
  · ext i; fin_cases i <;> simp [γ2, path2Pair, kParam, eBase] <;> norm_num

lemma γ2_one : γ2 1 = actE g01 eBase := by
  apply Subtype.ext
  rw [actE_g01_eBase]
  apply Prod.ext
  · ext i; fin_cases i <;> simp [γ2, path2Pair, kParam] <;> norm_num
  · ext i; fin_cases i <;> simp [γ2, path2Pair, kParam] <;> norm_num

/-- Concatenate two continuous maps `I → ESpace` that agree at the junction. -/
noncomputable def concatLift (a b : C(I, ESpace)) (hab : a 1 = b 0) : C(I, ESpace) :=
  ⟨(Path.mk (x := a 0) (y := a 1) a rfl rfl).trans
      (Path.mk (x := a 1) (y := b 1) b hab.symm rfl),
    ((Path.mk (x := a 0) (y := a 1) a rfl rfl).trans
      (Path.mk (x := a 1) (y := b 1) b hab.symm rfl)).continuous⟩

lemma not_commutative_pi1 :
    ¬ IsMulCommutative (FundamentalGroup UCompl xBase) := by
  intro hcomm
  let α : Path xBase xBase :=
    ⟨⟨fun t => projE (γ1 t), continuous_projE.comp γ1.continuous⟩,
      by simp [xBase, γ1_zero],
      by simp [xBase, γ1_one, projE_actE]⟩
  let β : Path xBase xBase :=
    ⟨⟨fun t => projE (γ2 t), continuous_projE.comp γ2.continuous⟩,
      by simp [xBase, γ2_zero],
      by simp [xBase, γ2_one, projE_actE]⟩
  let a : FundamentalGroup UCompl xBase := ⟦α⟧
  let b : FundamentalGroup UCompl xBase := ⟦β⟧
  have hab : a * b = b * a := hcomm.is_comm.comm a b
  have hhom : Path.Homotopic (α.trans β) (β.trans α) := (Quotient.exact hab).symm
  obtain ⟨H⟩ := hhom
  let γ2' : C(I, ESpace) := ⟨fun t => actE g02 (γ2 t), (continuous_actE g02).comp γ2.continuous⟩
  let γ1' : C(I, ESpace) := ⟨fun t => actE g01 (γ1 t), (continuous_actE g01).comp γ1.continuous⟩
  have h12_junc : γ1 1 = γ2' 0 := by simp [γ1_one, γ2', γ2_zero]
  have h21_junc : γ2 1 = γ1' 0 := by simp [γ2_one, γ1', γ1_zero]
  let γ12 : C(I, ESpace) := concatLift γ1 γ2' h12_junc
  let γ21 : C(I, ESpace) := concatLift γ2 γ1' h21_junc
  have hproj12 : ∀ t : I, projE (γ12 t) = (α.trans β) t := by
    intro t
    change projE ((Path.trans _ _) t) = (α.trans β) t
    simp only [Path.trans_apply]
    split_ifs
    · rfl
    · exact projE_actE g02 _
  have hproj21 : ∀ t : I, projE (γ21 t) = (β.trans α) t := by
    intro t
    change projE ((Path.trans _ _) t) = (β.trans α) t
    simp only [Path.trans_apply]
    split_ifs
    · rfl
    · exact projE_actE g01 _
  have hend := lift_endpoint_eq_of_homotopy H (e₀ := eBase) rfl
    (γp := γ12) (by simp [γ12, concatLift, γ1_zero]) hproj12
    (γq := γ21) (by simp [γ21, concatLift, γ2_zero]) hproj21
  have h12_end : γ12 1 = actE (g02 * g01) eBase := by
    change (Path.trans _ _) 1 = _
    rw [Path.target]
    simp [γ2', γ2_one, actE_mul]
  have h21_end : γ21 1 = actE (g01 * g02) eBase := by
    change (Path.trans _ _) 1 = _
    rw [Path.target]
    simp [γ1', γ1_one, actE_mul]
  rw [h12_end, h21_end] at hend
  have hperm : g02 * g01 = g01 * g02 := actE_free hend
  have h0 := congrArg (fun perm : S3 => perm 0) hperm
  simp [g02, g01] at h0
  exact absurd h0 (by decide)

theorem solution_proof : type_of% @OMA.S_mo_431114.main :=
  ⟨F, irreducible_F, F_isHomogeneous_totalDegree, hasSmoothBranches_all, ⟨xBase, not_commutative_pi1⟩⟩

end OMA.P_mo_431114

theorem OMA.solution : type_of% @OMA.S_mo_431114.main :=
  OMA.P_mo_431114.solution_proof
