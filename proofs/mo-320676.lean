import OMAStatements.S_mo_320676
import Mathlib

-- Problem: Isogeny to a semi-simple group
-- Upstream: formal-conjectures statements/mo-320676.lean:0 (declaration OMA.S_mo_320676.main)

open OMA.S_mo_320676
open scoped BigOperators Matrix

namespace OMA320

lemma sum_eq {n : Nat} (f : Fin n → Int) : finSumInt f = ∑ i, f i := by
  induction n with
  | zero => simp [finSumInt]
  | succ n ih => rw [finSumInt, Fin.sum_univ_castSucc, ih]

lemma dot_eq {n : Nat} (w v : Fin n → Int) : dot w v = ∑ i, w i * v i := sum_eq _

lemma comb_eq {n r : Nat} (a : Fin r → Fin n → Int) (c : Fin r → Int) :
    linComb a c = (Matrix.of a)ᵀ *ᵥ c := by
  funext i
  simp only [linComb, sum_eq, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply, mul_comm]

lemma pair_comb {n r : Nat} (a : Fin r → Fin n → Int) (c : Fin r → Int) (v : Fin n → Int) :
    dot (linComb a c) v = dot c (fun i => dot (a i) v) := by
  simp only [dot_eq, linComb, sum_eq, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

lemma dot_basis {n : Nat} (i : Fin n) (v : Fin n → Int) : dot (stdBasis i) v = v i := by
  simp [dot_eq, stdBasis, ite_mul]

lemma comb_basis {n r : Nat} (a : Fin r → Fin n → Int) (i : Fin r) : linComb a (stdBasis i) = a i := by
  funext j
  simp [linComb, sum_eq, stdBasis, ite_mul]

lemma dot_sub {n : Nat} (w x v : Fin n → Int) : dot (w - x) v = dot w v - dot x v := by
  simp only [dot_eq, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma dot_scale {n : Nat} (d : Int) (w v : Fin n → Int) : dot (d • w) v = d * dot w v := by
  simpa only [dot_eq, Pi.smul_apply, smul_eq_mul, mul_assoc] using
    (Finset.mul_sum (s := Finset.univ) (f := fun i => w i * v i) d).symm

abbrev A {n r : Nat} (D : SplitRootDatum n r) : Matrix (Fin n) (Fin r) Int := (Matrix.of D.root)ᵀ
abbrev B {n r : Nat} (D : SplitRootDatum n r) : Matrix (Fin r) (Fin n) Int := Matrix.of D.coroot
abbrev J {n r : Nat} (D : SplitRootDatum n r) : Matrix (Fin r) (Fin r) Int := (Matrix.of D.adj)ᵀ

lemma AB_left {n r : Nat} (D : SplitRootDatum n r) : J D * (B D * A D) = D.detC • (1 : Matrix (Fin r) (Fin r) Int) := by
  ext i j
  simpa [Matrix.mul_apply, Matrix.one_apply, dot_eq, sum_eq, mul_comm, eq_comm] using D.cartan_mul_adj j i

lemma AB_right {n r : Nat} (D : SplitRootDatum n r) : (B D * A D) * J D = D.detC • (1 : Matrix (Fin r) (Fin r) Int) := by
  ext i j
  simpa [Matrix.mul_apply, Matrix.one_apply, dot_eq, sum_eq, mul_comm, eq_comm] using D.adj_mul_cartan j i

lemma AB_dual_left {n r : Nat} (D : SplitRootDatum n r) :
    (J D)ᵀ * ((A D)ᵀ * (B D)ᵀ) = D.detC • (1 : Matrix (Fin r) (Fin r) Int) := by
  simpa only [Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_one] using
    congrArg Matrix.transpose (AB_right D)

lemma AB_dual_right {n r : Nat} (D : SplitRootDatum n r) :
    ((A D)ᵀ * (B D)ᵀ) * (J D)ᵀ = D.detC • (1 : Matrix (Fin r) (Fin r) Int) := by
  simpa only [Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_one] using
    congrArg Matrix.transpose (AB_left D)

lemma cancel_scalar {r : Nat} {d : Int} (hd : d ≠ 0) {x y : Fin r → Int} (h : d • x = d • y) : x = y := by
  funext i
  have hi : d * x i = d * y i := congrFun h i
  exact mul_left_cancel₀ hd hi

lemma decomp_inj {n r : Nat} (P : Matrix (Fin n) (Fin r) Int) (Q : Matrix (Fin r) (Fin n) Int)
    (K : Matrix (Fin r) (Fin r) Int) (d : Int) (hd : d ≠ 0) (hK : K * (Q * P) = d • 1)
    {c1 c2 : Fin r → Int} {v1 v2 : Fin n → Int} (hv1 : Q *ᵥ v1 = 0) (hv2 : Q *ᵥ v2 = 0)
    (h : P *ᵥ c1 + v1 = P *ᵥ c2 + v2) : c1 = c2 ∧ v1 = v2 := by
  have hh := congrArg (fun x => K *ᵥ (Q *ᵥ x)) h
  simp only [Matrix.mulVec_add, hv1, hv2, add_zero, Matrix.mulVec_mulVec, hK, Matrix.smul_mulVec, Matrix.one_mulVec] at hh
  have hc := cancel_scalar hd hh
  exact ⟨hc, add_left_cancel (hc ▸ h)⟩

lemma proj_kernel {n r : Nat} (P : Matrix (Fin n) (Fin r) Int) (Q : Matrix (Fin r) (Fin n) Int)
    (K : Matrix (Fin r) (Fin r) Int) (d : Int) (hK : (Q * P) * K = d • 1) (w : Fin n → Int) :
    Q *ᵥ (d • w - P *ᵥ (K *ᵥ (Q *ᵥ w))) = 0 := by
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hK,
    Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]

lemma proj_vanish {n r : Nat} (P : Matrix (Fin n) (Fin r) Int) (Q : Matrix (Fin r) (Fin n) Int)
    (K : Matrix (Fin r) (Fin r) Int) (d : Int) (hK : K * (Q * P) = d • 1) (c : Fin r → Int) :
    d • (P *ᵥ c) - P *ᵥ (K *ᵥ (Q *ᵥ (P *ᵥ c))) = 0 := by
  rw [Matrix.mulVec_mulVec c Q P, Matrix.mulVec_mulVec c K (Q * P), hK,
    Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul, sub_self]

lemma decomp_abs {n r : Nat} (P : Matrix (Fin n) (Fin r) Int) (Q : Matrix (Fin r) (Fin n) Int)
    (K : Matrix (Fin r) (Fin r) Int) (d : Int) (hK : (Q * P) * K = d • 1) (w : Fin n → Int) :
    ∃ c v, Q *ᵥ v = 0 ∧ (d.natAbs : Int) • w = P *ᵥ c + v := by
  let c := K *ᵥ (Q *ᵥ w)
  let v := d • w - P *ᵥ c
  have hv : Q *ᵥ v = 0 := proj_kernel P Q K d hK w
  have hv' : P *ᵥ c + v = d • w := by dsimp only [v]; abel
  rcases le_total 0 d with hp | hp
  · exact ⟨c, v, hv, by simpa [Int.natAbs_of_nonneg hp] using hv'.symm⟩
  · refine ⟨-c, -v, by simp [Matrix.mulVec_neg, hv], ?_⟩
    rw [Matrix.mulVec_neg, ← neg_add, hv', ← neg_smul, Int.ofNat_natAbs_of_nonpos hp]

lemma ab_iff {n r : Nat} (D : SplitRootDatum n r) (v : Fin n → Int) : InAbChar D v ↔ B D *ᵥ v = 0 := by
  simp only [InAbChar, funext_iff, Pi.zero_apply, Matrix.mulVec, Matrix.of_apply, dotProduct, dot_eq, mul_comm]

lemma center_iff {n r : Nat} (D : SplitRootDatum n r) (v : Fin n → Int) : InCenterCochar D v ↔ (A D)ᵀ *ᵥ v = 0 := by
  simp only [InCenterCochar, funext_iff, Pi.zero_apply, Matrix.mulVec, Matrix.transpose_apply, Matrix.of_apply, dotProduct, dot_eq]

lemma char_eq {n r : Nat} (D : SplitRootDatum n r) (c : Fin r → Int) (v : Fin n → Int) :
    isogenyCharMap D c v = A D *ᵥ c + v := by
  change linComb D.root c + v = _
  rw [comb_eq]

lemma cochar_eq {n r : Nat} (D : SplitRootDatum n r) (c : Fin r → Int) (v : Fin n → Int) :
    dualIsogenyCocharMap D c v = (B D)ᵀ *ᵥ c + v := by
  change linComb D.coroot c + v = _
  rw [comb_eq]

lemma proj_eq {n r : Nat} (D : SplitRootDatum n r) (w : Fin n → Int) :
    centerPowerProj D w = D.detC • w - A D *ᵥ (J D *ᵥ (B D *ᵥ w)) := by
  unfold centerPowerProj
  change (D.detC • w) - linComb D.root (fun i => finSumInt (fun j => dot w (D.coroot j) * D.adj j i)) = _
  rw [comb_eq]
  congr 2
  funext i
  simp only [sum_eq, dot_eq, Matrix.mulVec, Matrix.transpose_apply, Matrix.of_apply, dotProduct, mul_comm]

def cut (n a : Nat) (i : Fin n) : Int := if i.val < a then 1 else 0

def pref {n : Nat} (w : Fin n → Int) (a : Nat) : Int := dot w (cut n a)

lemma pref_eq {n : Nat} (w : Fin n → Int) (a : Nat) : pref w a = ∑ i, if i.val < a then w i else 0 := by
  simp [pref, dot_eq, cut, mul_ite]

lemma pref_all {n : Nat} (w : Fin n → Int) : pref w n = finSumInt w := by
  simp [pref_eq, sum_eq]

lemma pref_step {n : Nat} (w : Fin n → Int) (a : Fin n) : pref w (a.val + 1) = pref w a.val + w a := by
  have h (i : Fin n) : (if i.val < a.val + 1 then w i else 0) =
      (if i.val < a.val then w i else 0) + (if i = a then w a else 0) := by
    by_cases e : i = a
    · subst i; simp
    · have hne : i.val ≠ a.val := fun hh => e (Fin.ext hh)
      have he : i.val < a.val + 1 ↔ i.val < a.val := by omega
      simp [he, e]
  simp only [pref_eq, h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma pref_inj {n : Nat} {u v : Fin n → Int} (h : ∀ a ≤ n, pref u a = pref v a) : u = v := by
  funext i
  have h1 := h i.val (Nat.le_of_lt i.isLt)
  have h2 := h (i.val+1) i.isLt
  rw [pref_step, pref_step, h1] at h2
  exact add_left_cancel h2

lemma root_basis {n : Nat} (i : Fin (n-1)) :
    glnRoot n i = stdBasis (⟨i.val, by have := i.isLt; omega⟩ : Fin n) -
      stdBasis (⟨i.val+1, by have := i.isLt; omega⟩ : Fin n) := by
  funext j
  simp only [glnRoot, stdBasis, Pi.sub_apply, Fin.ext_iff]
  by_cases h : j.val = i.val
  · simp [h]
  · by_cases h' : j.val = i.val+1 <;> simp [h, h']

lemma root_cut {n a : Nat} (i : Fin (n-1)) : dot (glnRoot n i) (cut n a) = if i.val+1 = a then 1 else 0 := by
  rw [root_basis, dot_sub, dot_basis, dot_basis]
  simp only [cut]
  split_ifs <;> omega

lemma pref_comb {n : Nat} (c : Fin (n-1) → Int) (a : Nat) :
    pref (linComb (glnRoot n) c) a = if h : 0 < a ∧ a < n then c ⟨a-1, by omega⟩ else 0 := by
  have hc : (fun i => dot (glnRoot n i) (cut n a)) = (fun i => if i.val+1 = a then 1 else 0) :=
    funext fun i => root_cut i
  rw [pref, pair_comb, hc, dot_eq]
  simp only [mul_ite, mul_one, mul_zero]
  split
  · rename_i h
    let i : Fin (n-1) := ⟨a-1, by omega⟩
    have he (j : Fin (n-1)) : j.val+1 = a ↔ j = i := by
      rw [Fin.ext_iff]
      change j.val + 1 = a ↔ j.val = a - 1
      omega
    simp [he, i]
  · rename_i h
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := i.isLt
    have hn : ¬ i.val+1 = a := by omega
    simp [hn]

lemma gln_comb_inj {n : Nat} {c1 c2 : Fin (n-1) → Int}
    (h : linComb (glnRoot n) c1 = linComb (glnRoot n) c2) : c1 = c2 := by
  funext i
  have hi := i.isLt
  have hp : 0 < i.val+1 ∧ i.val+1 < n := by omega
  have hh := congrArg (fun w => pref w (i.val+1)) h
  simpa [pref_comb, hp] using hh

lemma gln_comb_zero {n : Nat} (w : Fin n → Int) :
    (∃ c, w = linComb (glnRoot n) c) ↔ finSumInt w = 0 := by
  constructor
  · rintro ⟨c, rfl⟩
    rw [← pref_all, pref_comb]
    simp
  · intro hw
    refine ⟨fun i => pref w (i.val+1), pref_inj ?_⟩
    intro a ha
    rw [pref_comb]
    split
    · rename_i h
      simp only
      congr 1
      omega
    · rename_i h
      have he : a = 0 ∨ a = n := by omega
      rcases he with rfl | rfl
      · simp [pref_eq]
      · rwa [pref_all]

lemma gln_map {n : Nat} (c : Fin (n-1) → Int) (m : Int) :
    glnIsogenyCharMap n c m = linComb (glnRoot n) c + fun _ => m := by
  funext i
  simp [glnIsogenyCharMap, vecAdd, vecScale, glnDet]

lemma sum_gln_add {n : Nat} (w : Fin n → Int) (m : Int) :
    finSumInt (w + fun _ => m) = finSumInt w + (n : Int) * m := by
  simp [sum_eq, Finset.sum_add_distrib]

lemma sum_gln_map {n : Nat} (c : Fin (n-1) → Int) (m : Int) :
    finSumInt (glnIsogenyCharMap n c m) = (n : Int) * m := by
  rw [gln_map, sum_gln_add, (gln_comb_zero _).mp ⟨c, rfl⟩, zero_add]

lemma gln_range {n : Nat} (w : Fin n → Int) :
    (∃ c m, w = glnIsogenyCharMap n c m) ↔ ∃ q : Int, finSumInt w = (n : Int) * q := by
  constructor
  · rintro ⟨c, m, rfl⟩
    exact ⟨m, sum_gln_map c m⟩
  · rintro ⟨q, hq⟩
    have h : finSumInt (w + fun _ => -q) = 0 := by rw [sum_gln_add, hq, mul_neg, add_neg_cancel]
    obtain ⟨c, hc⟩ := (gln_comb_zero _).mpr h
    refine ⟨c, q, ?_⟩
    rw [gln_map, ← hc]
    funext i
    change w i = w i + -q + q
    omega

end OMA320

open OMA320

theorem OMA.solution : type_of% @OMA.S_mo_320676.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n r D
    refine ⟨?_, ⟨Int.natAbs_pos.mpr D.detC_ne_zero, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [ab_iff, char_eq]
      intro c1 c2 v1 v2 h1 h2 h
      exact decomp_inj (A D) (B D) (J D) D.detC D.detC_ne_zero (AB_left D) h1 h2 h
    · intro w
      simp only [ab_iff, char_eq]
      exact decomp_abs (A D) (B D) (J D) D.detC (AB_right D) w
    · intro i
      change linComb D.root (stdBasis i) + 0 = D.root i
      rw [add_zero, comb_basis]
    · intro j
      rfl
    · intro i j
      rw [dot_basis]
      rfl
    · intro i
      rw [dot_basis]
      exact D.pairing_diag i
    · intro c v
      change dot (linComb D.root c + 0) v = _
      rw [add_zero, pair_comb]
      rfl
  · intro n r D
    simp only [center_iff, cochar_eq]
    constructor
    · intro c1 c2 v1 v2 h1 h2 h
      exact decomp_inj ((B D)ᵀ) ((A D)ᵀ) ((J D)ᵀ) D.detC D.detC_ne_zero (AB_dual_left D) h1 h2 h
    · intro v
      exact decomp_abs ((B D)ᵀ) ((A D)ᵀ) ((J D)ᵀ) D.detC (AB_dual_right D) v
  · intro n r D
    refine ⟨?_, ?_, ?_⟩
    · intro w
      rw [ab_iff, proj_eq]
      exact proj_kernel (A D) (B D) (J D) D.detC (AB_right D) w
    · intro c
      rw [proj_eq, comb_eq]
      exact proj_vanish (A D) (B D) (J D) D.detC (AB_left D) c
    · intro w v hv
      have he : (fun i => dot (D.root i) v) = 0 := funext hv
      unfold centerPowerProj
      change dot (D.detC • w - linComb D.root _) v = _
      rw [dot_sub, dot_scale, pair_comb, he]
      simp [dot_eq]
  · intro n hn
    refine ⟨?_, gln_range, ?_, ?_, ?_⟩
    · intro c1 c2 m1 m2 h
      have hh := congrArg finSumInt h
      rw [sum_gln_map, sum_gln_map] at hh
      have hm : m1 = m2 := mul_left_cancel₀ (by exact_mod_cast (show n ≠ 0 by omega)) hh
      subst m2
      rw [gln_map, gln_map] at h
      exact ⟨gln_comb_inj (add_right_cancel h), rfl⟩
    · intro w
      apply (gln_range _).mpr
      refine ⟨finSumInt w, ?_⟩
      simp [sum_eq, vecScale, Finset.mul_sum]
    · intro h
      obtain ⟨q, hq⟩ := (gln_range _).mp h
      have hq' : (1 : Int) = (n : Int) * q := by
        simpa [sum_eq, stdBasis] using hq
      have hd : n ∣ 1 := ⟨q.natAbs, by simpa [Int.natAbs_mul] using congrArg Int.natAbs hq'⟩
      have := Nat.dvd_one.mp hd
      omega
    · simp [dot_eq, glnDet]