import OMAStatements.S_mo_457722
import Mathlib

open OMA.S_mo_457722 MeasureTheory
open scoped BigOperators
namespace OMA

instance : IsProbabilityMeasure haar := ⟨by unfold haar; exact Measure.haarMeasure_self⟩
instance : haar.IsMulLeftInvariant := by unfold haar; infer_instance
instance : haar.IsHaarMeasure := by unfold haar; infer_instance
instance : haar.IsMulRightInvariant := by
  constructor
  intro g
  let ν := haar.map (fun q : K => q * g)
  have hm : Measurable (fun q : K => q * g) := measurable_id.mul_const g
  have hν : ν Set.univ = 1 := by simp [ν, Measure.map_apply hm MeasurableSet.univ]
  letI : IsProbabilityMeasure ν := ⟨hν⟩
  letI : ν.IsMulLeftInvariant := isMulLeftInvariant_map_mul_right g
  have h := Measure.isMulInvariant_eq_smul_of_compactSpace ν haar
  have hs : (↑(ν.haarScalarFactor haar) : ENNReal) = 1 := by
    have hh := (congrArg (fun m : Measure K => m Set.univ) h).symm
    simp only [hν, Measure.smul_apply, MeasureTheory.measure_univ] at hh
    change (↑(ν.haarScalarFactor haar) : ENNReal) * 1 = 1 at hh
    simpa only [mul_one] using hh
  change ν = haar
  rw [h]
  change (↑(ν.haarScalarFactor haar) : ENNReal) • haar = haar
  rw [hs, one_smul]

lemma oma_unit (p : Quaternion ℝ) (h : p.re*p.re+p.imI*p.imI+p.imJ*p.imJ+p.imK*p.imK = 1) : p ∈ K := by
  have hn : Quaternion.normSq p = 1 := by simpa [Quaternion.normSq_def', pow_two] using h
  exact Unitary.mem_iff.mpr ⟨by rw [Quaternion.star_mul_self, hn]; rfl,
    by rw [Quaternion.self_mul_star, hn]; rfl⟩

lemma oma_contA : Continuous α := by
  convert Complex.equivRealProdCLM.symm.continuous.comp
    ((Quaternion.continuous_re.comp continuous_subtype_val).prodMk
      (Quaternion.continuous_imI.comp continuous_subtype_val)) using 1
  funext q
  apply Complex.ext <;> simp [α]
lemma oma_contB : Continuous β := by
  convert Complex.equivRealProdCLM.symm.continuous.comp
    ((Quaternion.continuous_imJ.comp continuous_subtype_val).prodMk
      (Quaternion.continuous_imK.comp continuous_subtype_val)) using 1
  funext q
  apply Complex.ext <;> simp [β]

lemma oma_mulA (p q : K) : α (p*q) = α p * α q - β p * star (β q) := by
  apply Complex.ext <;>
    simp [α, β, Quaternion.re_mul, Quaternion.imI_mul, Complex.mul_re, Complex.mul_im] <;> ring
lemma oma_mulB (p q : K) : β (p*q) = α p * β q + β p * star (α q) := by
  apply Complex.ext <;>
    simp [α, β, Quaternion.imJ_mul, Quaternion.imK_mul, Complex.mul_re, Complex.mul_im] <;> ring
lemma oma_mass (q : K) : α q * star (α q) + β q * star (β q) = 1 := by
  have h : Quaternion.normSq (q : Quaternion ℝ) = 1 :=
    congrArg (fun z : Quaternion ℝ => z.re) (Unitary.mem_iff.mp q.property).2
  rw [Quaternion.normSq_def'] at h
  apply Complex.ext
  · simpa [α, β, Complex.mul_re, pow_two, add_assoc] using h
  · simp [α, β, Complex.mul_im]; ring

lemma oma_phase (a b : ℕ) (h : a ≠ b) : ∃ u : ℂ, u * star u = 1 ∧ u^a * (star u)^b = -1 := by
  have hn : (a : ℂ) - b ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
  let t : ℝ := Real.pi / ((a : ℝ) - b)
  let z : ℂ := (t : ℂ) * Complex.I
  have hz : star z = -z := by simp [z]
  have hu : star (Complex.exp z) = Complex.exp (-z) := by
    change starRingEnd ℂ (Complex.exp z) = _
    rw [← Complex.exp_conj]
    exact congrArg Complex.exp hz
  refine ⟨Complex.exp z, ?_, ?_⟩
  · rw [hu, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  · rw [hu, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    convert Complex.exp_pi_mul_I using 2
    dsimp [z, t]
    push_cast
    field_simp
    ring

noncomputable def oma_torus (u : ℂ) (h : u * star u = 1) : K :=
  ⟨⟨u.re,u.im,0,0⟩, oma_unit _ (by
    simpa [Complex.mul_re] using congrArg Complex.re h)⟩

lemma oma_zero (a b c d : ℕ) (h : ¬ (a = b ∧ c = d)) :
    (∫ q, α q ^ a * star (α q) ^ b * β q ^ c * star (β q) ^ d ∂haar) = 0 := by
  let f : K → ℂ := fun q => α q ^ a * star (α q) ^ b * β q ^ c * star (β q) ^ d
  change (∫ q, f q ∂haar) = 0
  have hz : ∀ (g : K → K), (∫ q, f (g q) ∂haar) = (∫ q, f q ∂haar) →
      (∀ q, f (g q) = - f q) → (∫ q, f q ∂haar) = 0 := by
    intro g hg hn
    have hh : (fun q => f (g q)) = fun q => - f q := funext hn
    rw [hh, integral_neg] at hg
    linear_combination -(1/2 : ℂ) * hg
  by_cases hab : a+c = b+d
  · have hab' : a+d ≠ b+c := by
      intro hh
      apply h
      constructor <;> omega
    obtain ⟨u, hu, huv⟩ := oma_phase (a+d) (b+c) hab'
    let g := oma_torus u hu
    have hA : α g = u := by apply Complex.ext <;> rfl
    have hB : β g = 0 := rfl
    apply hz (fun q => q*g) (integral_mul_right_eq_self f g)
    intro q
    simp only [f, oma_mulA, oma_mulB, hA, hB, star_zero, mul_zero, sub_zero, zero_add,
      star_mul, star_star, mul_pow]
    rw [pow_add, pow_add] at huv
    linear_combination (α q ^ a * star (α q) ^ b * β q ^ c * star (β q) ^ d) * huv
  · obtain ⟨u, hu, huv⟩ := oma_phase (a+c) (b+d) hab
    let g := oma_torus u hu
    have hA : α g = u := by apply Complex.ext <;> rfl
    have hB : β g = 0 := rfl
    apply hz (fun q => g*q) (integral_mul_left_eq_self f g)
    intro q
    simp only [f, oma_mulA, oma_mulB, hA, hB, sub_zero, zero_mul, add_zero, star_mul, mul_pow]
    rw [pow_add, pow_add] at huv
    linear_combination (α q ^ a * star (α q) ^ b * β q ^ c * star (β q) ^ d) * huv

lemma oma_int (f : K → ℂ) (hf : Continuous f) : Integrable f haar :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
lemma oma_monoCont (a b c d : ℕ) :
    Continuous fun q => α q^a * star (α q)^b * β q^c * star (β q)^d :=
  (((oma_contA.pow _).mul (oma_contA.star.pow _)).mul (oma_contB.pow _)).mul (oma_contB.star.pow _)

noncomputable def oma_M (a b : ℕ) : ℂ := ∫ q, (α q*star (α q))^a*(β q*star (β q))^b ∂haar
lemma oma_Mcont (a b : ℕ) : Continuous fun q => (α q*star (α q))^a*(β q*star (β q))^b :=
  ((oma_contA.mul oma_contA.star).pow _).mul ((oma_contB.mul oma_contB.star).pow _)
lemma oma_Madd (a b : ℕ) : oma_M (a+1) b + oma_M a (b+1) = oma_M a b := by
  unfold oma_M
  rw [← integral_add (oma_int _ (oma_Mcont _ _)) (oma_int _ (oma_Mcont _ _))]
  apply integral_congr_ae
  filter_upwards [] with q
  simp only [pow_succ]
  linear_combination ((α q*star (α q))^a*(β q*star (β q))^b) * oma_mass q

open Polynomial

noncomputable def oma_ip (P : Polynomial C(K, ℂ)) : Polynomial ℂ :=
  ∑ n ∈ P.support, Polynomial.monomial n (∫ q, P.coeff n q ∂haar)
lemma oma_ip_coeff (P : Polynomial C(K, ℂ)) (n : ℕ) :
    (oma_ip P).coeff n = ∫ q, P.coeff n q ∂haar := by
  classical
  simp only [oma_ip, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases hn : n ∈ P.support
  · rw [Finset.sum_eq_single_of_mem n hn] <;> aesop
  · rw [Polynomial.notMem_support_iff.mp hn]
    simp only [ContinuousMap.zero_apply, integral_zero]
    apply Finset.sum_eq_zero
    intro i hi
    simp [show i ≠ n by aesop]

noncomputable def oma_at (q : K) : C(K, ℂ) →+* ℂ where
  toFun f := f q
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
lemma oma_ip_eval (P : Polynomial C(K, ℂ)) (t : ℂ) :
    (oma_ip P).eval t = ∫ q, P.eval₂ (oma_at q) t ∂haar := by
  classical
  simp only [oma_ip, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  simp_rw [Polynomial.eval₂_eq_sum, Polynomial.sum]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i hi
    exact (integral_mul_const _ _).symm
  · intro i hi
    exact oma_int _ ((P.coeff i).continuous.mul continuous_const)

noncomputable def oma_line (A B : C(K, ℂ)) : Polynomial C(K, ℂ) := C A + C B * X
lemma oma_line_eval (A B : C(K, ℂ)) (t : ℂ) (q : K) :
    (oma_line A B).eval₂ (oma_at q) t = A q + B q * t := by
  simp only [oma_line, eval₂_add, eval₂_C, eval₂_mul, eval₂_X]
  rfl

lemma oma_pow_one {R : Type*} [CommRing R] (P : Polynomial R) (n : ℕ) :
    (P^n).coeff 1 = (n : R) * (P.coeff 0)^(n-1) * P.coeff 1 := by
  have h0 (k : ℕ) : (P^k).coeff 0 = (P.coeff 0)^k := map_pow constantCoeff P k
  induction n with
  | zero => simp [Polynomial.coeff_one]
  | succ n ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [pow_succ, mul_coeff_one, ih, h0]
      simp only [Nat.succ_sub_one, Nat.cast_succ, pow_succ]
      ring

lemma oma_even_one (n : ℕ) : ((1 + (X : Polynomial ℂ)^2)^n).coeff 1 = 0 := by
  rw [oma_pow_one]
  simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]

noncomputable def oma_F (A Ac B Bc : C(K, ℂ)) (a b : ℕ) : Polynomial C(K, ℂ) :=
  oma_line A (-B)^a * oma_line Ac (-Bc)^(a+1) * oma_line B A^(b+1) * oma_line Bc Ac^b

lemma oma_F_coeff (A Ac B Bc : C(K, ℂ)) (a b : ℕ) (q : K) :
    (oma_F A Ac B Bc a b).coeff 1 q =
      -(a : ℂ) * (A q^(a-1)*Ac q^(a+1)*B q^(b+2)*Bc q^b) -
      (a+1 : ℂ) * ((A q*Ac q)^a*(B q*Bc q)^(b+1)) +
      (b+1 : ℂ) * ((A q*Ac q)^(a+1)*(B q*Bc q)^b) +
      (b : ℂ) * (A q^a*Ac q^(a+2)*B q^(b+1)*Bc q^(b-1)) := by
  have h0 (P : Polynomial C(K, ℂ)) (n : ℕ) : (P^n).coeff 0 = (P.coeff 0)^n := map_pow constantCoeff P n
  simp only [oma_F, mul_coeff_one, mul_coeff_zero, oma_pow_one, h0, oma_line]
  simp [pow_add, mul_pow, ContinuousMap.mul_apply, ContinuousMap.pow_apply, ContinuousMap.add_apply,
    ContinuousMap.neg_apply, ContinuousMap.natCast_apply]
  ring

lemma oma_F_eval (t : ℝ) (a b : ℕ) :
    let A : C(K, ℂ) := ⟨α,oma_contA⟩
    let Ac : C(K, ℂ) := ⟨fun q => star (α q), oma_contA.star⟩
    let B : C(K, ℂ) := ⟨β,oma_contB⟩
    let Bc : C(K, ℂ) := ⟨fun q => star (β q), oma_contB.star⟩
    (∫ q, (oma_F A Ac B Bc a b).eval₂ (oma_at q) (t : ℂ) ∂haar) =
    (1+(t:ℂ)^2)^(a+b+1) * (∫ q, α q^a*star (α q)^(a+1)*β q^(b+1)*star (β q)^b ∂haar) := by
  dsimp only
  let r := (Real.sqrt (1+t^2))⁻¹
  let s : ℂ := (Real.sqrt (1+t^2) : ℂ)
  have hp : 0 < 1+t^2 := by positivity
  have hs : s ≠ 0 := by
    dsimp [s]; exact_mod_cast ne_of_gt (Real.sqrt_pos.2 hp)
  have hs2 : s^2 = 1+(t:ℂ)^2 := by
    dsimp [s]
    exact_mod_cast Real.sq_sqrt hp.le
  have hr : r*r + (r*t)*(r*t) = 1 := by
    dsimp [r]
    field_simp [ne_of_gt (Real.sqrt_pos.2 hp)]
    rw [Real.sq_sqrt hp.le]
  let g : K := ⟨⟨r,0,r*t,0⟩, oma_unit _ (by simpa using hr)⟩
  have hgA : α g = s⁻¹ := by
    change (⟨r,0⟩ : ℂ) = s⁻¹
    rw [← Complex.ofReal_inv]
    rfl
  have hgB : β g = s⁻¹ * (t:ℂ) := by
    change (⟨r*t,0⟩ : ℂ) = s⁻¹ * (t:ℂ)
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]
    rfl
  have hsg : star (α g) = s⁻¹ := by simp [hgA, s]
  let f : K → ℂ := fun q => α q^a*star (α q)^(a+1)*β q^(b+1)*star (β q)^b
  have hpt (q : K) :
      (oma_F ⟨α,oma_contA⟩ ⟨fun q => star (α q),oma_contA.star⟩
        ⟨β,oma_contB⟩ ⟨fun q => star (β q),oma_contB.star⟩ a b).eval₂ (oma_at q) (t:ℂ) =
      s^(2*(a+b+1)) * f (q*g) := by
    have ha : α q - β q * (t : ℂ) = s * α (q*g) := by
      rw [oma_mulA, hgA, hgB]
      have ht : star (s⁻¹ * (t:ℂ)) = s⁻¹ * (t:ℂ) := by simp [s, mul_comm]
      rw [ht]
      calc
        _ = (s * s⁻¹) * (α q - β q * (t:ℂ)) := by rw [mul_inv_cancel₀ hs, one_mul]
        _ = _ := by ring
    have hb : β q + α q * (t : ℂ) = s * β (q*g) := by
      rw [oma_mulB, hgB, hsg]
      calc
        _ = (s * s⁻¹) * (β q + α q * (t:ℂ)) := by rw [mul_inv_cancel₀ hs, one_mul]
        _ = _ := by ring
    have hac : star (α q) - star (β q) * (t : ℂ) = s * star (α (q*g)) := by
      simpa [s, star_sub, star_mul, mul_comm] using congrArg (star : ℂ → ℂ) ha
    have hbc : star (β q) + star (α q) * (t : ℂ) = s * star (β (q*g)) := by
      simpa [s, star_add, star_mul, mul_comm] using congrArg (star : ℂ → ℂ) hb
    simp only [oma_F, eval₂_mul, eval₂_pow, oma_line_eval, ContinuousMap.neg_apply, ContinuousMap.coe_mk,
      neg_mul, ← sub_eq_add_neg, ha, hb, hac, hbc, mul_pow, f]
    rw [show 2*(a+b+1) = a+(a+1)+(b+1)+b by omega]
    simp only [pow_add]
    ring
  simp_rw [hpt, integral_const_mul, integral_mul_right_eq_self f g, pow_mul, hs2]
  rfl

lemma oma_Mrel (a b : ℕ) : ((b:ℂ)+1)*oma_M (a+1) b = ((a:ℂ)+1)*oma_M a (b+1) := by
  let A : C(K, ℂ) := ⟨α,oma_contA⟩
  let Ac : C(K, ℂ) := ⟨fun q => star (α q), oma_contA.star⟩
  let B : C(K, ℂ) := ⟨β,oma_contB⟩
  let Bc : C(K, ℂ) := ⟨fun q => star (β q), oma_contB.star⟩
  let P := oma_F A Ac B Bc a b
  let m := ∫ q, α q^a*star (α q)^(a+1)*β q^(b+1)*star (β q)^b ∂haar
  let Q : Polynomial ℂ := C m * (1+X^2)^(a+b+1)
  have heq : oma_ip P = Q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective Complex.ofReal_injective).mono
    rintro _ ⟨t, rfl⟩
    change (oma_ip P).eval (t:ℂ) = Q.eval (t:ℂ)
    rw [oma_ip_eval, oma_F_eval]
    simp [Q, m, mul_comm]
  have hq : Q.coeff 1 = 0 := by simp [Q, Polynomial.coeff_C_mul, oma_even_one]
  have hc := congrArg (fun U : Polynomial ℂ => U.coeff 1) heq
  change (oma_ip P).coeff 1 = Q.coeff 1 at hc
  rw [oma_ip_coeff, hq] at hc
  simp only [P, oma_F_coeff, A, Ac, B, Bc, ContinuousMap.coe_mk] at hc
  have h1 := (continuous_const.mul (oma_monoCont (a-1) (a+1) (b+2) b) :
    Continuous fun q => -(a:ℂ) * (α q^(a-1)*star (α q)^(a+1)*β q^(b+2)*star (β q)^b))
  have h2 := (continuous_const.mul (oma_Mcont a (b+1)) :
    Continuous fun q => (a+1:ℂ) * ((α q*star (α q))^a*(β q*star (β q))^(b+1)))
  have h3 := (continuous_const.mul (oma_Mcont (a+1) b) :
    Continuous fun q => (b+1:ℂ) * ((α q*star (α q))^(a+1)*(β q*star (β q))^b))
  have h4 := (continuous_const.mul (oma_monoCont a (a+2) (b+1) (b-1)) :
    Continuous fun q => (b:ℂ) * (α q^a*star (α q)^(a+2)*β q^(b+1)*star (β q)^(b-1)))
  rw [integral_add, integral_add, integral_sub] at hc
  · simp only [integral_const_mul, oma_zero (a-1) (a+1) (b+2) b (by omega),
      oma_zero a (a+2) (b+1) (b-1) (by omega), mul_zero, add_zero, zero_sub] at hc
    change -(((a:ℂ)+1)*oma_M a (b+1)) + ((b:ℂ)+1)*oma_M (a+1) b = 0 at hc
    linear_combination hc
  all_goals first | exact oma_int _ h1 | exact oma_int _ h2 | exact oma_int _ h3 | exact oma_int _ h4 |
    exact oma_int _ (h1.sub h2) | exact oma_int _ ((h1.sub h2).add h3)

noncomputable def oma_W (a b : ℕ) : ℂ := (a.factorial : ℂ) * b.factorial / (a+b+1).factorial
lemma oma_Wsteps (a b : ℕ) :
    oma_W (a+1) b = ((a:ℂ)+1) * oma_W a b / ((a:ℂ)+b+2) ∧
    oma_W a (b+1) = ((b:ℂ)+1) * oma_W a b / ((a:ℂ)+b+2) := by
  have h : (a+1+b+1) = (a+b+1)+1 := by omega
  have h' : a+(b+1)+1 = (a+b+1)+1 := by omega
  have hn : (↑(a+b+1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hn' : ((a:ℂ)+(b:ℂ)+2) ≠ 0 := by exact_mod_cast (show a+b+2 ≠ 0 by omega)
  have he : (a:ℂ)+b+1+1 = (a:ℂ)+b+2 := by ring
  unfold oma_W
  constructor
  · rw [h, Nat.factorial_succ (a+b+1), Nat.factorial_succ a]
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, he]
    field_simp [hn, hn']
  · rw [h', Nat.factorial_succ (a+b+1), Nat.factorial_succ b]
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, he]
    field_simp [hn, hn']

lemma oma_Mform (a b : ℕ) : oma_M a b = oma_W a b := by
  have hs (a b : ℕ) :
    oma_M (a+1) b = ((a:ℂ)+1) * oma_M a b / ((a:ℂ)+b+2) ∧
    oma_M a (b+1) = ((b:ℂ)+1) * oma_M a b / ((a:ℂ)+b+2) := by
    have hn : ((a:ℂ)+(b:ℂ)+2) ≠ 0 := by exact_mod_cast (show a+b+2 ≠ 0 by omega)
    constructor <;> apply (eq_div_iff hn).2
    · linear_combination ((a:ℂ)+1) * oma_Madd a b + oma_Mrel a b
    · linear_combination ((b:ℂ)+1) * oma_Madd a b - oma_Mrel a b
  induction a with
  | zero =>
    induction b with
    | zero => simp [oma_M, oma_W]
    | succ b ih => rw [(hs 0 b).2, (oma_Wsteps 0 b).2, ih]
  | succ a ih => rw [(hs a b).1, (oma_Wsteps a b).1, ih]

lemma oma_weight (e : Fin 4 →₀ ℕ) :
    (∫ q, α q ^ e 0 * star (α q) ^ e 1 * β q ^ e 2 * star (β q) ^ e 3 ∂haar) = weight e := by
  classical
  unfold weight
  split
  · rename_i h
    rw [← h.1, ← h.2]
    simpa only [oma_M, oma_W, mul_pow, mul_assoc] using oma_Mform (e 0) (e 2)
  · exact oma_zero _ _ _ _ ‹_›

noncomputable def oma_coords (q : K) : Fin 4 → ℂ := ![α q, star (α q), β q, star (β q)]
lemma oma_evalPhi {n : ℕ} (i j : Fin (n+1)) (q : K) :
    MvPolynomial.eval (oma_coords q) (formalPhi i j) = phi i j q := by
  unfold formalPhi phi
  rw [← Polynomial.coeff_map]
  simp [oma_coords]

lemma oma_mv (P : MvPolynomial (Fin 4) ℂ) :
    (∫ q, MvPolynomial.eval (oma_coords q) P ∂haar) =
      ∑ e ∈ P.support, P.coeff e * weight e := by
  classical
  have ev (q : K) (e : Fin 4 →₀ ℕ) :
      MvPolynomial.eval (oma_coords q) (MvPolynomial.monomial e (P.coeff e)) =
        P.coeff e * (α q ^ e 0 * star (α q) ^ e 1 * β q ^ e 2 * star (β q) ^ e 3) := by
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype]
    · simp [Fin.prod_univ_succ, oma_coords, mul_assoc]
    · simp
  conv_lhs =>
    arg 2
    ext q
    rw [P.as_sum, map_sum]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro e he
    simp_rw [ev, integral_const_mul, oma_weight]
  · intro e he
    simp_rw [ev]
    exact oma_int _ (continuous_const.mul (oma_monoCont _ _ _ _))
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_457722.main := by
  intro n₀ n₁ n₂ i₀ j₀ i₁ j₁ i₂ j₂
  simpa only [map_mul, OMA.oma_evalPhi] using
    OMA.oma_mv (formalPhi i₀ j₀ * formalPhi i₁ j₁ * formalPhi i₂ j₂)
