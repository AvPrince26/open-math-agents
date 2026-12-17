import OMAStatements.S_mo_318811
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

open MvPolynomial IntermediateField
namespace OMA

abbrev CubK := AlgebraicClosure (ZMod 2)
abbrev CubL := S_mo_318811.FunctionField CubK
abbrev CubP := MvPolynomial (Fin 3) CubK

lemma cub_char : (2 : CubK) = 0 := by
  rw [← map_ofNat (algebraMap (ZMod 2) CubK) 2, show (2 : ZMod 2) = 0 by decide, map_zero]

lemma cub_charL : (2 : CubL) = 0 := by
  rw [← map_ofNat (algebraMap CubK CubL) 2, cub_char, map_zero]

lemma cub_root : ∃ z : CubK, z ^ 2 + z + 1 = 0 := by
  let p : Polynomial CubK := Polynomial.X ^ 2 + Polynomial.X + 1
  have hd' : (Polynomial.X ^ 2 + (Polynomial.X : Polynomial CubK)).natDegree = 2 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp
  have hd : p.natDegree = 2 := by
    dsimp [p]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt, hd']
    simp [hd']
  have hp : p ≠ 0 := by intro hh; simp [hh] at hd
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root p (by rw [Polynomial.degree_eq_natDegree hp, hd]; norm_num)
  exact ⟨z, by simpa [p, Polynomial.IsRoot] using hz⟩

noncomputable def cubForm : MvPolynomial (Fin 5) CubK :=
  X 1 ^ 3 + (X 0 ^ 2 * X 2 + X 0 * X 2 ^ 2) + (X 3 ^ 2 * X 4 + X 3 * X 4 ^ 2)
noncomputable def cubAffine : MvPolynomial (Fin 4) CubK :=
  X 0 ^ 3 + (X 1 + X 1 ^ 2) + (X 2 ^ 2 * X 3 + X 2 * X 3 ^ 2)
noncomputable def cubTail : CubP := X 0 + X 0 ^ 2 + (X 1 ^ 2 * X 2 + X 1 * X 2 ^ 2)

lemma cub_form_ne : cubForm ≠ 0 := by
  intro h
  have hh := congrArg (eval (![0,1,0,0,0] : Fin 5 → CubK)) h
  simp [cubForm] at hh

lemma cub_form_hom : cubForm.IsHomogeneous 3 := by
  have hX (i : Fin 5) : (X i : MvPolynomial (Fin 5) CubK).IsHomogeneous 1 := isHomogeneous_X CubK i
  have h2 (i : Fin 5) : ((X i : MvPolynomial (Fin 5) CubK) ^ 2).IsHomogeneous 2 := (hX i).pow 2
  exact (((hX 1).pow 3).add (((h2 0).mul (hX 2)).add ((hX 0).mul (h2 2)))).add (((h2 3).mul (hX 4)).add ((hX 3).mul (h2 4)))

set_option maxHeartbeats 3000000 in
lemma cub_smooth (x : Fin 5 → CubK) (hx : x ≠ 0) :
    ∃ i : Fin 5, eval x (pderiv i cubForm) ≠ 0 := by
  by_contra! h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h3c : (3 : CubK) = 1 := by linear_combination cub_char
  simp [cubForm, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, cub_char, h3c, Fin.isValue] at h0 h1 h2 h3 h4
  exact hx (funext (fun i => by fin_cases i <;> assumption))

lemma cub_dehom : S_mo_318811.dehomogenize cubForm = cubAffine := by
  let g : MvPolynomial (Fin 5) CubK →+* MvPolynomial (Fin 4) CubK := eval₂Hom C (fun i => Fin.cases 1 X i)
  have h0 : g (X 0) = 1 := by simp [g]
  have hs (i : Fin 4) : g (X i.succ) = X i := by simp [g]
  change g (X (0 : Fin 4).succ ^ 3 +
    (X 0 ^ 2 * X (1 : Fin 4).succ + X 0 * X (1 : Fin 4).succ ^ 2) +
    (X (2 : Fin 4).succ ^ 2 * X (3 : Fin 4).succ + X (2 : Fin 4).succ * X (3 : Fin 4).succ ^ 2)) = cubAffine
  simp only [map_add, map_mul, map_pow, h0, hs, one_pow, one_mul, cubAffine]

lemma cub_tail_degree : ((MvPolynomial.finSuccEquiv CubK 2) cubTail).natDegree = 2 := by
  change ((finSuccEquiv CubK 2) (X 0 + X 0 ^ 2 + (X (0 : Fin 2).succ ^ 2 * X (1 : Fin 2).succ + X (0 : Fin 2).succ * X (1 : Fin 2).succ ^ 2))).natDegree = 2
  simp only [map_add, map_mul, map_pow, finSuccEquiv_X_zero, finSuccEquiv_X_succ]
  have h : ((Polynomial.X : Polynomial (MvPolynomial (Fin 2) CubK)) + Polynomial.X ^ 2).natDegree = 2 := by
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt] <;> simp
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt, h]
  rw [← Polynomial.C_pow, ← Polynomial.C_pow, ← Polynomial.C_mul, ← Polynomial.C_mul, ← Polynomial.C_add, Polynomial.natDegree_C, h]
  decide

lemma cub_tail_not_cube (b : CubL) : b ^ 3 ≠ -(algebraMap CubP CubL cubTail) := by
  intro hb
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective CubP b
  have hqi : q ≠ 0 := nonZeroDivisors.ne_zero hq
  have hi := IsFractionRing.injective CubP CubL
  rw [div_pow, div_eq_iff (pow_ne_zero _ (by simpa using hi.ne hqi))] at hb
  have h : p^3 = -cubTail * q^3 := hi (by simpa only [map_mul, map_pow, map_neg] using hb)
  let e := finSuccEquiv CubK 2
  have hct : cubTail ≠ 0 := by
    intro hz
    have hh := cub_tail_degree
    simp [hz] at hh
  have hd := congrArg (fun r => (e r).natDegree) h
  change (e (p^3)).natDegree = (e (-cubTail * q^3)).natDegree at hd
  rw [map_pow, map_mul, map_neg, map_pow, Polynomial.natDegree_mul (neg_ne_zero.mpr (e.injective.ne (by simpa only [map_zero] using hct))) (pow_ne_zero _ (e.injective.ne (by simpa only [map_zero] using hqi))), Polynomial.natDegree_neg,
    Polynomial.natDegree_pow, Polynomial.natDegree_pow] at hd
  change 3 * (e p).natDegree = ((finSuccEquiv CubK 2) cubTail).natDegree + 3 * (e q).natDegree at hd
  rw [cub_tail_degree] at hd
  omega

lemma cub_eval_fin {k L : Type} [Field k] [Field L] [Algebra k L] (f : Fin 4 → L) (r : MvPolynomial (Fin 4) k) :
    Polynomial.eval₂ (aeval (R := k) (fun i : Fin 3 => f i.succ)).toRingHom (f 0) (finSuccEquiv k 3 r) = aeval f r := by
  induction r using MvPolynomial.induction_on with
  | C a => simp [finSuccEquiv_apply]
  | add a b ha hb => rw [map_add, Polynomial.eval₂_add, ha, hb, map_add]
  | mul_X a i ha =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [map_mul, Polynomial.eval₂_mul, ha, finSuccEquiv_X_zero, Polynomial.eval₂_X, map_mul, aeval_X]
    · rw [map_mul, Polynomial.eval₂_mul, ha, finSuccEquiv_X_succ, Polynomial.eval₂_C, map_mul, aeval_X]
      change (aeval f) a * (aeval (R := k) fun i : Fin 3 => f i.succ) (X j) = _
      rw [aeval_X]

lemma cub_dvd (A L K : Type) [CommRing A] [Field L] [Field K]
    (i : A →+* L) (l : L →+* K) (hi : Function.Injective i)
    (p r : Polynomial A) (x : K) (hp : p.Monic) (hirr : Irreducible (Polynomial.map i p))
    (hz : Polynomial.eval₂ (l.comp i) x p = 0) :
    Polynomial.eval₂ (l.comp i) x r = 0 ↔ p ∣ r := by
  letI : Algebra L K := l.toAlgebra
  have hev (q : Polynomial A) : Polynomial.aeval x (Polynomial.map i q) = Polynomial.eval₂ (l.comp i) x q := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    rfl
  have hm := minpoly.eq_of_irreducible_of_monic hirr ((hev p).trans hz) (hp.map i)
  rw [← Polynomial.map_dvd_map i hi hp, hm, ← hev]
  exact ⟨fun h => minpoly.dvd _ _ h, fun ⟨a, h⟩ => by rw [h, map_mul, minpoly.aeval, zero_mul]⟩

set_option maxHeartbeats 2000000 in
lemma cub_transport {k L E : Type} [Field k] [Field L] [Algebra k L] [Field E]
    [Algebra (MvPolynomial (Fin 3) k) E] [IsFractionRing (MvPolynomial (Fin 3) k) E]
    (f : Fin 4 → L) (g : MvPolynomial (Fin 3) k →+* L) (hg : Function.Injective g)
    (hev : ∀ r, Polynomial.eval₂ g (f 0) (finSuccEquiv k 3 r) = aeval f r)
    (F : MvPolynomial (Fin 4) k) (hz : aeval f F = 0)
    (p : Polynomial (MvPolynomial (Fin 3) k)) (hmap : finSuccEquiv k 3 F = p) (hmon : p.Monic)
    (hirr : Irreducible (Polynomial.map (algebraMap (MvPolynomial (Fin 3) k) E) p)) :
    RingHom.ker (aeval f).toRingHom = Ideal.span {F} := by
  let l : E →+* L := IsFractionRing.lift hg
  have heq : l.comp (algebraMap (MvPolynomial (Fin 3) k) E) = g := RingHom.ext fun q => IsFractionRing.lift_algebraMap hg q
  let e := finSuccEquiv k 3
  apply Ideal.ext
  intro r
  have hpr : Polynomial.eval₂ g (f 0) p = 0 := by rw [← hmap]; exact (hev F).trans hz
  have h0 := cub_dvd _ _ _ _ l (IsFractionRing.injective _ _) p (e r) (f 0) hmon hirr (heq.symm ▸ hpr)
  have he' : e F = p := hmap
  calc
    r ∈ RingHom.ker (aeval f).toRingHom ↔ aeval f r = 0 := Iff.rfl
    _ ↔ Polynomial.eval₂ g (f 0) (e r) = 0 := (congrArg (fun a : L => a = 0) (hev r)).symm.to_iff
    _ ↔ p ∣ e r := heq ▸ h0
    _ ↔ e F ∣ e r := he'.symm ▸ Iff.rfl
    _ ↔ F ∣ r := by
      constructor
      · rintro ⟨q,hq⟩
        refine ⟨e.symm q, e.injective ?_⟩
        rw [map_mul, e.apply_symm_apply, hq]
      · rintro ⟨q,hq⟩
        exact ⟨e q, by rw [hq,map_mul]⟩
    _ ↔ r ∈ Ideal.span {F} := Ideal.mem_span_singleton.symm

lemma cub_kernel (f : Fin 4 → CubL) (ha : AlgebraicIndependent CubK (fun i : Fin 3 => f i.succ))
    (hz : aeval f cubAffine = 0) : RingHom.ker (aeval f).toRingHom = Ideal.span {cubAffine} := by
  let p : Polynomial CubP := Polynomial.X ^ 3 + Polynomial.C cubTail
  have hmap : finSuccEquiv CubK 3 cubAffine = p := by
    change (finSuccEquiv CubK 3) (X 0 ^ 3 + (X (0 : Fin 3).succ + X (0 : Fin 3).succ ^ 2) + (X (1 : Fin 3).succ ^ 2 * X (2 : Fin 3).succ + X (1 : Fin 3).succ * X (2 : Fin 3).succ ^ 2)) = p
    simp only [map_add, map_pow, map_mul, finSuccEquiv_X_succ, finSuccEquiv_X_zero, p, cubTail]
    ring
  have hmon : p.Monic := Polynomial.monic_X_pow_add_C _ (by decide)
  have hirr : Irreducible (Polynomial.map (algebraMap CubP CubL) p) := by
    have hi := X_pow_sub_C_irreducible_of_prime (by decide : Nat.Prime 3) cub_tail_not_cube
    simpa only [p, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.C_neg, sub_neg_eq_add] using hi
  exact cub_transport f _ ha (cub_eval_fin f) cubAffine hz p hmap hmon hirr

noncomputable def cubVar (i : Fin 3) : CubL := algebraMap CubP CubL (X i)

lemma cub_vars_top (M : IntermediateField CubK CubL) (h : ∀ i, cubVar i ∈ M) : M = ⊤ := by
  have he (p : CubP) : algebraMap CubP CubL p ∈ M := by
    induction p using MvPolynomial.induction_on with
    | C a => exact M.algebraMap_mem a
    | add p q hp hq => simpa only [map_add] using M.add_mem hp hq
    | mul_X p i hp => simpa only [map_mul, cubVar] using M.mul_mem hp (h i)
  apply top_unique
  intro x _
  obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective CubP x
  exact M.div_mem (he p) (he q)

lemma cub_binary {L : Type} [Field L] (h : (2 : L) = 0) {z e : L} (hs : z + e = 1) (hm : z * e = 1) (a b : L) :
    (a + z*b)^3 + (a + e*b)^3 = a*b*(a+b) := by
  have hh : (3 : L) = 1 := by linear_combination h
  have hsq : z^2+e^2 = 1 := by linear_combination (z+e+1)*hs - (z*e)*h
  have hcu : z^3+e^3 = 0 := by linear_combination ((z+e)^2+(z+e)+1-3*z*e)*hs - 3*hm - h
  linear_combination a^3*h + a^2*b*(3*hs+hh) + a*b^2*(3*hsq+hh) + b^3*hcu

lemma cub_eval_ne (p : CubP) (x : Fin 3 → CubK) (h : eval x p ≠ 0) : algebraMap CubP CubL p ≠ 0 := by
  intro hz
  have hh : p = 0 := (IsFractionRing.injective CubP CubL) (hz.trans (map_zero _).symm)
  exact h (by simp [hh])

lemma cub_cancel {L : Type} [Field L] (h₂ : (2 : L) = 0) (q v T : L) (hq : q ≠ 0) (hid : q*(v+1)=T+v^2) :
    1 + T/q + (v/q)*(1+v/q)*q = 0 := by
  calc
    _ = (q*(v+1)+(T+v^2))/q := by field_simp [hq] <;> ring
    _ = 0 := by rw [hid, ← two_mul, h₂, zero_mul, zero_div]

set_option maxHeartbeats 3000000 in
lemma cub_param (z₀ e₀ : CubK) (h₂ : (2 : CubL) = 0)
    (hs : algebraMap CubK CubL z₀ + algebraMap CubK CubL e₀ = 1)
    (hm : algebraMap CubK CubL z₀ * algebraMap CubK CubL e₀ = 1) :
    ∃ (f : Fin 4 → CubL) (j : CubL),
      f 0 ^ 3 + (f 1 + f 1 ^ 2) + (f 2 ^ 2 * f 3 + f 2 * f 3 ^ 2) = 0 ∧
      j^3 = f 1 * f 2 ^ 2 * f 3 ∧
      IntermediateField.adjoin (IntermediateField.adjoin CubK (Set.range f)) {j} = ⊤ := by
  let z := algebraMap CubK CubL z₀
  let e := algebraMap CubK CubL e₀
  let t := cubVar 0
  let s := cubVar 1
  let v := cubVar 2
  let n := t*s*(t+s)+v^2
  let q := n/(v+1)
  let w := v/q
  let a := t+z*s
  let b := t+e*s
  let c := 1+z*w
  let d := 1+e*w
  have hv : v + 1 ≠ 0 := by
    have hh := cub_eval_ne (X 2 + 1) ![0,0,0] (by simp)
    rw [map_add, map_one] at hh
    exact hh
  have hn : n ≠ 0 := by
    have hh := cub_eval_ne (X 0 * X 1 * (X 0 + X 1) + X 2 ^ 2) ![0,0,1] (by simp)
    rw [map_add, map_mul, map_mul, map_add, map_pow] at hh
    exact hh
  have hq : q ≠ 0 := div_ne_zero hn hv
  have hk (k : CubK) : algebraMap CubP CubL (C k) = algebraMap CubK CubL k := (IsScalarTower.algebraMap_apply CubK CubP CubL k).symm
  have ha' (k : CubK) : t+(algebraMap CubK CubL k)*s ≠ 0 := by
    have hh := cub_eval_ne (X 0+C k*X 1) ![1,0,0] (by simp)
    rw [map_add, map_mul, hk] at hh
    exact hh
  have ha : a ≠ 0 := ha' z₀
  have hb : b ≠ 0 := ha' e₀
  have hw : w = v*(v+1)/n := by
    dsimp [w,q]
    field_simp [hn,hv]
  have hn' (k : CubK) : n+(algebraMap CubK CubL k)*v*(v+1) ≠ 0 := by
    have h1 : (1 : CubK)+1 = 0 := by rw [one_add_one_eq_two, cub_char]
    have hh := cub_eval_ne (X 0*X 1*(X 0+X 1)+X 2^2+C k*X 2*(X 2+1)) ![0,0,1] (by simp [h1])
    simp only [map_add (algebraMap CubP CubL), map_mul (algebraMap CubP CubL), map_pow (algebraMap CubP CubL), map_one (algebraMap CubP CubL), hk] at hh
    exact hh
  have hw' (k : CubK) : 1+(algebraMap CubK CubL k)*w ≠ 0 := by
    rw [hw]
    intro h
    apply hn' k
    field_simp [hn] at h
    linear_combination h
  have hc : c ≠ 0 := hw' z₀
  have hd : d ≠ 0 := hw' e₀
  let x := a^2/(c*q)
  let y := c^2*q/a
  let u := d^2*q/b
  let r := b^2/(d*q)
  have hx : x ≠ 0 := div_ne_zero (pow_ne_zero _ ha) (mul_ne_zero hc hq)
  let f : Fin 4 → CubL := ![1/x, y/x, u/x, r/x]
  let j := a*d/x^2
  refine ⟨f,j,?_,?_,?_⟩
  · change (1/x)^3 + (y/x+(y/x)^2) + ((u/x)^2*(r/x)+(u/x)*(r/x)^2) = 0
    suffices he : 1+(x^2*y+x*y^2)+(u^2*r+u*r^2) = 0 by
      field_simp [hx]
      linear_combination he
    have hxy : x^2*y+x*y^2 = (a^3)/q + c^3*q := by dsimp [x,y]; field_simp [ha,hc,hq]
    have hur : u^2*r+u*r^2 = d^3*q + (b^3)/q := by dsimp [u,r]; field_simp [hb,hd,hq]
    have h1 : a^3+b^3 = t*s*(t+s) := cub_binary h₂ hs hm t s
    have h2 : c^3+d^3 = w*(1+w) := by simpa [c,d] using cub_binary h₂ hs hm 1 w
    rw [hxy,hur]
    have hid : q*(v+1)=n := div_mul_cancel₀ n hv
    calc
      _ = 1+(a^3+b^3)/q+(c^3+d^3)*q := by ring
      _ = 0 := by rw [h1,h2]; exact cub_cancel h₂ q v _ hq hid
  · change (a*d/x^2)^3 = (y/x)*(u/x)^2*(r/x)
    dsimp [x,y,u,r]
    field_simp [ha,hb,hc,hd,hq]
  · let E := IntermediateField.adjoin CubK (Set.range f)
    let M := IntermediateField.adjoin E {j}
    have hf (i : Fin 4) : f i ∈ M := M.algebraMap_mem (⟨f i, subset_adjoin CubK _ ⟨i,rfl⟩⟩ : E)
    have hj : j ∈ M := subset_adjoin E _ (Set.mem_singleton j)
    have hx' : x ∈ M := by simpa [f] using M.inv_mem (hf 0)
    have hrec (p : CubL) (hp : p/x ∈ M) : p ∈ M := by
      have hh := M.mul_mem hp hx'
      rwa [div_mul_cancel₀ p hx] at hh
    have hy' : y ∈ M := hrec y (hf 1)
    have hu' : u ∈ M := hrec u (hf 2)
    have hr' : r ∈ M := hrec r (hf 3)
    have had : a*d ∈ M := by
      have eq : j*x^2 = a*d := div_mul_cancel₀ (a*d) (pow_ne_zero _ hx)
      exact eq ▸ M.mul_mem hj (M.pow_mem hx' 2)
    have hac : a*c ∈ M := by
      have hh := M.mul_mem hx' hy'
      rwa [show x*y = a*c by dsimp [x,y]; field_simp [ha,hc,hq]] at hh
    have hbd : b*d ∈ M := by
      have hh := M.mul_mem hu' hr'
      rwa [show u*r = b*d by dsimp [u,r]; field_simp [hb,hd,hq]] at hh
    have hcd : c/d ∈ M := by
      have hh := M.div_mem hac had
      rwa [show a*c/(a*d) = c/d by field_simp [ha,hd]] at hh
    have hz' : z ∈ M := M.algebraMap_mem (⟨z, E.algebraMap_mem z₀⟩ : E)
    have he' : e ∈ M := M.algebraMap_mem (⟨e, E.algebraMap_mem e₀⟩ : E)
    have hd' : d ∈ M := by
      have hh := M.inv_mem (M.add_mem (M.mul_mem he' hcd) hz')
      have eq : e*(c/d)+z = 1/d := by
        apply (eq_div_iff hd).2
        rw [add_mul, mul_assoc, div_mul_cancel₀ _ hd]
        dsimp [c,d]
        linear_combination hs + e*z*w*h₂
      rwa [eq, one_div, inv_inv] at hh
    have hc' : c ∈ M := by
      have hh := M.mul_mem hcd hd'
      rwa [div_mul_cancel₀ _ hd] at hh
    have ha'' : a ∈ M := by simpa only [mul_div_cancel_right₀ _ hd] using M.div_mem had hd'
    have hb'' : b ∈ M := by simpa only [mul_div_cancel_right₀ _ hd] using M.div_mem hbd hd'
    have hq' : q ∈ M := by
      have eq : a^2/(c*x) = q := by dsimp [x]; field_simp [ha,hc,hq]
      exact eq ▸ M.div_mem (M.pow_mem ha'' 2) (M.mul_mem hc' hx')
    change M = ⊤
    apply (IntermediateField.restrictScalars_eq_top_iff (K := CubK)).mp
    apply cub_vars_top
    intro i
    fin_cases i
    · change t ∈ M
      have hh := M.add_mem (M.mul_mem he' ha'') (M.mul_mem hz' hb'')
      rwa [show e*a+z*b = t by dsimp [a,b]; linear_combination t*hs + (e*z)*s*h₂] at hh
    · change s ∈ M
      have hh := M.add_mem ha'' hb''
      rwa [show a+b = s by dsimp [a,b]; linear_combination s*hs + t*h₂] at hh
    · change v ∈ M
      have hh := M.mul_mem hq' (M.add_mem hc' hd')
      have hw'' : c+d=w := by dsimp [c,d]; linear_combination w*hs+h₂
      rwa [hw'', mul_comm, div_mul_cancel₀ _ hq] at hh

lemma cub_odd_aux (E : IntermediateField CubK CubL) (j : CubL) (hj : j^3 ∈ E)
    (hgen : IntermediateField.adjoin E {j} = ⊤) (z e : CubK) (hfac : ∀ x y : CubL,
     x^3 - y^3 = (x-y)*(x-algebraMap CubK CubL z*y)*(x-algebraMap CubK CubL e*y)) :
    Odd (Module.finrank E CubL) := by
  let a : E := ⟨j^3, hj⟩
  by_cases h : ∃ b : E, b^3 = a
  · obtain ⟨b, hb⟩ := h
    have hh : j^3 - (b : CubL)^3 = 0 := by
      have h' := congrArg (fun x : E => (x : CubL)) hb
      change (b : CubL)^3 = j^3 at h'
      rw [h', sub_self]
    rw [hfac, mul_eq_zero, mul_eq_zero] at hh
    have hj' : j ∈ E := by
      rcases hh with (h | h) | h
      · exact (sub_eq_zero.mp h).symm ▸ b.property
      · rw [sub_eq_zero.mp h]; exact E.mul_mem (E.algebraMap_mem z) b.property
      · rw [sub_eq_zero.mp h]; exact E.mul_mem (E.algebraMap_mem e) b.property
    have he : E = ⊤ := by
      have hs := congrArg (IntermediateField.restrictScalars CubK) hgen
      rw [IntermediateField.restrictScalars_adjoin_eq_sup, IntermediateField.restrictScalars_top, sup_eq_left.mpr (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hj'))] at hs
      exact hs
    rw [IntermediateField.finrank_eq_one_iff_eq_top.mpr he]
    decide
  · have hmin : Polynomial.X^3 - Polynomial.C a = minpoly E j := by
      apply minpoly.eq_of_irreducible_of_monic
      · exact X_pow_sub_C_irreducible_of_prime (by decide : Nat.Prime 3) (fun b hb => h ⟨b,hb⟩)
      · simp [a, IntermediateField.algebraMap_apply]
      · exact Polynomial.monic_X_pow_sub_C a (by decide)
    have hint : IsIntegral E j := IsIntegral.of_pow (n := 3) (by decide) (isIntegral_algebraMap (x := a))
    have hh := IntermediateField.adjoin.finrank hint
    rw [hgen, IntermediateField.finrank_top', ← hmin, Polynomial.natDegree_X_pow_sub_C] at hh
    rw [hh]
    decide

lemma cub_indep (f : Fin 4 → CubL) (j : CubL)
    (hgen : IntermediateField.adjoin (IntermediateField.adjoin CubK (Set.range f)) {j} = ⊤)
    (hf : f 0 ^ 3 ∈ IntermediateField.adjoin CubK (Set.range fun i : Fin 3 => f i.succ))
    (hj : j ^ 3 ∈ IntermediateField.adjoin CubK (Set.range fun i : Fin 3 => f i.succ)) :
    AlgebraicIndependent CubK (fun i : Fin 3 => f i.succ) := by
  let S := IntermediateField.adjoin CubK (Set.range fun i : Fin 3 => f i.succ)
  let M := algebraicClosure S CubL
  have h0 : f 0 ∈ M := mem_algebraicClosure_iff'.mpr (IsIntegral.of_pow (n := 3) (by decide) (isIntegral_algebraMap (x := (⟨f 0 ^ 3, hf⟩ : S))))
  have j0 : j ∈ M := mem_algebraicClosure_iff'.mpr (IsIntegral.of_pow (n := 3) (by decide) (isIntegral_algebraMap (x := (⟨j ^ 3, hj⟩ : S))))
  have hg : IntermediateField.adjoin CubK (Set.range f) ≤ M.restrictScalars CubK := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i, rfl⟩
    refine Fin.cases h0 (fun i => ?_) i
    exact M.algebraMap_mem (⟨f i.succ, subset_adjoin CubK _ ⟨i, rfl⟩⟩ : S)
  have hh := congrArg (IntermediateField.restrictScalars CubK) hgen
  rw [IntermediateField.restrictScalars_adjoin_eq_sup, IntermediateField.restrictScalars_top] at hh
  have hm : M = ⊤ := by
    apply (IntermediateField.restrictScalars_eq_top_iff (K := CubK)).mp
    refine top_unique ?_
    rw [← hh]
    exact sup_le hg (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr j0))
  let : Algebra.IsAlgebraic S CubL := (algebraicClosure.eq_top_iff _ _).mp hm
  let : Algebra.IsAlgebraic (Algebra.adjoin CubK (Set.range fun i : Fin 3 => f i.succ)) CubL :=
    ⟨fun x => IntermediateField.isAlgebraic_adjoin_iff.mp (Algebra.IsAlgebraic.isAlgebraic x)⟩
  apply (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite CubK _ _).1
  let hmap : CubP →ₐ[CubK] CubL := IsScalarTower.toAlgHom CubK CubP CubL
  have hi : AlgebraicIndependent CubK cubVar :=
    (MvPolynomial.algebraicIndependent_X (Fin 3) CubK).map' (f := hmap) (IsFractionRing.injective CubP CubL)
  exact hi.cardinalMk_le_trdeg

end OMA

open OMA
set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_mo_318811.main := by
  obtain ⟨z,hz⟩ := cub_root
  let e := z+1
  have hs : z+e=1 := by dsimp [e]; linear_combination z*cub_char
  have hm : z*e=1 := by dsimp [e]; linear_combination hz-cub_char
  have hsl : algebraMap CubK CubL z + algebraMap CubK CubL e = 1 := by rw [← map_add, hs, map_one]
  have hml : algebraMap CubK CubL z * algebraMap CubK CubL e = 1 := by rw [← map_mul, hm, map_one]
  obtain ⟨f,j,hrel,hj,hgen⟩ := cub_param z e cub_charL hsl hml
  let S := IntermediateField.adjoin CubK (Set.range fun i : Fin 3 => f i.succ)
  have hs' (i : Fin 3) : f i.succ ∈ S := subset_adjoin CubK _ ⟨i,rfl⟩
  have h1 : f 1 ∈ S := hs' 0
  have h2 : f 2 ∈ S := hs' 1
  have h3 : f 3 ∈ S := hs' 2
  have hj' : j^3 ∈ S := by rw [hj]; exact S.mul_mem (S.mul_mem h1 (S.pow_mem h2 2)) h3
  have hf : f 0 ^ 3 ∈ S := by
    rw [show f 0 ^ 3 = -((f 1 + f 1 ^ 2) + (f 2 ^ 2 * f 3 + f 2 * f 3 ^ 2)) by linear_combination hrel]
    exact S.neg_mem (S.add_mem (S.add_mem h1 (S.pow_mem h1 2)) (S.add_mem (S.mul_mem (S.pow_mem h2 2) h3) (S.mul_mem h2 (S.pow_mem h3 2))))
  have hi := cub_indep f j hgen hf hj'
  have hker := cub_kernel f hi (by simpa only [cubAffine,map_add,map_mul,map_pow,aeval_X] using hrel)
  refine ⟨CubK,inferInstance,inferInstance,cubForm,cub_form_ne,cub_form_hom,fun x hx _ => cub_smooth x hx,f,?_ ,?_⟩
  · rwa [cub_dehom]
  · refine cub_odd_aux _ j ?_ hgen z e ?_
    · rw [hj]
      have h (i : Fin 4) := subset_adjoin CubK (Set.range f) (Set.mem_range_self i)
      exact (IntermediateField.adjoin CubK (Set.range f)).mul_mem ((IntermediateField.adjoin CubK (Set.range f)).mul_mem (h 1) ((IntermediateField.adjoin CubK (Set.range f)).pow_mem (h 2) 2)) (h 3)
    · intro x y
      have hsneg : algebraMap CubK CubL z + algebraMap CubK CubL e = -1 := by linear_combination hsl + cub_charL
      linear_combination (x-y)*x*y*hsneg - (x-y)*y^2*hml
