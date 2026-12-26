import OMAReductions.R_InscribedSquare_inscribed_square_problem_R2_H3_R4
import Mathlib

-- Credit: @Brian-Otten

-- Step InscribedSquare.inscribed_square_problem.R2.H3.R4.H1
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/290613
-- Source: https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/InscribedSquare.lean
-- The parent reduction suggests cubic interpolation. We perturb the
-- polynomial over the rationals using a finite family of directions.
-- On each Vandermonde chart the coefficients are rational functions.
-- Polynomial dependence gives a finite fibre off one exceptional locus.

section

open Metric
open scoped EuclideanGeometry
namespace SquareGeneric

-- A common bound on the sum absorbs even an empty family of directions.
lemma small {ι : Type} [Fintype ι] (F : ι → MvPolynomial (Fin 2) ℚ)
    (N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c : ι → ℚ, (∀ i, |(c i : ℝ)| < δ) →
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) N,
        |∑ i, (c i : ℝ) * MvPolynomial.eval x.ofLp ((F i).map (algebraMap ℚ ℝ))| < ε := by
  let g (i : ι) (x : EuclideanSpace ℝ (Fin 2)) : ℝ := MvPolynomial.eval x.ofLp ((F i).map (algebraMap ℚ ℝ))
  have hg (i : ι) : Continuous (g i) :=
    (MvPolynomial.continuous_eval ((F i).map (algebraMap ℚ ℝ))).comp
      (PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ))
  have hs : Continuous (fun x : EuclideanSpace ℝ (Fin 2) => ∑ i, |g i x|) :=
    continuous_finsetSum _ (fun i _ => (hg i).abs)
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (N : ℝ)).exists_bound_of_continuousOn
    hs.continuousOn
  let δ := ε / (|B| + 1)
  have hp : 0 < |B| + 1 := by positivity
  have hd : 0 < δ := div_pos he hp
  refine ⟨δ, hd, ?_⟩
  intro c hc x hx
  have hb : (∑ i, |g i x|) ≤ B := by
    have h := hB x hx
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  change |∑ i, (c i : ℝ) * g i x| < ε
  calc
    _ ≤ ∑ i, |(c i : ℝ) * g i x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, δ * |g i x| := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hc i).le (abs_nonneg _)
    _ = δ * ∑ i, |g i x| := (Finset.mul_sum _ _ _).symm
    _ < δ * (|B| + 1) := by
      exact mul_lt_mul_of_pos_left (by linarith only [hb, le_abs_self B]) hd
    _ = ε := div_mul_cancel₀ _ hp.ne'

end SquareGeneric
end

section

open Set Metric
open scoped EuclideanGeometry

noncomputable section
namespace SquareGeneric

/-- Approximate a real polynomial uniformly on a fixed ball by one with
rational coefficients. The extra unit in the radius handles the zero ball. -/
lemma approxRat (P : MvPolynomial (Fin 2) ℝ) (N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ Q : MvPolynomial (Fin 2) ℚ, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) N,
      |MvPolynomial.eval x.ofLp (Q.map (algebraMap ℚ ℝ)) -
        MvPolynomial.eval x.ofLp P| < ε := by
  induction P using MvPolynomial.induction_on generalizing ε with
  | C a =>
      obtain ⟨q,hq⟩ := exists_rat_near a he
      refine ⟨MvPolynomial.C q, fun x _ => ?_⟩
      rw [MvPolynomial.map_C, MvPolynomial.eval_C, MvPolynomial.eval_C, abs_sub_comm]
      exact hq
  | add p q hp hq =>
      obtain ⟨P,hP⟩ := hp (half_pos he)
      obtain ⟨Q,hQ⟩ := hq (half_pos he)
      refine ⟨P + Q, fun x hx => ?_⟩
      simp only [map_add]
      rw [add_sub_add_comm]
      exact (abs_add_le _ _).trans_lt
        ((add_lt_add (hP x hx) (hQ x hx)).trans_eq (add_halves ε))
  | mul_X p i hp =>
      have hN : 0 < (N : ℝ) + 1 := by positivity
      obtain ⟨Q,hQ⟩ := hp (div_pos he hN)
      refine ⟨Q * MvPolynomial.X i, fun x hx => ?_⟩
      have hxi : |x.ofLp i| ≤ (N : ℝ) + 1 := by
        rw [← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le x i).trans
          ((mem_closedBall_zero_iff.mp hx).trans (le_add_of_nonneg_right zero_le_one))
      simp only [map_mul, MvPolynomial.map_X, MvPolynomial.eval_X]
      rw [← sub_mul, abs_mul]
      exact (mul_le_mul_of_nonneg_left hxi (abs_nonneg _)).trans_lt
        ((lt_div_iff₀ hN).mp (hQ x hx))

/-- A nonzero polynomial cannot vanish on a product of small rational intervals. -/
lemma avoid {ι : Type} [Fintype ι] (g : MvPolynomial ι ℝ) (hg : g ≠ 0)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ c : ι → ℚ, (∀ i, |(c i : ℝ)| < δ) ∧
      MvPolynomial.eval (fun i => (c i : ℝ)) g ≠ 0 := by
  obtain ⟨q,hq,hδ⟩ := exists_rat_btwn hd
  have hq' : 0 < q := by exact_mod_cast hq
  let S := (fun t : ℚ => (t : ℝ)) '' Ioo 0 q
  have hS : S.Infinite := by
    refine (Set.Ioo_infinite hq').image ?_
    intro a _ b _ hab
    change (a : ℝ) = (b : ℝ) at hab
    exact_mod_cast hab
  by_contra hn
  apply hg
  apply MvPolynomial.funext_set (fun _ : ι => S) (fun _ => hS)
  intro x hx
  have liftRat (i : ι) : ∃ t : ℚ, t ∈ Ioo 0 q ∧ (t : ℝ) = x i :=
    hx i (mem_univ i)
  choose c hc hcx using liftRat
  rw [map_zero]
  by_contra hne
  apply hn
  refine ⟨c, ?_, ?_⟩
  · intro i
    have hpos : (0 : ℝ) < c i := by exact_mod_cast (hc i).1
    have hlt : (c i : ℝ) < q := by exact_mod_cast (hc i).2
    rw [abs_of_pos hpos]
    exact hlt.trans hδ
  · rw [show (fun i => (c i : ℝ)) = x from funext hcx]
    exact hne

end SquareGeneric
end
end

section

open scoped EuclideanGeometry

namespace SquareGeneric

/-- Every failed projection produces a collision. A fixed ordered pair of
distinct points cannot collide in two different directions. -/
lemma separates {w : Fin 4 → EuclideanSpace ℝ (Fin 2)} (hw : Function.Injective w) :
    ∃ t : Fin 17, Function.Injective
      (fun i => (w i) 0 + ((t.val : ℕ) : ℝ) * (w i) 1) := by
  by_contra bad
  have collision (t : Fin 17) : ∃ i j : Fin 4,
      w i 0 + (t.val : ℝ) * w i 1 = w j 0 + (t.val : ℝ) * w j 1 ∧ i ≠ j :=
    Function.not_injective_iff.mp (not_exists.mp bad t)
  choose i j hproj hij using collision
  obtain ⟨s,t,hst,hpair⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun u => (i u, j u))
      (by norm_num [Fintype.card_prod])
  have hi : i s = i t := congrArg Prod.fst hpair
  have hj : j s = j t := congrArg Prod.snd hpair
  have hv : s.val ≠ t.val := fun h => hst (Fin.ext h)
  have hreal : (s.val : ℝ) ≠ (t.val : ℝ) := by exact_mod_cast hv
  have hs := hproj s
  have ht := hproj t
  rw [← hi, ← hj] at ht
  have hmul : ((s.val : ℝ) - t.val) * (w (i s) 1 - w (j s) 1) = 0 := by
    linear_combination hs - ht
  have h1 := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hreal))
  rw [h1] at hs
  have h0 := add_right_cancel hs
  apply hij s
  apply hw
  apply PiLp.ext
  intro k
  fin_cases k
  · exact h0
  · exact h1

end SquareGeneric
end

section

open scoped EuclideanGeometry

noncomputable section
namespace SquareGeneric

def decode (v : Fin 4 → ℝ) : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  (!₂[v 0, v 1], !₂[v 2, v 3])

lemma decode_surj : Function.Surjective decode := by
  rintro ⟨x,y⟩
  refine ⟨![x 0, x 1, y 0, y 1], ?_⟩
  apply Prod.ext <;> apply PiLp.ext <;> intro k <;> fin_cases k <;> rfl

/-- Every observed coordinate is a polynomial in the four selected inputs,
even when the index map repeats one or more of them. -/
lemma observe {ι : Type} (r : Fin 4 → ι)
    (L : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    ∃ f : MvPolynomial ι ℝ, ∀ u : ι → ℝ,
      MvPolynomial.eval u f = L (decode (fun k => u (r k))) j := by
  let e₀ := decode ![1,0,0,0]
  let e₁ := decode ![0,1,0,0]
  let e₂ := decode ![0,0,1,0]
  let e₃ := decode ![0,0,0,1]
  have expand (v : Fin 4 → ℝ) :
      decode v = v 0 • e₀ + v 1 • e₁ + v 2 • e₂ + v 3 • e₃ := by
    apply Prod.ext <;> apply PiLp.ext <;> intro k <;> fin_cases k <;>
      simp [decode, e₀, e₁, e₂, e₃]
  refine ⟨MvPolynomial.X (r 0) * MvPolynomial.C (L e₀ j) +
    MvPolynomial.X (r 1) * MvPolynomial.C (L e₁ j) +
    MvPolynomial.X (r 2) * MvPolynomial.C (L e₂ j) +
    MvPolynomial.X (r 3) * MvPolynomial.C (L e₃ j), ?_⟩
  intro u
  rw [expand (fun k => u (r k))]
  simp only [map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
    map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

end SquareGeneric
end
end

section

open Set Metric MvPolynomial
open scoped EuclideanGeometry
noncomputable section
namespace SquareGeneric

section RationalFibers

variable {ι : Type} [Fintype ι]

-- Adjoining the reciprocal of one polynomial cannot raise transcendence
-- degree. Thus a list with just one more entry than variables is dependent.
lemma dependent {D : MvPolynomial ι ℝ} (hd : D ≠ 0)
    (F : Option ι → Localization.Away D) :
    ∃ p : MvPolynomial (Option ι) ℝ, p ≠ 0 ∧ aeval F p = 0 := by
  classical
  let R := MvPolynomial ι ℝ
  let K := Localization.Away D
  have hK : IsDomain K := Localization.Away.isDomain hd
  have hR : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).mpr
    (IsLocalization.injective K (powers_le_nonZeroDivisors_of_noZeroDivisors hd))
  have alg : Algebra.IsAlgebraic R K := IsLocalization.isAlgebraic K (Submonoid.powers D)
  by_contra! h
  have H : AlgebraicIndependent ℝ F := algebraicIndependent_iff.mpr (by
    intro p hp
    by_contra ne
    exact h p ne hp)
  have hc := H.cardinalMk_le_trdeg
  change Cardinal.mk (Option ι) ≤ Algebra.trdeg ℝ K at hc
  rw [← trdeg_add_eq ℝ R, trdeg_eq_zero_iff.mpr alg, add_zero] at hc
  simp [R, Cardinal.mk_fintype] at hc

-- Evaluate the relation on a point avoiding the denominator. Localization
-- ensures that every such substitution is a well-defined ring homomorphism.
lemma coordinate_relation {D : MvPolynomial ι ℝ} (hd : D ≠ 0)
    (N : ι → MvPolynomial ι ℝ) (j : ι) :
    ∃ p : Polynomial (MvPolynomial ι ℝ), p ≠ 0 ∧
      ∀ a u : ι → ℝ, eval u D ≠ 0 → (∀ i, eval u (N i) = eval u D * a i) →
        Polynomial.eval (u j) (p.map (eval a)) = 0 := by
  let R := MvPolynomial ι ℝ
  let K := Localization.Away D
  let ρ := algebraMap R K
  let invD : K := IsLocalization.Away.invSelf D
  let f : Option ι → K := fun o => o.elim (ρ (X j)) (fun i => ρ (N i) * invD)
  obtain ⟨p, hp, hpf⟩ := dependent hd f
  refine ⟨optionEquivLeft ℝ ι p, (map_ne_zero_iff _ (optionEquivLeft ℝ ι).injective).mpr hp, ?_⟩
  intro a u hD hN
  have hu : IsUnit (eval u D) := isUnit_iff_ne_zero.mpr hD
  let φ : K →ₐ[ℝ] ℝ := {
    toRingHom := IsLocalization.Away.lift D hu
    commutes' := by
      intro r
      change (IsLocalization.Away.lift D hu : K →+* ℝ) (algebraMap ℝ K r) = r
      rw [IsScalarTower.algebraMap_apply ℝ R K]
      rw [IsLocalization.Away.lift_eq]
      exact eval_C _
  }
  have φρ (P : R) : φ (ρ P) = eval u P := IsLocalization.Away.lift_eq D hu P
  have hI : eval u D * φ invD = 1 := by
    rw [← φρ D, ← map_mul]
    exact (congrArg φ (IsLocalization.Away.mul_invSelf D)).trans (map_one φ)
  have hφ : φ.comp (aeval f) = aeval (fun o => Option.elim o (u j) a) := by
    apply MvPolynomial.algHom_ext
    intro o
    rw [AlgHom.comp_apply, aeval_X, aeval_X]
    cases o with
    | none => exact (φρ (X j)).trans (eval_X _)
    | some i =>
      change φ (ρ (N i) * invD) = a i
      rw [map_mul, φρ, hN, mul_right_comm, hI, one_mul]
  rw [← optionEquivLeft_elim_eval, ← aeval_eq_eval, ← hφ, AlgHom.comp_apply, hpf, map_zero]

-- A single nonzero coefficient polynomial suffices to keep the specialized
-- equation nonzero. Its roots form a finite list for the input coordinate.
lemma finite_coordinate {D : MvPolynomial ι ℝ} (hd : D ≠ 0)
    (N : ι → MvPolynomial ι ℝ) (j : ι) :
    ∃ g : MvPolynomial ι ℝ, g ≠ 0 ∧ ∀ a : ι → ℝ, eval a g ≠ 0 →
      ∃ s : Set ℝ, s.Finite ∧ ∀ u : ι → ℝ, eval u D ≠ 0 →
        (∀ i, eval u (N i) = eval u D * a i) → u j ∈ s := by
  classical
  obtain ⟨p, hp, hpz⟩ := coordinate_relation hd N j
  obtain ⟨k, hk⟩ : ∃ k, p.coeff k ≠ 0 := by
    by_contra! h
    exact hp (Polynomial.ext fun k => by rw [h, Polynomial.coeff_zero])
  refine ⟨p.coeff k, hk, fun a ha => ?_⟩
  have h : p.map (eval a) ≠ 0 := by
    intro h0
    exact ha (by rw [← Polynomial.coeff_map, h0, Polynomial.coeff_zero])
  refine ⟨↑(p.map (eval a)).roots.toFinset, Finset.finite_toSet _, fun u hu hn => ?_⟩
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots h).mpr (hpz a u hu hn))

lemma finite_fiber (D : MvPolynomial ι ℝ) (N : ι → MvPolynomial ι ℝ) :
    ∃ g : MvPolynomial ι ℝ, g ≠ 0 ∧ ∀ a : ι → ℝ, eval a g ≠ 0 →
      {u : ι → ℝ | eval u D ≠ 0 ∧ ∀ i, eval u (N i) = eval u D * a i}.Finite := by
  classical
  by_cases hd : D = 0
  · subst D
    exact ⟨1, one_ne_zero, fun a _ => by simp⟩
  choose g hg h using finite_coordinate hd N
  refine ⟨∏ i, g i, Finset.prod_ne_zero_iff.mpr (fun i _ => hg i), fun a ha => ?_⟩
  rw [map_prod] at ha
  have hi (i : ι) := h i a (Finset.prod_ne_zero_iff.mp ha i (Finset.mem_univ _))
  choose s hs hcoord using hi
  refine (Set.Finite.pi' hs).subset ?_
  intro u hu i
  exact hcoord i u hu.1 hu.2

end RationalFibers

end SquareGeneric
end
end

section
open Set Metric MvPolynomial
open scoped EuclideanGeometry
noncomputable section
namespace SquareGeneric

abbrev Ix := Fin 17 × Fin 4

-- For a fixed projection t, use its block of four coefficient slots to
-- record the unknown four coordinates. The other coefficients are fixed.
def fill (t : Fin 17) (a : Ix → ℝ) (v : Fin 4 → ℝ) (p : Ix) : ℝ :=
  if p.1 = t then v p.2 else a p

@[simp] lemma fill_t (t : Fin 17) (a : Ix → ℝ) (v : Fin 4 → ℝ) (j : Fin 4) :
    fill t a v (t, j) = v j := by simp [fill]

lemma fill_other {t s : Fin 17} (hs : s ≠ t) (a : Ix → ℝ) (v : Fin 4 → ℝ) (j : Fin 4) :
    fill t a v (s, j) = a (s, j) := by simp [fill, hs]

section Matrix
open Matrix

lemma eval_vandermonde (u : Ix → ℝ) (w : Fin 4 → MvPolynomial Ix ℝ) :
    (eval u).mapMatrix (vandermonde w) = vandermonde (fun i => eval u (w i)) := by
  ext i j
  simp [RingHom.mapMatrix_apply, vandermonde_apply]

lemma solve_system (u : Ix → ℝ) (w b : Fin 4 → MvPolynomial Ix ℝ) (c : Fin 4 → ℝ)
    (h : ∀ i, ∑ j : Fin 4, eval u (w i) ^ j.val * c j = eval u (b i)) (j : Fin 4) :
    eval u ((adjugate (vandermonde w) *ᵥ b) j) = eval u (det (vandermonde w)) * c j := by
  have he : (eval u ∘ b) = (eval u).mapMatrix (vandermonde w) *ᵥ c := by
    funext i
    rw [eval_vandermonde]
    exact (h i).symm
  rw [RingHom.map_mulVec, ← RingHom.mapMatrix_apply, RingHom.map_adjugate, he,
    mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, RingHom.map_det]
  rfl

-- Each choice of separating projection gives a single rational parametrization.
lemma finite_chart (t : Fin 17) (w b : Fin 4 → MvPolynomial Ix ℝ) :
    ∃ g : MvPolynomial Ix ℝ, g ≠ 0 ∧ ∀ a : Ix → ℝ, eval a g ≠ 0 →
      {v : Fin 4 → ℝ | Function.Injective (fun i => eval (fill t a v) (w i)) ∧
        ∀ i, ∑ j : Fin 4, eval (fill t a v) (w i) ^ j.val * a (t,j) =
          eval (fill t a v) (b i)}.Finite := by
  let D := det (vandermonde w)
  let N : Ix → MvPolynomial Ix ℝ := fun p =>
    if p.1 = t then (adjugate (vandermonde w) *ᵥ b) p.2 else D * X p
  obtain ⟨g, hg, hf⟩ := finite_fiber D N
  refine ⟨g, hg, fun a ha => ?_⟩
  refine ((hf a ha).image (fun u j => u (t,j))).subset ?_
  rintro v ⟨hv, he⟩
  refine ⟨fill t a v, ⟨?_, ?_⟩, funext (fill_t t a v)⟩
  · unfold D
    rw [RingHom.map_det, eval_vandermonde]
    exact det_vandermonde_ne_zero_iff.mpr hv
  · rintro ⟨s,j⟩
    by_cases h : s = t
    · subst s
      simp only [N, if_true]
      exact solve_system (fill t a v) w b (fun k => a (t,k)) he j
    · simp [N, h, fill_other h]

end Matrix

end SquareGeneric
end
end

section
open Set Metric MvPolynomial
open scoped EuclideanGeometry
noncomputable section
namespace SquareGeneric

abbrev Pt := EuclideanSpace ℝ (Fin 2)

def proj (t : Fin 17) (x : Pt) : ℝ := x 0 + (t.val : ℝ) * x 1

-- The real perturbed values. Coefficients in different directions can
-- be redundant, since only one block at a time has to be recoverable.
def value (P : MvPolynomial (Fin 2) ℝ) (a : Ix → ℝ) (x : Pt) : ℝ :=
  eval x.ofLp P + ∑ s : Fin 17, ∑ j : Fin 4, proj s x ^ j.val * a (s,j)

def form (s : Fin 17) (x : Fin 2 → MvPolynomial Ix ℝ) : MvPolynomial Ix ℝ :=
  x 0 + C (s.val : ℝ) * x 1

def target (t : Fin 17) (P : MvPolynomial (Fin 2) ℝ) (x : Fin 2 → MvPolynomial Ix ℝ) :
    MvPolynomial Ix ℝ :=
  -(bind₁ x P + ∑ s ∈ Finset.univ.erase t, ∑ j : Fin 4, form s x ^ j.val * X (s,j))

lemma eval_form {u : Ix → ℝ} {x : Fin 2 → MvPolynomial Ix ℝ} {y : Pt}
    (hx : ∀ i, eval u (x i) = y i) (s : Fin 17) : eval u (form s x) = proj s y := by
  simp only [form, proj, map_add, map_mul, eval_C, hx]

lemma eval_target (t : Fin 17) (P : MvPolynomial (Fin 2) ℝ) (a : Ix → ℝ) (v : Fin 4 → ℝ)
    (x : Fin 2 → MvPolynomial Ix ℝ) (y : Pt) (hx : ∀ i, eval (fill t a v) (x i) = y i)
    (hz : value P a y = 0) :
    ∑ j : Fin 4, eval (fill t a v) (form t x) ^ j.val * a (t,j) =
      eval (fill t a v) (target t P x) := by
  have hp : eval (fill t a v) (bind₁ x P) = eval y.ofLp P := by
    change aeval (fill t a v) (bind₁ x P) = aeval y.ofLp P
    rw [aeval_bind₁]
    have h : (fun i => aeval (fill t a v) (x i)) = y.ofLp := funext hx
    rw [h]
  have hs : (∑ s ∈ Finset.univ.erase t, ∑ j : Fin 4,
      eval (fill t a v) (form s x ^ j.val * X (s,j))) =
      ∑ s ∈ Finset.univ.erase t, ∑ j : Fin 4, proj s y ^ j.val * a (s,j) := by
    apply Finset.sum_congr rfl
    intro s h
    simp only [map_mul, map_pow, eval_form hx, eval_X, fill_other (Finset.mem_erase.mp h).1]
  unfold target
  rw [map_neg, map_add, hp]
  simp only [map_sum]
  rw [hs, eval_form hx]
  unfold value at hz
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t)] at hz
  linarith only [hz]

-- All configurations separated by a given projection belong to the same chart.
lemma finite_piece (L : Fin 4 → (Pt × Pt) →ₗ[ℝ] Pt) (P : MvPolynomial (Fin 2) ℝ)
    (t : Fin 17) :
    ∃ g : MvPolynomial Ix ℝ, g ≠ 0 ∧ ∀ a : Ix → ℝ, eval a g ≠ 0 →
      {v : Fin 4 → ℝ | Function.Injective (fun i => proj t (L i (decode v))) ∧
        ∀ i, value P a (L i (decode v)) = 0}.Finite := by
  choose x hx using fun i j => observe (fun k => (t,k)) (L i) j
  obtain ⟨g,hg,h⟩ := finite_chart t (fun i => form t (x i)) (fun i => target t P (x i))
  refine ⟨g,hg,fun a ha => (h a ha).subset ?_⟩
  rintro v ⟨hi,hz⟩
  have hxy (i : Fin 4) (j : Fin 2) : eval (fill t a v) (x i j) = L i (decode v) j := by
    simpa only [fill_t] using hx i j (fill t a v)
  constructor
  · have eq : (fun i => eval (fill t a v) (form t (x i))) =
        (fun i => proj t (L i (decode v))) := funext fun i => eval_form (hxy i) t
    rw [eq]
    exact hi
  · intro i
    exact eval_target t P a v (x i) (L i (decode v)) (hxy i) (hz i)

lemma finite_configurations (L : Fin 4 → (Pt × Pt) →ₗ[ℝ] Pt) (P : MvPolynomial (Fin 2) ℝ) :
    ∃ g : MvPolynomial Ix ℝ, g ≠ 0 ∧ ∀ a : Ix → ℝ, eval a g ≠ 0 →
      {z : Pt × Pt | Function.Injective (fun i => L i z) ∧ ∀ i, value P a (L i z) = 0}.Finite := by
  choose g hg hf using finite_piece L P
  refine ⟨∏ t, g t, Finset.prod_ne_zero_iff.mpr (fun t _ => hg t), fun a ha => ?_⟩
  rw [map_prod] at ha
  have h (t : Fin 17) := hf t a (Finset.prod_ne_zero_iff.mp ha t (Finset.mem_univ _))
  refine ((Set.finite_iUnion h).image decode).subset ?_
  rintro z ⟨hi,hz⟩
  obtain ⟨v, rfl⟩ := decode_surj z
  obtain ⟨t, ht⟩ := separates hi
  exact ⟨v, Set.mem_iUnion.mpr ⟨t,ht,hz⟩, rfl⟩

end SquareGeneric
end
end

section
open Set Metric MvPolynomial
open scoped EuclideanGeometry
noncomputable section
namespace SquareGeneric

def term (p : Ix) : MvPolynomial (Fin 2) ℚ :=
  (X 0 + C (p.1.val : ℚ) * X 1) ^ p.2.val

def perturbed (P : MvPolynomial (Fin 2) ℚ) (c : Ix → ℚ) : MvPolynomial (Fin 2) ℚ :=
  P + ∑ p, C (c p) * term p

lemma eval_term (t : Fin 17) (j : Fin 4) (x : Pt) :
    eval x.ofLp ((term (t,j)).map (algebraMap ℚ ℝ)) = proj t x ^ j.val := by
  simp [term, proj]

lemma eval_perturbed (P : MvPolynomial (Fin 2) ℚ) (c : Ix → ℚ) (x : Pt) :
    eval x.ofLp ((perturbed P c).map (algebraMap ℚ ℝ)) =
      eval x.ofLp (P.map (algebraMap ℚ ℝ)) +
        ∑ p, (c p : ℝ) * eval x.ofLp ((term p).map (algebraMap ℚ ℝ)) := by
  simp [perturbed, map_sum]

lemma eval_value (P : MvPolynomial (Fin 2) ℚ) (c : Ix → ℚ) (x : Pt) :
    eval x.ofLp ((perturbed P c).map (algebraMap ℚ ℝ)) =
      value (P.map (algebraMap ℚ ℝ)) (fun p => (c p : ℝ)) x := by
  rw [eval_perturbed, value, Fintype.sum_prod_type]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro j _
  rw [eval_term, mul_comm]

lemma generic_approx (L : Fin 4 → (Pt × Pt) →ₗ[ℝ] Pt) (P : MvPolynomial (Fin 2) ℝ)
    (N : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ Q : MvPolynomial (Fin 2) ℚ,
      let q := fun x : Pt => eval x.ofLp (Q.map (algebraMap ℚ ℝ))
      (∀ x ∈ closedBall (0 : Pt) N, |q x - eval x.ofLp P| < ε) ∧
      {z : Pt × Pt | Function.Injective (fun i => L i z) ∧ ∀ i, q (L i z) = 0}.Finite := by
  obtain ⟨P₀, hP₀⟩ := approxRat P N (half_pos he)
  obtain ⟨δ, hd, hδ⟩ := small term N (half_pos he)
  obtain ⟨g, hg, hf⟩ := finite_configurations L (P₀.map (algebraMap ℚ ℝ))
  obtain ⟨c, hc, hgood⟩ := avoid g hg hd
  refine ⟨perturbed P₀ c, ?_, ?_⟩
  · intro x hx
    change |eval x.ofLp ((perturbed P₀ c).map (algebraMap ℚ ℝ)) - eval x.ofLp P| < ε
    rw [eval_perturbed, add_sub_right_comm]
    exact (abs_add_le _ _).trans_lt ((add_lt_add (hP₀ x hx) (hδ c hc x hx)).trans_eq (add_halves ε))
  · exact (hf (fun p => (c p : ℝ)) hgood).subset (by
      rintro z ⟨hi,hz⟩
      exact ⟨hi, fun i => (eval_value P₀ c (L i z)).symm.trans (hz i)⟩)

end SquareGeneric


end
end

theorem OMA.solution : OMA.R_InscribedSquare_inscribed_square_problem_R2_H3_R4.H1 := by
  exact SquareGeneric.generic_approx
