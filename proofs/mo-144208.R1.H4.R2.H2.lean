import OMAReductions.R_mo_144208_R1_H4_R2

-- Credit: @ArcaneSgtPepper
-- MO 144208, cube case from @bigdegenenergy's reduction.
-- We rule out (sum k^a)^3 = sum k^(3*a+1) for every a >= 1 and n >= 2.
-- The upper bound on n and the mod 4 restrictions of H2 are not needed.

open Finset
namespace CubePowers

-- Midpoint errors for powers. Differentiating the upper and lower error
-- polynomials lowers the exponent by one and preserves the sign.
noncomputable def cost (d : ℕ) : ℝ := d * ((d : ℝ) + 1) / 6

noncomputable def jump (d : ℕ) (x : ℝ) : ℝ := (x + 1)^d - (x - 1)^d

noncomputable def gap (d : ℕ) (x : ℝ) : ℝ :=
  jump (d+1) x - 2 * ((d : ℝ)+1) * x^d

lemma growing {f g : ℝ → ℝ} (h0 : 0 ≤ f 0)
    (hd : ∀ x, HasDerivAt f (g x) x) (hg : ∀ x, 0 ≤ x → 0 ≤ g x) :
    ∀ x, 0 ≤ x → 0 ≤ f x := by
  have hm : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).hasDerivWithinAt)
      (fun x hx => hg x (interior_subset hx))
  exact fun x hx => h0.trans (hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx)

lemma jump_deriv (d : ℕ) (x : ℝ) :
    HasDerivAt (jump (d+1)) (((d : ℝ) + 1) * jump d x) x := by
  have h := (((hasDerivAt_id' x).add_const (1 : ℝ)).pow (d+1)).sub
    (((hasDerivAt_id' x).sub_const (1 : ℝ)).pow (d+1))
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_one] at h
  unfold jump
  rw [mul_sub]
  exact h

lemma pure_deriv (d : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ (d + 1)) (((d : ℝ) + 1) * x^d) x := by
  have h := (hasDerivAt_id' x).pow (d+1)
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_one] at h
  exact h

lemma gap_deriv (d : ℕ) (x : ℝ) :
    HasDerivAt (gap (d+1)) (((d : ℝ)+2) * gap d x) x := by
  have h := (jump_deriv (d+1) x).sub
    ((pure_deriv d x).const_mul (2 * (((d+1 : ℕ) : ℝ)+1)))
  convert! h using 1
  unfold gap
  push_cast
  ring

-- The second-order term bounds the error from both sides if on one
-- side we use the midpoint and on the other the full interval.
lemma cost_large (b : ℕ) : 1 ≤ cost (b+2) := by
  unfold cost
  push_cast
  nlinarith [show (0 : ℝ) ≤ b by positivity]

lemma gap_lo (b : ℕ) : ∀ x : ℝ, 0 ≤ x →
    0 ≤ gap (b+2) x - cost (b+2) * (2 * ((b : ℝ)+1)) * x^b := by
  induction b with
  | zero =>
    intro x _
    norm_num [gap, jump, cost]
    apply le_of_eq
    ring
  | succ b ih =>
    apply growing (g := fun x => ((b : ℝ) + 4) *
      (gap (b+2) x - cost (b+2) * (2 * ((b : ℝ)+1)) * x^b))
    · simp only [gap, jump, zero_add, zero_sub, one_pow, zero_pow (Nat.succ_ne_zero _),
        mul_zero, sub_zero]
      rcases neg_one_pow_eq_or ℝ (b+1+2+1) with e | e <;> rw [e] <;> norm_num
    · intro x
      have h := (gap_deriv (b+2) x).sub
        ((pure_deriv b x).const_mul (cost (b+1+2) * (2 * (((b+1 : ℕ) : ℝ)+1))))
      convert! h using 1
      unfold cost
      push_cast
      ring
    · exact fun x hx => mul_nonneg (by positivity) (ih x hx)

lemma gap_hi (b : ℕ) : ∀ x : ℝ, 0 ≤ x →
    0 ≤ cost (b+2) * jump (b+1) x - gap (b+2) x := by
  induction b with
  | zero =>
    intro x _
    norm_num [gap, jump, cost]
    apply le_of_eq
    ring
  | succ b ih =>
    apply growing (g := fun x => ((b : ℝ) + 4) *
      (cost (b+2) * jump (b+1) x - gap (b+2) x))
    · simp only [gap, jump, zero_add, zero_sub, one_pow, zero_pow (Nat.succ_ne_zero _),
        mul_zero, sub_zero]
      rw [show b+1+2+1 = b+1+1+2 by omega, pow_add (-1 : ℝ) (b+1+1) 2]
      rcases neg_one_pow_eq_or ℝ (b+1+1) with e | e
      · rw [e]
        norm_num
      · rw [e]
        norm_num
        linarith [cost_large (b+1)]
    · intro x
      have h := ((jump_deriv (b+1) x).const_mul (cost (b+1+2))).sub
        (gap_deriv (b+2) x)
      convert! h using 1
      unfold cost
      push_cast
      ring
    · exact fun x hx => mul_nonneg (by positivity) (ih x hx)

-- Sum over the intervals [2k-1, 2k+1]. Write t = 2n+1 and
-- V = 2(d+1) times the sum of the d-th powers of the midpoints.
def S (d n : ℕ) := ∑ k ∈ Icc 1 n, k ^ d

lemma S_succ (d n : ℕ) : S d (n+1) = S d n + (n+1)^d :=
  sum_Icc_succ_top (by omega) _

noncomputable def T (n : ℕ) : ℝ := 2 * (n : ℝ) + 1

noncomputable def V (d n : ℕ) : ℝ :=
  2 * ((d : ℝ)+1) * 2^d * (S d n : ℝ)

lemma T_pos (n : ℕ) : 0 < T n := by unfold T; positivity

lemma V_step (d n : ℕ) :
    V d (n+1) = V d n + 2 * ((d : ℝ)+1) * (2*((n : ℝ)+1))^d := by
  unfold V
  rw [S_succ, mul_pow]
  push_cast
  ring

lemma jump_step (d n : ℕ) :
    jump d (2*((n : ℝ)+1)) = T (n+1)^d - T n^d := by
  unfold T jump
  push_cast
  rw [show 2 * ((n : ℝ)+1) - 1 = 2*n+1 by ring]

lemma control (b n : ℕ) :
    cost (b+2) * V b n ≤ T n ^ (b+2+1) - V (b+2) n ∧
    T n ^ (b+2+1) - V (b+2) n ≤ cost (b+2) * T n ^ (b+1) := by
  induction n with
  | zero =>
    simpa [T, V, S] using cost_large b
  | succ n ih =>
    have lo := gap_lo b (2*((n : ℝ)+1)) (by positivity)
    have hi := gap_hi b (2*((n : ℝ)+1)) (by positivity)
    unfold gap at lo hi
    rw [jump_step] at lo
    rw [jump_step, jump_step] at hi
    rw [V_step, V_step (b+2)]
    constructor
    · linarith only [lo,ih.1]
    · linarith only [hi,ih.2]

lemma weaker (b n : ℕ) :
    0 ≤ T n ^ (b+2+1) - V (b+2) n ∧
    T n ^ (b+2+1) - V (b+2) n ≤ cost (b+2) * T n ^ (b+1) :=
  ⟨le_trans (by unfold cost V; positivity) (control b n).1, (control b n).2⟩

-- Normalize by t^(d+1). For R = V / t^(d+1), the quantity t^2 (1-R)
-- differs from d(d+1)/6 by at most the square of this last coefficient divided by t^2.
noncomputable def ratio (d n : ℕ) : ℝ := V d n / T n ^ (d+1)

lemma scale (d n : ℕ) : ratio d n * T n ^ (d+1) = V d n :=
  div_mul_cancel₀ _ (pow_ne_zero _ (T_pos n).ne')

lemma normalized {d : ℕ} (hd : 4 ≤ d) (n : ℕ) :
    0 ≤ ratio d n ∧ ratio d n ≤ 1 ∧
    (T n)^2 * (1 - ratio d n) ≤ cost d ∧
    (cost d - (T n)^2 * (1 - ratio d n)) * (T n)^2 ≤ (cost d)^2 := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.add_comm 4 b]
  have ht := T_pos n
  have hs := scale (b+4) n
  have t : 0 < T n ^ (b+1) := by positivity
  have t' : 0 < T n ^ (b+3) := by positivity
  have c := control (b+2) n
  have w := weaker (b+2) n
  have w' := weaker b n
  have co : 0 ≤ cost (b+4) := by unfold cost; positivity
  refine ⟨by unfold ratio V; positivity, ?_, ?_, ?_⟩
  · exact (div_le_iff₀ (by positivity : 0 < T n ^ (b+4+1))).mpr (by
      rw [one_mul]
      exact sub_nonneg.mp w.1)
  · apply le_of_mul_le_mul_right _ t'
    rw [show b+4+1 = b+3+2 by omega, pow_add] at hs
    have wu : T n ^ (b+3+2) - V (b+4) n ≤ cost (b+4) * T n ^ (b+3) := w.2
    rw [pow_add _ _ 2] at wu
    linarith only [hs, wu]
  · apply le_of_mul_le_mul_right _ t
    have wu : T n ^ (b+1+2) - V (b+2) n ≤ cost (b+2) * T n ^ (b+1) := w'.2
    have hq : cost (b+2) ≤ cost (b+4) := by
      unfold cost
      push_cast
      linarith [show (0:ℝ) ≤ b by positivity]
    have wc : cost (b+4) * V (b+2) n ≤ T n ^ (b+1+4) - V (b+4) n := c.1
    rw [pow_add _ _ 4] at wc
    rw [pow_add _ _ 2] at wu
    rw [show b+4+1 = b+1+4 by omega, pow_add] at hs
    linarith only [hs,wc,mul_le_mul_of_nonneg_left (wu.trans
      (mul_le_mul_of_nonneg_right hq t.le)) co]

-- Under the proposed equality, t*x^3 = B*y for the two normalized sums.
-- Control t^2*(x^3-y) = t*(B-t)*y to squeeze B-t, first from above.
lemma correction {t x c z : ℝ} (ht : 0 < t)
    (hc : (c - t^2 * (1-x)) * t^2 ≤ c^2)
    (hc0 : 0 ≤ c) (hcz : c ≤ z*t) : c - z^2 ≤ t^2 * (1-x) := by
  have hz : c^2 ≤ z^2*t^2 := by rw [← mul_pow]; gcongr
  have := le_of_mul_le_mul_right (hc.trans hz) (by positivity : 0 < t^2)
  linarith

lemma cubing {t x D : ℝ} (ht : 0 < t) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (he : t^2 * (1-x) ≤ D) (hf : (D - t^2 * (1-x)) * t^2 ≤ D^2)
    (hd : D ≤ 1/2 * t) :
    3*D - 3/2 ≤ t^2 * (1-x^3) ∧ t^2 * (1-x^3) ≤ 3*D := by
  have hu : 0 ≤ t^2 * (1-x) := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hx')
  have hl := correction ht hf (hu.trans he) hd
  have hs : (t * (1-x))^2 ≤ (1/2 : ℝ)^2 := by
    have h' : t * (1-x) ≤ 1/2 := by
      apply le_of_mul_le_mul_right _ ht
      linarith only [he, hd]
    have h'' := mul_nonneg ht.le (sub_nonneg.mpr hx')
    gcongr
  constructor
  · linarith only [hl,hs,mul_nonneg (sq_nonneg (t*(1-x))) (sub_nonneg.mpr hx')]
  · linarith only [he,mul_nonneg (sq_nonneg (t*(1-x))) (show 0 ≤ x+2 by linarith)]

lemma coarse {t B x y D E : ℝ}
    (ht : 0 < t)
    (hxy : t*x^3 = B*y)
    (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hu : t^2*(1-y) ≤ E)
    (hl : (E-t^2*(1-y))*t^2 ≤ E^2)
    (hc : 3*D - 3/2 ≤ t^2*(1-x^3) ∧ t^2*(1-x^3) ≤ 3*D)
    (hE : E ≤ 9/2*t) (hD : 81/4 < E-3*D)
    (ht' : 6 ≤ t) (hsep : E-3*D+3/2 < 3/2*(B-6)) :
    t ≤ B ∧ B - t < 3/2 := by
  have he0 : 0 ≤ E :=
    le_trans (mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hy')) hu
  have hv := correction ht hl he0 hE
  have hW : t*(B-t)*y = t^2*(1-y) - t^2*(1-x^3) := by
    linear_combination -t*hxy
  have hpos : 0 < t*(B-t)*y := by linarith only [hW,hv,hc.2,hD]
  have hbt : t ≤ B := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos ht.le (sub_nonpos.mpr h.le)) hy)) hpos
  have ty : t-9/2 ≤ t*y := by
    apply le_of_mul_le_mul_left _ ht
    linarith only [hE,hu]
  refine ⟨hbt,?_⟩
  by_contra! h
  have hp := mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr h)
  have hq := mul_le_mul_of_nonneg_right ty (sub_nonneg.mpr hbt)
  linarith only [hp,hq,hsep,hW,hu,hc.1]

-- For a >= 12, the improved lower bound on t gives 13/10 < B-t < 3/2.
-- With B = 2(a+1)^3/(3a+2) this puts 3a^2+7a strictly between
-- consecutive integers 9n+6 and 9n+7.
noncomputable def mainTerm (a : ℝ) : ℝ := 2*(a+1)^3/(3*a+2)

noncomputable def baseTerm (a : ℝ) : ℝ := 2/9*(3*a^2+7*a)+26/27

lemma comparison {a : ℝ} (ha : 12 ≤ a) :
    baseTerm a ≤ mainTerm a ∧ mainTerm a ≤ baseTerm a + 1/500 := by
  have h : 0 < 3*a+2 := by linarith
  unfold mainTerm baseTerm
  rw [le_div_iff₀ h, div_le_iff₀ h]
  constructor <;> linarith

lemma narrow {t B x y D E : ℝ}
    (ht : 0 < t)
    (hxy : t*x^3 = B*y)
    (hy' : y ≤ 1)
    (hu : t^2*(1-y) ≤ E)
    (hl : (E-t^2*(1-y))*t^2 ≤ E^2)
    (hc : t^2*(1-x^3) ≤ 3*D)
    (hE : E ≤ 9/4*t)
    (htB : t ≤ B) (hsep : 13/10*B < E-3*D-81/16) :
    13/10 < B-t := by
  have he0 : 0 ≤ E :=
    le_trans (mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hy')) hu
  have hv := correction ht hl he0 hE
  have hW : t*(B-t)*y = t^2*(1-y) - t^2*(1-x^3) := by
    linear_combination -t*hxy
  have hb := sub_nonneg.mpr htB
  have hq : t*(B-t)*y ≤ B*(B-t) :=
    (mul_le_of_le_one_right (mul_nonneg ht.le hb) hy').trans (mul_le_mul_of_nonneg_right htB hb)
  apply lt_of_mul_lt_mul_left _ (ht.trans_le htB).le
  linarith only [hv,hW,hq,hsep,hc]

lemma window {a t x y D E : ℝ} (ha : 12 ≤ a) (ht : (a+1)^2/3 ≤ t)
    (hD : D = a*(a+1)/6) (hE : E = (3*a+1)*(3*a+2)/6)
    (hxy : t*x^3 = mainTerm a*y)
    (hx : 0 ≤ x ∧ x ≤ 1 ∧ t^2*(1-x) ≤ D ∧ (D-t^2*(1-x))*t^2 ≤ D^2)
    (hy : 0 ≤ y ∧ y ≤ 1 ∧ t^2*(1-y) ≤ E ∧ (E-t^2*(1-y))*t^2 ≤ E^2) :
    13/10 < mainTerm a - t ∧ mainTerm a - t < 3/2 := by
  obtain ⟨hb,hb'⟩ := comparison ha
  unfold baseTerm at hb hb'
  have asq := sq_nonneg (a-12)
  have ht6 : 6 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have hc := cubing ht0 hx.1 hx.2.1 hx.2.2.1 hx.2.2.2
    (show D ≤ 1/2*t by linarith)
  obtain ⟨hb₁,hb₂⟩ := coarse ht0 hxy hy.1 hy.2.1 hy.2.2.1 hy.2.2.2 hc
    (by linarith) (by linarith) ht6 (by linarith)
  refine ⟨?_,hb₂⟩
  exact narrow ht0 hxy hy.2.1 hy.2.2.1 hy.2.2.2 hc.2 (by linarith) hb₁ (by linarith)

lemma obstruction {a n : ℕ} (ha : 12 ≤ (a : ℝ))
    (h : 13/10 < mainTerm a - T n ∧ mainTerm a - T n < 3/2) : False := by
  obtain ⟨hb,hb'⟩ := comparison ha
  unfold baseTerm at hb hb'
  unfold T at h
  have h₁ : 9*n+6 < 3*a^2+7*a := by
    have H : 9*(n : ℝ)+6 < 3*(a : ℝ)^2+7*a := by linarith
    exact_mod_cast H
  have h₂ : 3*a^2+7*a < 9*n+7 := by
    have H : 3*(a : ℝ)^2+7*a < 9*(n : ℝ)+7 := by linarith
    exact_mod_cast H
  omega

-- Apply the estimates to the original natural-number equation.
lemma relation {a n : ℕ} (h : S a n ^ 3 = S (3*a+1) n) :
    T n * (ratio a n)^3 = mainTerm a * ratio (3*a+1) n := by
  have hv : (V a n)^3 = mainTerm a * V (3*a+1) n := by
    unfold V mainTerm
    rw [← h, pow_succ (2:ℝ) (3*a), Nat.mul_comm 3 a, pow_mul]
    push_cast
    field_simp
    ring
  have ht := T_pos n
  apply mul_right_cancel₀ (show (T n ^ (a+1))^3 ≠ 0 by positivity)
  calc
    _ = T n * (V a n)^3 := by rw [mul_assoc, ← mul_pow, scale]
    _ = mainTerm a * ratio (3*a+1) n * (T n ^ (a+1))^3 := by
      rw [hv, ← scale (3*a+1), ← pow_mul, show (a+1)*3 = (3*a+1+1)+1 by omega,
        pow_succ _ (3*a+1+1)]
      ring

lemma large {a n : ℕ} (ha : 12 ≤ a)
    (ht : ((a : ℝ)+1)^2/3 ≤ T n) (h : S a n ^ 3 = S (3*a+1) n) : False := by
  have ha' : 12 ≤ (a : ℝ) := by exact_mod_cast ha
  exact obstruction ha' (window ha' ht
    (show cost a = (a:ℝ)*(a+1)/6 by rfl)
    (show cost (3*a+1) = (3*(a:ℝ)+1)*(3*a+2)/6 by unfold cost; push_cast; ring)
    (relation h) (normalized (by omega) _) (normalized (by omega) _))

-- Below the midpoint range, compare successive increments directly.
-- Before k, the power sum is at most k^(a+1)/(a+1).
lemma tangent (a k : ℕ) : k^(a+1)+(a+1)*k^a ≤ (k+1)^(a+1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h := Nat.mul_le_mul_right (k+1) ih
    rw [pow_succ (k+1) (a+1), pow_succ k (a+1), pow_succ k a] at *
    nlinarith only [h, Nat.zero_le ((a+1)*k^a)]

lemma previous (a n : ℕ) : (a+1)*S a n ≤ (n+1)^(a+1) := by
  induction n with
  | zero => simp [S]
  | succ n ih =>
    rw [S_succ, mul_add]
    exact (Nat.add_le_add_right ih _).trans (tangent a (n+1))

lemma coefficient {k A : ℕ} (hk : 2 ≤ k) (hA : 13 ≤ A) (h : 6*k ≤ A^2) :
    3*k^2 + 3*k*A + A^2 < k*A^2 := by
  have hp : 12*A < A^2 := by nlinarith
  by_cases h4 : 4 ≤ k
  · nlinarith only [Nat.mul_le_mul_left k h,
      Nat.mul_lt_mul_of_pos_left hp (show 0 < k by omega), Nat.mul_le_mul_right (A^2) h4]
  · interval_cases k <;> nlinarith

lemma inc {k A p z : ℕ} (hk : 2 ≤ k) (hA : 13 ≤ A) (h : 6*k ≤ A^2)
    (hp : A*p ≤ k*z) (hz : 0 < z) :
    (p+z)^3 < p^3 + k*z^3 := by
  have hq : 3*p^2+3*p*z+z^2 < k*z^2 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (A^2))
    nlinarith only [Nat.pow_le_pow_left hp 2, Nat.mul_le_mul_right (A*z) hp,
      Nat.mul_lt_mul_of_pos_right (coefficient hk hA h) (show 0 < z^2 by positivity)]
  nlinarith only [Nat.mul_lt_mul_of_pos_right hq hz]

lemma before {a n : ℕ} (ha : 12 ≤ a) (hn : 2 ≤ n) (ht : 6*n ≤ (a+1)^2) :
    (S a n)^3 < S (3*a+1) n := by
  induction n, hn using Nat.le_induction with
  | base =>
    have hp := previous a 1
    rw [pow_succ'] at hp
    have hi := inc (show 2 ≤ 1+1 by decide) (by omega) ht hp (by positivity)
    rw [show 2 = 1+1 by rfl, S_succ, S_succ (3*a+1), pow_succ' (1+1) (3*a),
      Nat.mul_comm 3 a, pow_mul]
    simpa [S] using hi
  | succ n hn ih =>
    have hp := previous a n
    rw [pow_succ'] at hp
    have hi := inc (by omega) (by omega) ht hp (by positivity)
    rw [S_succ, S_succ (3*a+1), pow_succ' (n+1) (3*a),
      show (n+1)^(3*a) = ((n+1)^a)^3 by rw [Nat.mul_comm 3 a, pow_mul]]
    exact hi.trans (Nat.add_lt_add_right (ih (by omega)) _)

-- For the eleven small exponents, check both sums successively with
-- natural-number arithmetic in the kernel.
def sweep (a : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | r+1, k, p, q =>
    let s := p + (k+1)^a
    let u := q + (k+1)^(3*a+1)
    (s^3 != u) && sweep a r (k+1) s u

lemma sweep_sound (a r k : ℕ) (h : sweep a r k (S a k) (S (3*a+1) k) = true) :
    ∀ n, k < n → n ≤ k+r → (S a n)^3 ≠ S (3*a+1) n := by
  induction r generalizing k with
  | zero => omega
  | succ r ih =>
    rw [sweep, ← S_succ, ← S_succ, Bool.and_eq_true] at h
    intro n hn hn'
    by_cases he : n = k+1
    · subst n
      exact bne_iff_ne.mp h.1
    · exact ih (k+1) h.2 n (by omega) (by omega)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
lemma short {a : ℕ} (hp : 1 ≤ a) (ha : a ≤ 11) :
    sweep a ((a+1)^3) 1 1 1 = true := by
  interval_cases a <;> decide +kernel

lemma smallExponent {a n : ℕ} (ha : 1 ≤ a) (ha' : a ≤ 11)
    (hn : 2 ≤ n) (hn' : n ≤ (a+1)^3) :
    (S a n)^3 ≠ S (3*a+1) n := by
  apply sweep_sound a ((a+1)^3) 1 _ n (by omega) (by omega)
  simpa [S] using short ha ha'

-- A telescoping lower bound on the first sum suffices to make the
-- small-exponent check finite.
lemma end_tangent (a k : ℕ) : (k+1)^(a+1) ≤ k^(a+1)+(a+1)*(k+1)^a := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h := Nat.mul_le_mul_right k ih
    rw [pow_succ k (a+1), pow_succ (k+1) (a+1), pow_succ (k+1) a] at *
    nlinarith only [h, Nat.zero_le ((a+1)*(k+1)^a)]

lemma lower_sum (a n : ℕ) : n^(a+1) ≤ (a+1)*S a n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [S_succ, mul_add]
    exact (end_tangent a n).trans (Nat.add_le_add_right ih _)

lemma size {a n : ℕ} (hn : 2 ≤ n) (h : (S a n)^3 = S (3*a+1) n) :
    n ≤ (a+1)^3 := by
  have h₁ := Nat.pow_le_pow_left (lower_sum a n) 3
  rw [mul_pow,h,← pow_mul,show (a+1)*3=3*a+1+2 by omega,pow_add] at h₁
  have h₂ : S (3*a+1) n ≤ n * n^(3*a+1) := by
    unfold S
    convert! sum_le_card_nsmul (Icc 1 n) (fun k : ℕ => k^(3*a+1)) (n^(3*a+1))
      (fun k hk => Nat.pow_le_pow_left (mem_Icc.mp hk).2 _) using 1
    simp [Nat.card_Icc]
  have hp : 0 < n*n^(3*a+1) := by
    have : 0 < n := by omega
    positivity
  apply Nat.le_of_mul_le_mul_right _ hp
  nlinarith only [h₁,Nat.mul_le_mul_left ((a+1)^3) h₂]

theorem no_cube {a n : ℕ} (ha : 0 < a) (hn : 2 ≤ n) :
    (S a n)^3 ≠ S (3*a+1) n := by
  intro h
  by_cases h₁ : a ≤ 11
  · exact smallExponent ha h₁ hn (size hn h) h
  by_cases h₂ : 6*n ≤ (a+1)^2
  · exact (before (by omega) hn h₂).ne h
  apply large (by omega) _ h
  have h₃ : ((a : ℝ)+1)^2 < 6*n := by exact_mod_cast (lt_of_not_ge h₂)
  unfold T
  linarith

end CubePowers

theorem OMA.solution : OMA.R_mo_144208_R1_H4_R2.H2 := by
  intro a n ha hn _ _
  exact CubePowers.no_cube ha (by omega : 2 ≤ n)
