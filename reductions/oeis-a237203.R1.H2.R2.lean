import OMAReductions.R_oeis_a237203_R1

/-!
Credit: @ihor-sokoliuk. Write a pair of positive summands as d*x and d*y
with x,y coprime. Its square test then depends on d only through the primes
of x*y that d absorbs. A dyadic descent suffices for the logarithmic bound.
-/

namespace OMA.R_oeis_a237203_R1_H2_R2

open OMA.S_oeis_a237203

/-- The exact square test for a multiple and its base. -/
def H1 : Prop :=
  ∀ d m : ℕ, 0 < d → 0 < m →
    (IsSquare (d.totient * (d*m).totient) ↔
      IsSquare (m * ∏ p ∈ m.primeFactors \ d.primeFactors, p*(p-1)))

/-- A sufficient descent, using integers only. A witness outside the
dyadic bound needs any smaller witness, with possibly different scale.
A separate argument has already dealt with every short divisor witness.
No existence assumption is made for integers with no witnesses. -/
def H2 : Prop :=
  ∀ d x y : ℕ, 0 < d → 0 < x → x < y → Nat.Coprime x y →
    let n := d*(x+y)
    3000 < n →
    (∀ e m : ℕ, 0 < e → 1 < m → n = e*(1+m) → e ≤ 64*(1+m) →
      ¬ IsSquare (m * ∏ p ∈ m.primeFactors \ e.primeFactors, p*(p-1))) →
    IsSquare (x*y * ∏ p ∈ (x*y).primeFactors \ d.primeFactors, p*(p-1)) →
    4*(x+y)*(Nat.log 2 (2*n))^2 < 9*d*x^2 →
    ∃ e u v : ℕ, 0 < e ∧ 0 < u ∧ u < v ∧ Nat.Coprime u v ∧ n = e*(u+v) ∧
      e*u < d*x ∧ IsSquare (u*v * ∏ p ∈ (u*v).primeFactors \ e.primeFactors, p*(p-1))

lemma scaled {d x y : ℕ} (hd : 0 < d) (h : Nat.Coprime x y) :
    (d*x).totient * (d*y).totient = d.totient * (d*(x*y)).totient := by
  have a := Nat.totient_gcd_mul_totient_mul (d*x) (d*y)
  have b := Nat.totient_gcd_mul_totient_mul d (d*(x*y))
  rw [Nat.gcd_mul_left, h.gcd_eq_one, mul_one, show d*x*(d*y) = d*(d*(x*y)) by ring] at a
  rw [Nat.gcd_eq_left (dvd_mul_right d (x*y))] at b
  exact Nat.eq_of_mul_eq_mul_right hd (a.symm.trans b)

lemma criterion (test : H1) {d x y : ℕ} (hd : 0 < d) (hx : 0 < x)
    (hy : x < y) (co : Nat.Coprime x y) :
    IsSquare ((d*x).totient * (d*y).totient) ↔
    IsSquare (x*y * ∏ p ∈ (x*y).primeFactors \ d.primeFactors, p*(p-1)) := by
  rw [scaled hd co]
  exact test d (x*y) hd (Nat.mul_pos hx (hx.trans hy))

lemma primitive {k n : ℕ} (hk : 0 < k) (hs : 2*k < n) :
    ∃ d x y : ℕ, 0 < d ∧ 0 < x ∧ x < y ∧ Nat.Coprime x y ∧
      n = d*(x+y) ∧ k = d*x ∧ n-k = d*y := by
  let d := Nat.gcd k (n-k)
  let x := k/d
  let y := (n-k)/d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hk
  have h₁ : k = d*x := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have h₂ : n-k = d*y := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  have hx : 0 < x := Nat.pos_of_mul_pos_left (show 0 < d*x by omega)
  have lt : x < y := Nat.lt_of_mul_lt_mul_left (show d*x < d*y by omega)
  refine ⟨d, x, y, hd, hx, lt, Nat.coprime_div_gcd_div_gcd hd, ?_, h₁, h₂⟩
  rw [mul_add]
  omega

lemma witness {n d x y : ℕ} (hn : n = d*(x+y)) (hd : 0 < d) (hx : 0 < x)
    (hy : x < y) (sq : IsSquare ((d*x).totient * (d*y).totient)) : a n ≤ d*x := by
  apply Nat.sInf_le
  have lt := Nat.mul_lt_mul_of_pos_left hy hd
  rw [mul_add] at hn
  exact ⟨Nat.mul_pos hd hx, by omega, by rwa [show n-d*x = d*y by omega]⟩

lemma dyadic {n k : ℕ} (hn : 3000 < n)
    (hk : 9*k^2 ≤ 4*n*(Nat.log 2 (2*n))^2) :
    (k : ℝ) < Real.sqrt n * Real.log (2*n) := by
  let L := Nat.log 2 (2*n)
  have hn' : 0 < n := by omega
  have pos : 0 < L := (Nat.le_log_iff_pow_le (by decide : 1 < 2)
    (show 2*n ≠ 0 by omega)).mpr (by simp; omega)
  have low : (2 : ℝ)^L ≤ 2*n := by
    exact_mod_cast Nat.pow_log_le_self 2 (show 2*n ≠ 0 by omega)
  have log := Real.log_le_log (by positivity) low
  rw [Real.log_pow] at log
  have strict : 2*(L : ℝ) < 3 * Real.log (2*n) := by
    have bound : (2 : ℝ) < 3*Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith [mul_lt_mul_of_pos_left bound (Nat.cast_pos (α := ℝ) |>.mpr pos)]
  have realhk : 9*(k : ℝ)^2 ≤ 4*(n : ℝ)*(L : ℝ)^2 := by exact_mod_cast hk
  have width : 3*(k : ℝ) ≤ 2*Real.sqrt n*L := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  nlinarith [mul_lt_mul_of_pos_left strict (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn'))]

/-- Every positive pair with d*x² ≤ 64*(x+y) is inside the dyadic bound
throughout the tail, since the dyadic logarithm is at least twelve. -/
lemma short_pair {n d x y : ℕ} (hn : 3000 < n) (sum : n = d*(x+y))
    (short : d*x^2 ≤ 64*(x+y)) (small : a n ≤ d*x) :
    9*(a n)^2 ≤ 4*n*(Nat.log 2 (2*n))^2 := by
  have low : 12 ≤ Nat.log 2 (2*n) :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (show 2*n ≠ 0 by omega)).mpr (by
      norm_num
      omega)
  calc
    _ ≤ 9*(d*x)^2 := by gcongr
    _ = 9*d*(d*x^2) := by ring
    _ ≤ 9*d*(64*(x+y)) := Nat.mul_le_mul_left _ short
    _ = 4*n*12^2 := by rw [sum]; ring
    _ ≤ _ := by gcongr

/-- A complete family of sufficient support conditions. The product of the
primitive summands can have any square factor supported by the scale and
a remaining factor coprime to the scale whose totient is square. -/
lemma supported (test : H1) {n d x y t s : ℕ} (hn : 3000 < n)
    (sum : n = d*(x+y)) (hd : 0 < d) (hx : 0 < x) (hy : x < y)
    (co : Nat.Coprime x y) (short : d*x^2 ≤ 64*(x+y))
    (shape : x*y = t^2*s) (sub : t.primeFactors ⊆ d.primeFactors)
    (disj : Nat.Coprime s d) (sq : IsSquare s.totient) :
    a n ≤ d*x ∧ (a n : ℝ) < Real.sqrt n * Real.log (2*n) := by
  have pos : 0 < t^2*s := shape ▸ Nat.mul_pos hx (hx.trans hy)
  have ps : 0 < s := Nat.pos_of_mul_pos_left pos
  have supp : (x*y).primeFactors \ d.primeFactors = s.primeFactors := by
    rw [shape, Nat.primeFactors_mul (Nat.pos_of_mul_pos_right pos).ne' ps.ne',
      Nat.primeFactors_pow_succ]
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun h => h.1.resolve_left (fun hp => h.2 (sub hp)),
      fun hp => ⟨Or.inr hp, Finset.disjoint_left.mp disj.disjoint_primeFactors hp⟩⟩
  have base := (test 1 s (by decide) ps).mp (by simpa using sq)
  simp only [Nat.primeFactors_one, Finset.sdiff_empty] at base
  have small : a n ≤ d*x := by
    apply witness sum hd hx hy
    apply (criterion test hd hx hy co).mpr
    rw [supp, shape, mul_assoc]
    exact (IsSquare.sq _).mul base
  exact ⟨small, dyadic hn (short_pair hn sum short small)⟩

/-- In particular k=t works for n=t*(1+t²), with no primality restriction. -/
lemma cubic (test : H1) (t : ℕ) (ht : 1 < t) (hn : 3000 < t*(1+t^2)) :
    a (t*(1+t^2)) ≤ t ∧
    (a (t*(1+t^2)) : ℝ) < Real.sqrt (t*(1+t^2) : ℕ) * Real.log (2*(t*(1+t^2) : ℕ)) := by
  have h := supported (n := t*(1+t^2)) (d := t) (x := 1) (y := t^2) (t := t) (s := 1)
    test hn rfl (by omega) (by decide) (by nlinarith) (by simp) (by nlinarith)
    (by simp) (by exact Finset.Subset.refl _) (by simp) (by simp)
  simpa only [mul_one] using h

lemma integer_bound (test : H1) (descend : H2) (n : ℕ) (hn : 3000 < n) :
    9*(a n)^2 ≤ 4*n*(Nat.log 2 (2*n))^2 := by
  let A := {k : ℕ | 0 < k ∧ 2*k < n ∧ IsSquare (k.totient * (n-k).totient)}
  by_cases h : A.Nonempty
  · have mem : a n ∈ A := Nat.sInf_mem h
    obtain ⟨hk, hs, sq⟩ := mem
    obtain ⟨d,x,y,hd,hx,hy,co,sum,left,right⟩ := primitive hk hs
    rw [right, left] at sq
    have good := (criterion test hd hx hy co).mp sq
    by_contra! bad
    have big : 4*(x+y)*(Nat.log 2 (2*n))^2 < 9*d*x^2 := by
      apply Nat.lt_of_mul_lt_mul_left (a := d)
      calc
        d * (4*(x+y)*(Nat.log 2 (2*n))^2) = 4*n*(Nat.log 2 (2*n))^2 := by rw [sum]; ring
        _ < 9*(a n)^2 := bad
        _ = d * (9*d*x^2) := by rw [left]; ring
    have excluded : ∀ e m : ℕ, 0 < e → 1 < m → n = e*(1+m) → e ≤ 64*(1+m) →
        ¬ IsSquare (m * ∏ p ∈ m.primeFactors \ e.primeFactors, p*(p-1)) := by
      intro e m he hm eq le hit
      have hit' := (test e m he (by omega)).mpr hit
      have out := witness eq he (by decide) hm (by simpa only [mul_one] using hit')
      exact bad.not_ge (short_pair hn eq (by simpa using le) out)
    have step := descend d x y hd hx hy co
    dsimp only at step
    rw [← sum] at step
    obtain ⟨e,u,v,he,hu,hv,co',sum',small,sq'⟩ := step hn excluded good big
    have next := witness sum' he hu hv ((criterion test he hu hv co').mpr sq')
    omega
  · have empty : A = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    change 9*(sInf A)^2 ≤ _
    simp [empty]

theorem main : H1 → H2 → OMA.R_oeis_a237203_R1.H2 := by
  intro test descend n hn
  exact dyadic hn (integer_bound test descend n hn)

end OMA.R_oeis_a237203_R1_H2_R2
