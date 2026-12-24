import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R3_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @para1lel
-- The multiplicative mean lemma below is due to @AndrewRegnier (LTS Wiki).
/-
The (37,43) leaf at exponent six. We do not assume that proper divisors are deficient.

1. Starting from 18225, extend the attainable proper divisor subset sums
through the interval [23,D(n)-23], where D(n) is the sum of the proper
divisors. Adjoining p uses p times old divisors plus a bounded residue
representative made of divisors of the p-free part. Complements suffice
for the upper half. Excess D(n)-n is then one of 2,7,11,22.

2. Track the ratio of n to 18225 * 37 * 43 * P, with P the product of
the five tail primes. At a ratio of at least 1200 their geometric mean
is below 130, forcing excess above 22 by the multiplicative mean below.
Divisibility of sigma by 3 also immediately excludes the four excesses.

3. In the other cases 37 and 43 occur once, the power of 5 is 2, 4 or 6,
and at most one tail prime is squared. Since 44 divides sigma while 11
does not divide n, the excess must be 2. A square in the tail gives the
wrong residue of sigma at 3. Thus every tail exponent equals 1.

4. For the first two tail primes x and y, write n = A*x*y*z and let B
be sigma(A). Both x and y are 1 modulo 6. The sum of divisors gives
4*B*(x+1)*(y+1) dividing A*x*y*z + 1. The size bound cuts x below 511
and y below 865. A small Euclidean-algorithm certificate rules out the
bounded congruence for every admissible x,y without searching the last
three primes.

Adapt my earlier exponent-six (43,61) case and exponent-six seed.
The congruence test comes from the earlier (41,61) branch credited below.
See Fang, arXiv:2207.12906, for the original computational bound.
-/

namespace W363743

open Finset Nat ArithmeticFunction

def D (n : ℕ) : ℕ := ∑ d ∈ n.properDivisors, d

def Rep (s : Finset ℕ) (x : ℕ) : Prop :=
  ∃ t ⊆ s, ∑ j ∈ t, j = x

def Span (s : Finset ℕ) (b : ℕ) : Prop :=
  ∀ x : ℕ, 23 ≤ x → x ≤ b → Rep s x

structure Good (n : ℕ) : Prop where
  base : 18225 ≤ n
  large : 4 * n ≤ 5 * D n
  middle : ∀ x : ℕ, 23 ≤ x → x + 23 ≤ D n → Rep n.properDivisors x

lemma sig (n : ℕ) : (sigma 1) n = D n + n :=
  (sigma_one_apply n).trans sum_divisors_eq_sum_properDivisors_add_self

lemma stepSpan {s : Finset ℕ} {b : ℕ} (hs : Span s b) (d : ℕ)
    (hd : d ∉ s) (h : d + 22 ≤ b) : Span (insert d s) (b + d) := by
  intro x lo hi
  by_cases t : x ≤ b
  · obtain ⟨u, hu, rfl⟩ := hs x lo t
    exact ⟨_, hu.trans (subset_insert _ _), rfl⟩
  obtain ⟨u, hu, he⟩ := hs (x - d) (by omega) (by omega)
  refine ⟨insert d u, insert_subset_insert d hu, ?_⟩
  rw [sum_insert (show d ∉ u from fun a => hd (hu a)), he]
  omega

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma seedSpan : Span {45,27,25,15,9,5,3,1} 107 := by
  have c : ∀ x ∈ Icc (23 : ℕ) 107,
      ∃ t ∈ ({45,27,25,15,9,5,3,1} : Finset ℕ).powerset, ∑ j ∈ t, j = x := by
    decide +kernel
  intro x lo hi
  obtain ⟨t, ht, h⟩ := c x (mem_Icc.mpr ⟨lo, hi⟩)
  exact ⟨t, mem_powerset.mp ht, h⟩

lemma sig3 : (sigma 1) (3^6) = 1093 := by
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
  decide

lemma sig18225 : (sigma 1) 18225 = 33883 := by
  rw [show (18225 : ℕ) = 3^6 * 5^2 by decide]
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^6) (5^2)),
      sig3, sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
  decide

lemma good18225 : Good 18225 := by
  have hv := sig18225
  rw [sig] at hv
  refine ⟨le_rfl, by omega, ?_⟩
  have s := seedSpan
  have s := stepSpan s 75 (by decide) (by decide)
  have s := stepSpan s 81 (by decide) (by decide)
  have s := stepSpan s 135 (by decide) (by decide)
  have s := stepSpan s 225 (by decide) (by decide)
  have s := stepSpan s 243 (by decide) (by decide)
  have s := stepSpan s 405 (by decide) (by decide)
  have s := stepSpan s 675 (by decide) (by decide)
  have s := stepSpan s 1215 (by decide) (by decide)
  have s := stepSpan s 2025 (by decide) (by decide)
  have s := stepSpan s 729 (by decide) (by decide)
  have s := stepSpan s 3645 (by decide) (by decide)
  have s := stepSpan s 6075 (by decide) (by decide)
  intro x lo hi
  obtain ⟨t, ht, eq⟩ := s x lo (by omega)
  refine ⟨t, ht.trans ?_, eq⟩
  intro d hd
  rw [mem_properDivisors]
  simp only [mem_insert, mem_singleton] at hd
  rcases hd with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst d <;> decide

lemma repRestrict {n m x : ℕ} (hm : n ∣ m) (hm0 : 0 < m)
    (h : Rep n.properDivisors x) : Rep m.properDivisors x := by
  obtain ⟨t, ht, he⟩ := h
  refine ⟨t, ?_, he⟩
  intro i hi
  obtain ⟨d, l⟩ := mem_properDivisors.mp (ht hi)
  exact mem_properDivisors.mpr ⟨d.trans hm, l.trans_le (le_of_dvd hm0 hm)⟩

lemma flipRep {m x : ℕ} (hx : x ≤ D m)
    (h : Rep m.properDivisors (D m - x)) : Rep m.properDivisors x := by
  obtain ⟨t, ht, he⟩ := h
  refine ⟨_, sdiff_subset (s := m.properDivisors) (t := t), ?_⟩
  have A := sum_sdiff (f := fun i : ℕ => i) ht
  change _ + _ = D m at A
  omega

lemma stepRep {n b p x y : ℕ} (hp : Nat.Prime p) (hb : p.Coprime b)
    (hb' : b ∣ n) (hn : 0 < n)
    (hx : Rep n.properDivisors x) (hy : Rep b.divisors y) :
    Rep (n*p).properDivisors (p*x+y) := by
  obtain ⟨r, hr, rfl⟩ := hx
  obtain ⟨t, ht, rfl⟩ := hy
  have dis : Disjoint (r.image (p*·)) t := by
    rw [disjoint_left]
    intro i hi hi'
    obtain ⟨z, _, rfl⟩ := mem_image.mp hi
    exact hp.coprime_iff_not_dvd.mp hb
      ((dvd_mul_right p z).trans (mem_divisors.mp (ht hi')).1)
  refine ⟨r.image (p*·) ∪ t, union_subset ?_ ?_, ?_⟩
  · show r.image (p*·) ⊆ _
    intro i hi
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hi
    obtain ⟨dz, lz⟩ := mem_properDivisors.mp (hr hz)
    rw [mul_comm n, mem_properDivisors]
    exact ⟨mul_dvd_mul_left p dz, Nat.mul_lt_mul_of_pos_left lz hp.pos⟩
  · show t ⊆ _
    intro i hi
    have dd := (mem_divisors.mp (ht hi)).1.trans hb'
    exact mem_properDivisors.mpr ⟨dd.trans (dvd_mul_right _ _),
      (le_of_dvd hn dd).trans_lt (lt_mul_of_one_lt_right hn hp.one_lt)⟩
  · rw [sum_union dis, sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h),
        Finset.mul_sum]

lemma sigPow {p : ℕ} (hp : Nat.Prime p) (e : ℕ) :
    (sigma 1) (p^(e+1)) = p * (sigma 1) (p^e) + 1 := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
      sum_range_succ', Finset.mul_sum]
  simp only [pow_succ', pow_zero]

lemma sigGrowth {n b p e : ℕ} (hp : Nat.Prime p) (hb : p.Coprime b)
    (he : n = b * p^e) :
    D (n*p) = p * D n + (sigma 1) b := by
  have hv : (sigma 1) (n*p) = p * (sigma 1) n + (sigma 1) b := by
    rw [he, mul_assoc, ← pow_succ,
        isMultiplicative_sigma.map_mul_of_coprime (hb.symm.pow_right (e+1)),
        isMultiplicative_sigma.map_mul_of_coprime (hb.symm.pow_right e), sigPow hp]
    ring
  rw [sig, sig n] at hv
  nlinarith

lemma sigDvd {b n : ℕ} (h : b ∣ n) (hn : 0 < n) : (sigma 1) b ≤ (sigma 1) n := by
  rw [sigma_one_apply, sigma_one_apply]
  exact sum_le_sum_of_subset (divisors_subset_of_dvd hn.ne' h)

def Tile (p b : ℕ) : Prop :=
  ∀ x : ℕ, 24*p+23 ≤ x → ∃ z y, x = p*z+y ∧ y ≤ p+23 ∧ Rep b.divisors y

lemma goodStep {n b p e : ℕ} (hp : Nat.Prime p) (h5 : 5 ≤ p) (hb : p.Coprime b)
    (he : n = b * p^e) (hn : Good n) (big : 24*p+46 ≤ D n)
    (tile : Tile p b) : Good (n*p) := by
  have B := hn.base
  have hn0 : 0 < n := by omega
  have L := hn.large
  have dg := sigGrowth hp hb he
  have bd : b ∣ n := he.symm ▸ dvd_mul_right b (p^e)
  have H := sigDvd bd hn0
  rw [sig n] at H
  have N := Nat.le_mul_of_pos_right n hp.pos
  have grow : D n ≤ D (n*p) := by
    have := Nat.le_mul_of_pos_left (D n) hp.pos
    omega
  have G : D (n*p) + 46*p ≤ 2 * (p * D n) := by
    have h2 := Nat.mul_le_mul_right (D n - 46) h5
    have h3 : p * (D n - 46) + 46*p = p*D n := by
      rw [mul_comm 46, ← mul_add, Nat.sub_add_cancel (by omega)]
    omega
  have low : ∀ x, 23 ≤ x → 2*x ≤ D (n*p) → Rep (n*p).properDivisors x := by
    intro x l u
    by_cases small : x + 23 ≤ D n
    · exact repRestrict (dvd_mul_right n p) (by omega) (hn.middle x l small)
    obtain ⟨z,y,eq,hy,ty⟩ := tile x (by omega)
    have zl : 23 ≤ z := by
      by_contra! hz
      have := Nat.mul_le_mul_left p (show z ≤ 22 by omega)
      omega
    have zu : z + 23 ≤ D n := by
      apply Nat.le_of_mul_le_mul_left _ hp.pos
      rw [mul_add]
      omega
    rw [eq]
    exact stepRep hp hb bd hn0 (hn.middle z zl zu) ty
  refine ⟨by omega, ?_, ?_⟩
  · have := Nat.mul_le_mul_left p L
    nlinarith
  intro x l u
  by_cases sm : 2*x ≤ D (n*p)
  · exact low x l sm
  exact flipRep (by omega) (low _ (by omega) (by omega))

lemma tileLarge {p b : ℕ} (hp : 5 ≤ p) (hb : Good b)
    (hb' : 24*p + 46 ≤ D b) : Tile p b := by
  intro x lo
  have h := Nat.mod_lt (x-23) (show 0 < p by omega)
  refine ⟨(x-23)/p, (x-23)%p+23, ?_, by omega, ?_⟩
  · have := Nat.div_add_mod (x-23) p
    omega
  obtain ⟨s, hs, e⟩ := hb.middle ((x-23)%p+23) (by omega) (by omega)
  exact ⟨s, hs.trans Nat.properDivisors_subset_divisors, e⟩

lemma tileSmall : Tile 5 (3^6) := by
  intro x lo
  have h := Nat.mod_lt x (by decide : 0 < 5)
  have e := Nat.div_add_mod x 5
  have aux (s : Finset ℕ) (z : ℕ) (h : ∀ d ∈ s, d ∣ 3^6)
      (h' : ∑ j ∈ s, j = z) : Rep (3^6 : ℕ).divisors z :=
    ⟨s, fun i hi => mem_divisors.mpr ⟨h i hi, by decide⟩, h'⟩
  interval_cases x % 5
  · exact ⟨x/5, 0, by omega, by decide, aux ∅ _ (by decide) (by decide)⟩
  · exact ⟨x/5, 1, by omega, by decide, aux {1} _ (by decide) (by decide)⟩
  · exact ⟨x/5 - 2, 12, by omega, by decide, aux {3,9} _ (by decide) (by decide)⟩
  · exact ⟨x/5, 3, by omega, by decide, aux {3} _ (by decide) (by decide)⟩
  · exact ⟨x/5, 4, by omega, by decide, aux {1,3} _ (by decide) (by decide)⟩

lemma goodFive {b : ℕ} (hb : 2 ≤ b) : Good (3^6 * 5^b) := by
  induction b, hb using Nat.le_induction with
  | base =>
    rw [show (3:ℕ)^6 * 5^2 = 18225 by decide]
    exact good18225
  | succ b _ ih =>
    rw [pow_succ 5 b, ← mul_assoc]
    have l := ih.large
    have h := ih.base
    exact goodStep (by decide) le_rfl (by decide : Nat.Coprime 5 (3^6))
      (e := b) rfl ih (by omega) tileSmall

lemma extend {p b : ℕ} (hp : Nat.Prime p) (h5 : 5 ≤ p) (hb : p.Coprime b)
    (hg : Good b) (big : 24*p+46 ≤ D b) (e : ℕ) : Good (b * p^e) := by
  induction e with
  | zero => simpa using hg
  | succ e ih =>
    rw [pow_succ, ← mul_assoc]
    apply goodStep hp h5 hb (e := e) rfl ih _ (tileLarge h5 hg big)
    by_cases hz : e = 0
    · simpa [hz] using big
    have l := ih.large
    have h := hg.base
    have c : 18225*p ≤ b*p^e := Nat.mul_le_mul h (Nat.le_self_pow hz _)
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e4c44277e4b78c5dd82c9318493a8994fb840871/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H3.R1.H2.R1.H1.lean#L9288-L9366 (via LTS Wiki)
theorem fang_multiplicative_mean {qs : List ℕ} {z : ℕ}
    (hprod : qs.prod ≤ z ^ qs.length) :
    (z + 1) ^ qs.length * qs.prod ≤ z ^ qs.length * (qs.map (· + 1)).prod := by
  by_cases hn : qs.length = 0
  · simp [List.length_eq_zero_iff.mp hn]
  let q (i : Fin qs.length) : ℝ := qs[i.val]
  let P : ℝ := ∏ i : Fin qs.length, q i
  let D : ℝ := ∏ i : Fin qs.length, (q i + 1)
  let w : ℝ := (qs.length : ℝ)⁻¹
  let p : ℝ := P ^ w
  let d : ℝ := D ^ w
  have hq (i : Fin qs.length) : 0 ≤ q i := Nat.cast_nonneg _
  have hq1 (i : Fin qs.length) : 0 < q i + 1 :=
    add_pos_of_nonneg_of_pos (hq i) zero_lt_one
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun i _ => hq i
  have hD0 : 0 < D := Finset.prod_pos fun i _ => hq1 i
  have hd0 : 0 < d := Real.rpow_pos_of_pos hD0 w
  have hw0 : 0 ≤ w := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hw : (∑ _i : Fin qs.length, w) = 1 := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, w]
      using mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn : (qs.length : ℝ) ≠ 0)
  have mean_le (f : Fin qs.length → ℝ) (hf : ∀ i, 0 ≤ f i) :
      (∏ i, f i) ^ w ≤ ∑ i, w * f i := by
    rw [← Real.finsetProd_rpow Finset.univ f (fun i _ => hf i)]
    exact Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => w) f
      (fun _ _ => hw0) hw (fun i _ => hf i)
  have hratio := mean_le (fun i => q i / (q i + 1))
    (fun i => div_nonneg (hq i) (hq1 i).le)
  have hcomplement := mean_le (fun i => 1 / (q i + 1))
    (fun i => div_nonneg zero_le_one (hq1 i).le)
  rw [Finset.prod_div_distrib, Real.div_rpow hP0 hD0.le] at hratio
  rw [Finset.prod_div_distrib, Finset.prod_const_one, Real.div_rpow zero_le_one hD0.le,
    Real.one_rpow] at hcomplement
  have hsum :
      (∑ i : Fin qs.length, w * (q i / (q i + 1))) +
        (∑ i : Fin qs.length, w * (1 / (q i + 1))) = 1 := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _i : Fin qs.length, w := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← mul_add, ← add_div, div_self (hq1 i).ne', mul_one]
      _ = 1 := hw
  have hmean : p + 1 ≤ d := by
    rw [← one_mul d, ← div_le_iff₀ hd0, add_div]
    exact (add_le_add hratio hcomplement).trans_eq hsum
  have hP : P = (qs.prod : ℝ) := by
    change (∏ i : Fin qs.length, (qs[i.val] : ℝ)) = _
    rw [← Nat.cast_prod (fun i : Fin qs.length => qs[i.val]) Finset.univ,
      Fin.prod_univ_getElem]
  have hD : D = ((qs.map Nat.succ).prod : ℝ) := by
    let shifted (i : Fin qs.length) : ℕ := qs[i.val].succ
    have hshifted : (∏ i, shifted i) = (qs.map Nat.succ).prod :=
      Fin.prod_univ_fun_getElem qs Nat.succ
    calc
      D = ∏ i, (shifted i : ℝ) := by simp only [D, shifted, q, Nat.cast_succ]
      _ = ((∏ i, shifted i) : ℕ) := (Nat.cast_prod shifted Finset.univ).symm
      _ = ((qs.map Nat.succ).prod : ℝ) := congrArg (fun x : ℕ => (x : ℝ)) hshifted
  have hz0 : 0 ≤ (z : ℝ) := Nat.cast_nonneg _
  have hPz : P ≤ (z : ℝ) ^ qs.length := by
    rw [hP]
    exact_mod_cast hprod
  have hpz : p ≤ (z : ℝ) := by
    calc
      p ≤ ((z : ℝ) ^ qs.length) ^ w := Real.rpow_le_rpow hP0 hPz hw0
      _ = (z : ℝ) := Real.pow_rpow_inv_natCast hz0 hn
  have hlinear : ((z : ℝ) + 1) * p ≤ (z : ℝ) * d := by
    calc
      ((z : ℝ) + 1) * p = (z : ℝ) * p + p := by rw [add_mul, one_mul]
      _ ≤ (z : ℝ) * p + z := add_le_add_right hpz _
      _ = (z : ℝ) * (p + 1) := by rw [mul_add, mul_one]
      _ ≤ (z : ℝ) * d := mul_le_mul_of_nonneg_left hmean hz0
  have hpowered := pow_le_pow_left₀
    (mul_nonneg (add_nonneg hz0 zero_le_one) (Real.rpow_nonneg hP0 w)) hlinear qs.length
  change (((z : ℝ) + 1) * (P ^ (qs.length : ℝ)⁻¹)) ^ qs.length ≤
    ((z : ℝ) * (D ^ (qs.length : ℝ)⁻¹)) ^ qs.length at hpowered
  rw [mul_pow, mul_pow, Real.rpow_inv_natCast_pow hP0 hn,
    Real.rpow_inv_natCast_pow hD0.le hn, hP, hD] at hpowered
  exact_mod_cast hpowered

/-- Either sigma is a multiple of 3, or the ratio sigma(n)/n dominates
the ratio s/m by scaling a concrete divisor m of n. -/
def Track (n m s : ℕ) : Prop :=
  3 ∣ (sigma 1) n ∨ ∃ k : ℕ, 0 < k ∧ n = m*k ∧ s*k ≤ (sigma 1) n

lemma Track.mul {n m s n' m' s' : ℕ} (a : Track n m s) (b : Track n' m' s')
    (hc : n'.Coprime n) : Track (n*n') (m*m') (s*s') := by
  unfold Track
  rw [isMultiplicative_sigma.map_mul_of_coprime hc.symm]
  rcases a with a|⟨x,hx,hx',hx''⟩
  · exact Or.inl (dvd_mul_of_dvd_left a _)
  rcases b with b|⟨y,hy,hy',hy''⟩
  · exact Or.inl (dvd_mul_of_dvd_right b _)
  refine Or.inr ⟨x*y, mul_pos hx hy, by rw [hx',hy'];ring, ?_⟩
  rw [mul_mul_mul_comm]
  exact Nat.mul_le_mul hx'' hy''

lemma unitTrack (n : ℕ) : Track n n ((sigma 1) n) := Or.inr ⟨1, by decide, by simp, by simp⟩

lemma trackPow {p : ℕ} (hp : Nat.Prime p) {e i : ℕ} (he : i ≤ e) :
    Track (p^e) (p^i) ((sigma 1) (p^i)) := by
  have h : ∃ k : ℕ, 0 < k ∧ p^e = p^i*k ∧ (sigma 1) (p^i)*k ≤ (sigma 1) (p^e) := by
    induction e, he using Nat.le_induction with
    | base => exact ⟨1, by decide, by simp, by simp⟩
    | succ e _ ih =>
      obtain ⟨k, hk, hk', hk''⟩ := ih
      refine ⟨k*p, mul_pos hk hp.pos, by rw [pow_succ, hk', mul_assoc], ?_⟩
      rw [sigPow hp, ← mul_assoc, mul_comm _ p]
      exact (Nat.mul_le_mul_left p hk'').trans (Nat.le_succ _)
  exact Or.inr h

lemma trackOne {p e : ℕ} (hp : Nat.Prime p) (he : 0 < e) :
    Track (p^e) p (p+1) := by
  have h := trackPow hp (show 1 ≤ e from he)
  have sigp : (sigma 1) (p^1) = p+1 := by
    rw [sigma_one_apply_prime_pow hp]
    simp [sum_range_succ]
    omega
  rw [sigp, pow_one] at h
  exact h

structure Mark (n q m s : ℕ) : Prop where
  good : Good n
  far : ∀ p : ℕ, Nat.Prime p → q ≤ p → p.Coprime n
  div : 18225 ∣ n
  tr : Track n m s

lemma markFive {b : ℕ} (hb : 2 ≤ b) : Mark (3^6*5^b) 6 18225 33883 := by
  refine ⟨goodFive hb, ?_, by rw [show (18225:ℕ) = 3^6*5^2 by decide]; exact mul_dvd_mul_left _ (pow_dvd_pow 5 hb), ?_⟩
  · intro p hp l
    have h3 : p.Coprime 3 := hp.coprime_iff_not_dvd.mpr
      (fun h => by have := le_of_dvd (by decide : 0 < 3) h;omega)
    have h5 : p.Coprime 5 := hp.coprime_iff_not_dvd.mpr
      (fun h => by have := le_of_dvd (by decide : 0 < 5) h;omega)
    exact (h3.pow_right 6).mul_right (h5.pow_right b)
  have h := (unitTrack (3^6)).mul (trackPow (by decide : Nat.Prime 5) hb)
    ((show Nat.Coprime 5 (3^6) by decide).pow_left b)
  rw [sig3, sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
      show ∑ k ∈ range (2+1), 5^k = (31:ℕ) by decide,
      show (3:ℕ)^6 * 5^2 = 18225 by decide,
      show (1093:ℕ)*31 = 33883 by decide] at h
  exact h

lemma grow {n q m s p e u v : ℕ} (old : Mark n q m s) (h : q ≤ p)
    (hp : Nat.Prime p) (h5 : 5 ≤ p) (ht : Track (p^e) u v)
    (big : 130*p+230 ≤ 4*n) : Mark (n*p^e) (p+1) (m*u) (s*v) := by
  have hc := old.far p hp h
  have hl := old.good.large
  refine ⟨extend hp h5 hc old.good (by omega) e, ?_,
    dvd_mul_of_dvd_left old.div _, old.tr.mul ht (hc.pow_left e)⟩
  intro r hr hpr
  have hcp := hr.coprime_iff_not_dvd.mpr
    (fun l => by have := le_of_dvd hp.pos l;omega)
  exact (old.far r hr (by omega)).mul_right (hcp.pow_right _)

lemma prefixMark {b c d : ℕ} (hb : 2 ≤ b) (hc : 0 < c) (hd : 0 < d) :
    Mark (3^6*5^b*37^c*43^d) 44 28995975 56652376 := by
  have A := markFive hb
  have a := A.good.base
  have B := grow A (by decide : 6 ≤ 37) (by decide) (by decide)
    (trackOne (by decide) hc) (by omega)
  have b' := B.good.base
  have C := grow B (by decide : 37+1 ≤ 43) (by decide) (by decide)
    (trackOne (by decide) hd) (by omega)
  exact C

-- The bounded linear congruence test is from my earlier (41,61) proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/207e1eb6174a4c7633d7edc0d12cc6368f8322f0/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H1.R1.H4.R1.H2.lean#L375-L418
private def smallmod (M L : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,_,_,_ => false
  | fuel+1,u,v,a,b =>
    decide (0 < b ∧ b + v*L < M) ||
      smallmod M L fuel v (u%v) b ((a+M-(u/v*b)%M)%M)

private lemma smallmod_sound {M L z : ℕ} (hm : 0 < M) (hz : z ≤ L) (k u v a b : ℕ)
    (hu : M ∣ u*z+a) (hv : M ∣ v*z+b) (hc : smallmod M L k u v a b = true) : False := by
  induction k generalizing u v a b with
  | zero => simp [smallmod] at hc
  | succ k ih =>
    rw [smallmod,Bool.or_eq_true,decide_eq_true_eq] at hc
    rcases hc with ⟨bp,lt⟩|h
    · have hl := Nat.le_of_dvd (Nat.add_pos_right _ bp) hv
      exact lt.not_ge (hl.trans (by rw [add_comm]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hz) _))
    refine ih _ _ _ _ hv ?_ h
    let w := (u/v*b)%M
    have wl : w ≤ a+M := (Nat.mod_lt _ hm).le.trans (by omega)
    have hw : M ∣ u%v*z+(a+M-w) := by
      apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hv (u/v))).mpr
      have h₁ := congrArg (fun t => t*z) (Nat.mod_add_div u v)
      have h₂ : w+M*(u/v*b/M) = u/v*b := Nat.mod_add_div _ _
      have h₃ := Nat.sub_add_cancel wl
      have h₄ : u%v*z+(a+M-w)+u/v*(v*z+b) = u*z+a + M*(1+u/v*b/M) := by
        linarith only [h₁,h₂,h₃]
      rw [h₄]
      exact dvd_add hu (dvd_mul_right _ _)
    rw [Nat.dvd_iff_mod_eq_zero] at hw ⊢
    rw [Nat.add_mod,Nat.mod_mod]
    rw [Nat.add_mod] at hw
    exact hw

private lemma twice {a : ℕ} (o : Odd a) : 2 ∣ a+1 := by
  obtain ⟨k,h⟩ := o
  omega

private def early (a b t : ℕ) := smallmod b (10^21/a) 32 b a 0 t

private lemma early_sound {a b z t : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : a*z < 10^21)
    (hd : b ∣ a*z+t) (h : early a b t = true) : False := by
  have hz : z ≤ 10^21/a := (Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm]; exact hn.le)
  have hu : b ∣ b*z + 0 := by rw [add_zero]; exact dvd_mul_right _ _
  exact smallmod_sound hb hz _ _ _ _ _ hu hd h

def Cases (a b : ℕ) : Prop :=
  (a=28995975 ∧ b=56652376) ∨
  (a=724899375 ∧ b=1427274376) ∨
  (a=18122484375 ∧ b=35692824376)

private def screen (A B : ℕ) := (List.range 74).all fun i =>
  let x := 67+6*i
  (List.range 133).all fun j =>
    let y := 67+6*j
    decide (y ≤ x ∨ 10^21 ≤ A*x*y^4) || early (A*x*y) (4*(B*(x+1)*(y+1))) 1

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private lemma checked {A B : ℕ} (pair : Cases A B) : screen A B = true := by
  rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel


private lemma six {x : ℕ} (h : Nat.Prime x) (lo : 63 ≤ x) (no : ¬3 ∣ x+1) :
    x = 67 + 6*((x-67)/6) := by
  have n : ¬3 ∣ x := by intro d; rcases (Nat.dvd_prime h).mp d with e|e <;> omega
  obtain ⟨u,hu⟩ := h.odd_of_ne_two (by omega)
  have lower : 67 ≤ x := by
    by_contra! lt
    interval_cases x <;> omega
  have h2 : 2 ∣ x-67 := by omega
  have h3 : 3 ∣ x-67 := by
    have h1 : x%3 = 1 := by omega
    omega
  have h6 := (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2 h3
  rw [Nat.mul_div_cancel' h6]
  omega

lemma screened {A B x y p q r : ℕ} (pair : Cases A B)
    (X : Nat.Prime x) (Y : Nat.Prime y) (P : Nat.Prime p) (Q : Nat.Prime q) (R : Nat.Prime r)
    (lo : 63 ≤ x) (xy : x < y) (yp : y < p) (pq : p < q) (qr : q < r)
    (lim : A*(x*y*p*q*r) < 10^21)
    (eq : B*((x+1)*(y+1)*(p+1)*(q+1)*(r+1)) = 2*(A*(x*y*p*q*r))+2)
    (bad : ¬3 ∣ B*((x+1)*(y+1)*(p+1)*(q+1)*(r+1))) : False := by
  have chk := checked pair
  obtain ⟨a0,b0⟩ : 28995975 ≤ A ∧ 0 < B := by
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have ax : A*x*y^4 < 10^21 := by
    rw [show A*x*y^4=A*(x*y*y*y*y) by ring]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left A (Nat.mul_le_mul (Nat.mul_le_mul
       (Nat.mul_le_mul le_rfl (by omega)) (by omega)) (by omega))) lim
  have bx : x < 511 := by
    by_contra! ht
    have := (Nat.mul_le_mul (Nat.mul_le_mul a0 ht)
      (Nat.pow_le_pow_left (ht.trans xy.le) 4)).trans_lt ax
    omega
  have by' : y < 865 := by
    by_contra! ht
    have := (Nat.mul_le_mul (Nat.mul_le_mul a0 lo) (Nat.pow_le_pow_left ht 4)).trans_lt ax
    omega
  have hdx : ¬3 ∣ x+1 := by
    intro d
    apply bad
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left d _) _) _) _) _
  have hdy : ¬3 ∣ y+1 := by
    intro d
    apply bad
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d _) _) _) _) _
  have cx := List.all_eq_true.mp chk ((x-67)/6) (List.mem_range.mpr (by omega))
  have cy := List.all_eq_true.mp cx ((y-67)/6) (List.mem_range.mpr (by omega))
  dsimp only at cy
  rw [← six X lo hdx, ← six Y (by omega) hdy] at cy
  simp only [Bool.or_eq_true,decide_eq_true_eq] at cy
  rcases cy with (hy|hA)|cy
  · omega
  · exact ax.not_ge hA
  have dv : B*(x+1)*(y+1)*2*2*2 ∣ B*((x+1)*(y+1)*(p+1)*(q+1)*(r+1)) := by
    rw [← mul_assoc B, ← mul_assoc B, ← mul_assoc B, ← mul_assoc B]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl _)
      (twice (P.odd_of_ne_two (by omega)))) (twice (Q.odd_of_ne_two (by omega))))
      (twice (R.odd_of_ne_two (by omega)))
  rw [eq,show B*(x+1)*(y+1)*2*2*2=2*(4*(B*(x+1)*(y+1))) by ring,
    show 2*(A*(x*y*p*q*r))+2=2*(A*x*y*(p*q*r)+1) by ring] at dv
  have hd := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) dv
  have lim' : A*x*y*(p*q*r)<10^21 := by simpa only [mul_assoc] using lim
  have hA : 0 < A := by omega
  exact early_sound (mul_pos (mul_pos hA X.pos) Y.pos) (by positivity) lim' hd cy

def Pattern (n m a b y : ℕ) : Prop :=
  3 ∣ (sigma 1) n ∨ 1200*m ≤ n ∨
    (44 ∣ (sigma 1) n ∧ ¬11 ∣ n ∧
      ((63*m ≤ n ∧ (sigma 1) n % 3 = 3-y) ∨
       ((sigma 1) n % 3 = y ∧ ∃ A B : ℕ, Cases A B ∧ n = A*a ∧ (sigma 1) n = B*b)))

lemma patternStep {n q m s p e a b y : ℕ} (mark : Mark n q m s)
    (pa : Pattern n m a b y) (hy : y = 1 ∨ y = 2)
    (hp : Nat.Prime p) (lo : 63 ≤ p) (hq : q ≤ p) (he : 0 < e) :
    Pattern (n*p^e) (m*p) (a*p) (b*(p+1)) (3-y) := by
  have sigp : (sigma 1) (n*p^e) = (sigma 1) n * (sigma 1) (p^e) :=
    isMultiplicative_sigma.map_mul_of_coprime ((mark.far p hp hq).pow_left e).symm
  by_cases d : 3 ∣ (sigma 1) (n*p^e)
  · exact Or.inl d
  rw [sigp] at d
  have dn : ¬3 ∣ (sigma 1) n := fun h => d (dvd_mul_of_dvd_left h _)
  have dp : ¬3 ∣ (sigma 1) (p^e) := fun h => d (dvd_mul_of_dvd_right h _)
  have low : m ≤ n := by
    obtain ⟨k,hk,eq,_⟩ := mark.tr.resolve_left dn
    exact (Nat.le_mul_of_pos_right m hk).trans_eq eq.symm
  right
  have pe : p ≤ p^e := Nat.le_pow he
  rcases pa.resolve_left dn with big|⟨d44,d11,small⟩
  · left
    rw [← mul_assoc]
    exact Nat.mul_le_mul big pe
  by_cases huge : 3 ≤ e
  · left
    have h : 1200*p ≤ p^e := by
      have h1 : 1200 ≤ p^2 := (by decide : 1200 ≤ 63^2).trans (Nat.pow_le_pow_left lo 2)
      exact (Nat.mul_le_mul_right p h1).trans
        (by rw [← pow_succ]; exact Nat.pow_le_pow_right hp.pos huge)
    rw [mul_left_comm]
    exact Nat.mul_le_mul low h
  have c11 : ¬11 ∣ p := by
    intro d
    rcases (Nat.dvd_prime hp).mp d with e|e <;> omega
  have c3 : ¬3 ∣ p := by
    intro d
    rcases (Nat.dvd_prime hp).mp d with e|e <;> omega
  have sig44 : 44 ∣ (sigma 1) (n*p^e) := by rw [sigp];exact dvd_mul_of_dvd_left d44 _
  have n11 : ¬11 ∣ n*p^e := by
    intro d
    exact c11 ((by decide : Nat.Prime 11).dvd_of_dvd_pow
      (((by decide : Nat.Prime 11).dvd_mul.mp d).resolve_left d11))
  rcases (show e = 1 ∨ e = 2 by omega) with rfl|rfl
  · have se : (sigma 1) (p^1) = p+1 := by
      rw [sigma_one_apply_prime_pow hp]
      simp [sum_range_succ]
      omega
    rw [se] at dp sigp
    have mod : (p+1)%3 = 2 := by omega
    right
    refine ⟨sig44,n11,?_⟩
    rcases small with ⟨hm,md⟩|⟨md,A,B,hc,an,bn⟩
    · left
      refine ⟨?_,?_⟩
      · rw [← mul_assoc];exact Nat.mul_le_mul hm pe
      rw [sigp,Nat.mul_mod,md,mod]
      rcases hy with rfl|rfl <;> decide
    right
    refine ⟨?_,A,B,hc,?_,?_⟩
    · rw [sigp,Nat.mul_mod,md,mod];omega
    · rw [an,pow_one,mul_assoc]
    · rw [sigp,bn,mul_assoc]
  · have se : (sigma 1) (p^2) = 1+p+p^2 := by
      rw [sigma_one_apply_prime_pow hp]
      simp [sum_range_succ]
    have mod : (sigma 1) (p^2)%3 = 1 := by
      rw [se] at dp ⊢
      have p3 : p%3=1 ∨ p%3=2 := by omega
      rw [Nat.dvd_iff_mod_eq_zero] at dp
      rw [Nat.add_mod, Nat.add_mod 1 p, Nat.pow_mod] at dp ⊢
      rcases p3 with h|h <;> rw [h] at dp ⊢ ; first | decide | contradiction
    have l : 63*p ≤ p^2 := by rw [sq];exact Nat.mul_le_mul_right _ lo
    rcases small with ⟨hm,md⟩|⟨md,_⟩
    · left
      have b := Nat.mul_le_mul hm l
      rw [mul_mul_mul_comm] at b
      exact (Nat.mul_le_mul_right _ (by decide : 1200 ≤ 63*63)).trans b
    right
    refine ⟨sig44,n11,Or.inl ⟨?_,?_⟩⟩
    · rw [mul_left_comm]
      exact Nat.mul_le_mul low l
    rw [sigp,Nat.mul_mod,md,mod]
    omega

lemma lowerBase {b c d u v t : ℕ} (hb : u ≤ b) (hc : v ≤ c) (hd : t ≤ d) :
    3^6*5^u*37^v*43^t ≤ 3^6*5^b*37^c*43^d :=
  Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hb))
    (Nat.pow_le_pow_right (by decide) hc)) (Nat.pow_le_pow_right (by decide) hd)

lemma patternBase {b c d : ℕ} (hb : 2 ≤ b) (hc : 0 < c) (hd : 0 < d) :
    Pattern (3^6*5^b*37^c*43^d) 28995975 1 1 1 := by
  let n : ℕ := 3^6*5^b*37^c*43^d
  by_cases large : 1200*28995975 ≤ n
  · exact Or.inr (Or.inl large)
  by_cases bad : 3 ∣ (sigma 1) n
  · exact Or.inl bad
  have cs : Cases n ((sigma 1) n) := by
    have bl : b < 7 := by
      by_contra! l
      exact large ((by decide : 1200*28995975 ≤ 3^6*5^7*37^1*43^1).trans (lowerBase l hc hd))
    have cl : c < 3 := by
      by_contra! l
      exact large ((by decide : 1200*28995975 ≤ 3^6*5^2*37^3*43^1).trans (lowerBase hb l hd))
    have dl : d < 3 := by
      by_contra! l
      exact large ((by decide : 1200*28995975 ≤ 3^6*5^2*37^1*43^3).trans (lowerBase hb hc l))
    have c5 := (show Nat.Coprime (3^6) 5 by decide).pow_right b
    have c37 := ((show Nat.Coprime (3^6) 37 by decide).mul_left
      ((show Nat.Coprime 5 37 by decide).pow_left b)).pow_right c
    have c43 := (((show Nat.Coprime (3^6) 43 by decide).mul_left
      ((show Nat.Coprime 5 43 by decide).pow_left b)).mul_left
      ((show Nat.Coprime 37 43 by decide).pow_left c)).pow_right d
    unfold n at bad ⊢
    rw [isMultiplicative_sigma.map_mul_of_coprime c43,
        isMultiplicative_sigma.map_mul_of_coprime c37,
        isMultiplicative_sigma.map_mul_of_coprime c5,sig3,
        sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
        sigma_one_apply_prime_pow (by decide : Nat.Prime 37),
        sigma_one_apply_prime_pow (by decide : Nat.Prime 43)] at bad ⊢
    have ce : c = 1 := by
      by_contra ne
      rw [show c = 2 by omega] at bad
      exact bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide) _) _)
    have de : d = 1 := by
      by_contra ne
      rw [show d = 2 by omega] at bad
      exact bad (dvd_mul_of_dvd_right (by decide) _)
    subst c d
    unfold Cases
    rcases (show b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 by omega) with rfl|rfl|rfl|rfl|rfl
    · decide
    · exact (bad (by decide)).elim
    · decide
    · exact (bad (by decide)).elim
    · decide
  have aux {A B : ℕ} (h : Cases A B) : 44 ∣ B ∧ ¬11 ∣ A ∧ B%3 = 1 := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  obtain ⟨d44,d11,md⟩ := aux cs
  exact Or.inr (Or.inr ⟨d44,d11,Or.inr ⟨md,n,(sigma 1) n,cs,(mul_one n).symm,(mul_one _).symm⟩⟩)

set_option maxRecDepth 4000 in
lemma smallRep (x : ℕ) (hx : x < 23) (h2 : x ≠ 2) (h7 : x ≠ 7) (h11 : x ≠ 11) (h22 : x ≠ 22) :
    Rep (18225 : ℕ).properDivisors x := by
  have tab : ∀ x ∈ range 23, x ≠ 2 → x ≠ 7 → x ≠ 11 → x ≠ 22 →
      ∃ t ∈ ({1,3,5,9,15} : Finset ℕ).powerset, ∑ j ∈ t, j = x := by
    decide +kernel
  obtain ⟨t, ht, he⟩ := tab x (mem_range.mpr hx) h2 h7 h11 h22
  refine ⟨t, (mem_powerset.mp ht).trans ?_, he⟩
  intro i hi
  rw [mem_properDivisors]
  simp only [mem_insert, mem_singleton] at hi
  rcases hi with h|h|h|h|h <;> subst i <;> decide

lemma forceExcess {n d : ℕ} (ab : n < d) (large : ¬ n+23 ≤ d)
    (h11 : ¬11 ∣ n) (h44 : 44 ∣ d+n) (hu : ¬Rep (18225 : ℕ).properDivisors (d-n)) :
    d+n = 2*n+2 := by
  have b : 2 ∣ d+n := dvd_trans (by decide : 2 ∣ 44) h44
  have c : 11 ∣ d+n := dvd_trans (by decide : 11 ∣ 44) h44
  have h7 : d-n ≠ 7 := by omega
  have h111 : d-n ≠ 11 := by omega
  have h22 : d-n ≠ 22 := by
    intro h
    have e : d+n = 22 + 2*n := by omega
    rw [e] at c
    have k : 11 ∣ 2*n := (Nat.dvd_add_iff_right (by decide : 11 ∣ 22)).mpr c
    exact h11 (((by decide : Nat.Prime 11).dvd_mul.mp k).resolve_left (by decide))
  by_contra ne
  exact hu (smallRep _ (by omega) (by omega) h7 h111 h22)

lemma bigExcess {n x y p q r : ℕ} (lim : n < 10^21)
    (large : 1200*(28995975*(x*y*p*q*r)) ≤ n)
    (tr : Track n (28995975*(x*y*p*q*r)) (56652376*((x+1)*(y+1)*(p+1)*(q+1)*(r+1))))
    (nd : ¬3 ∣ (sigma 1) n) (pos : 0 < n) : n+23 ≤ D n := by
  obtain ⟨k,hk,eq,lo⟩ := tr.resolve_left nd
  have le : x*y*p*q*r ≤ 130^5 := by omega
  have h := fang_multiplicative_mean (qs := [x,y,p,q,r]) (z := 130)
    (by simpa only [List.length_cons,List.length_nil,List.prod_cons,List.prod_nil,
       mul_one,mul_assoc] using le)
  simp only [List.length_cons,List.length_nil,List.prod_cons,List.prod_nil,
    List.map_cons,List.map_nil,mul_one, ← mul_assoc] at h
  have h1 : 131^5*(x*y*p*q*r*k) ≤ 130^5*((x+1)*(y+1)*(p+1)*(q+1)*(r+1)*k) := by
    simpa only [← mul_assoc] using Nat.mul_le_mul_right k h
  rw [mul_assoc] at eq lo
  rw [sig] at lo
  omega

lemma endgame {n z x y p q r : ℕ}
    (X : Nat.Prime x) (Y : Nat.Prime y) (P : Nat.Prime p) (Q : Nat.Prime q) (R : Nat.Prime r)
    (lo : 63 ≤ x) (xy : x < y) (yp : y < p) (pq : p < q) (qr : q < r)
    (st : Mark n z (28995975*(x*y*p*q*r)) (56652376*((x+1)*(y+1)*(p+1)*(q+1)*(r+1))))
    (pat : Pattern n (28995975*(x*y*p*q*r)) (x*y*p*q*r) ((x+1)*(y+1)*(p+1)*(q+1)*(r+1)) 2)
    (lim : n < 10^21) (hw : n.Weird) : False := by
  have base := st.good.base
  have pos := hw.pos
  have ab : n < D n := hw.1
  have hn : ¬ Rep n.properDivisors n := fun h => hw.2 ⟨pos,h⟩
  have large : ¬ n + 23 ≤ D n := fun h => hn (st.good.middle n (by omega) h)
  have div3 := dvd_trans (by decide : 3 ∣ 18225) st.div
  have hu : ¬ Rep (18225 : ℕ).properDivisors (D n - n) :=
    fun h => hn (flipRep ab.le (repRestrict st.div pos h))
  have nd : ¬3 ∣ (sigma 1) n := by
    intro d
    rw [sig] at d
    apply hu
    apply smallRep <;> omega
  rcases pat.resolve_left nd with big|⟨h44,h11,small⟩
  · exact large (bigExcess lim big st.tr nd pos)
  have he : (sigma 1) n = 2*n+2 := by
    rw [sig] at h44 ⊢
    exact forceExcess ab large h11 h44 hu
  rcases small with ⟨_,md⟩|⟨_,A,B,cs,na,sb⟩
  · omega
  rw [na] at lim
  rw [sb,na] at he
  rw [sb] at nd
  exact screened cs X Y P Q R lo xy yp pq qr lim he nd

lemma prefixSize {b c d : ℕ} (hb : 2 ≤ b) (hc : 0 < c) (hd : 0 < d) :
    28995975 ≤ 3^6*5^b*37^c*43^d := by
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (le_refl (3^6)) (Nat.pow_le_pow_right (by decide : 0 < 5) hb))
    (Nat.le_pow hc : 37 ≤ 37^c)) (Nat.le_pow hd : 43 ≤ 43^d)

lemma box {n p q r s t e f g h i : ℕ} (nb : 28995975 ≤ n)
    (p0 : 63 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (ep : 0 < e) (fp : 0 < f) (gp : 0 < g) (hp : 0 < h) (ip : 0 < i)
    (lim : n*p^e*q^f*r^g*s^h*t^i < 10^21) :
    p ≤ 10000 ∧ t ≤ 15000000 := by
  have low : 28995975*p*q*r*s*t < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul nb (Nat.le_pow ep))
      (Nat.le_pow fp)) (Nat.le_pow gp)) (Nat.le_pow hp)) (Nat.le_pow ip)) lim
  constructor
  · by_contra! bad
    have h1 : 28995975*10000*10000*10000*10000*10000 < 10^21 :=
      lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega)) (by omega))
        (by omega)) (by omega)) (by omega)) low
    omega
  have h1 : 28995975*63*63*63*63*t < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul le_rfl p0) (by omega))
      (by omega)) (by omega)) le_rfl) low
  omega

lemma core {n p q r s t e f g h i : ℕ} (state : Mark n 44 28995975 56652376)
    (pat : Pattern n 28995975 1 1 1)
    (nb : 28995975 ≤ n)
    (P : Nat.Prime p) (Q : Nat.Prime q) (R : Nat.Prime r) (U : Nat.Prime s) (V : Nat.Prime t)
    (p0 : 63 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (ep : 0 < e) (fp : 0 < f) (gp : 0 < g) (hp : 0 < h) (ip : 0 < i)
    (lim : n*p^e*q^f*r^g*s^h*t^i < 10^21)
    (hw : (n*p^e*q^f*r^g*s^h*t^i).Weird) : False := by
  obtain ⟨small, cap⟩ := box nb p0 pq qr rs st ep fp gp hp ip lim
  have A := grow state (by omega : 44 ≤ p) P (by omega) (trackOne P ep) (by omega)
  have a : 28995975*63 ≤ n*p^e := Nat.mul_le_mul nb (p0.trans (Nat.le_pow ep))
  have B := grow A (by omega : p+1 ≤ q) Q (by omega) (trackOne Q fp) (by omega)
  have b := a.trans (Nat.le_mul_of_pos_right _ (pow_pos Q.pos f))
  have C := grow B (by omega : q+1 ≤ r) R (by omega) (trackOne R gp) (by omega)
  have c := b.trans (Nat.le_mul_of_pos_right _ (pow_pos R.pos g))
  have E := grow C (by omega : r+1 ≤ s) U (by omega) (trackOne U hp) (by omega)
  have d := c.trans (Nat.le_mul_of_pos_right _ (pow_pos U.pos h))
  have F := grow E (by omega : s+1 ≤ t) V (by omega) (trackOne V ip) (by omega)
  have a1 := patternStep state pat (by decide) P p0 (by omega) ep
  have b1 := patternStep A a1 (by decide) Q (by omega) (by omega) fp
  have c1 := patternStep B b1 (by decide) R (by omega) (by omega) gp
  have e1 := patternStep C c1 (by decide) U (by omega) (by omega) hp
  have f1 := patternStep E e1 (by decide) V (by omega) (by omega) ip
  apply endgame (z := t+1) P Q R U V p0 (by omega) (by omega) (by omega) (by omega) _ _ lim hw
  · simpa only [mul_assoc] using F
  · simpa only [mul_assoc, one_mul] using f1

end W363743

open W363743

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R3_H2_R1_H2_R1_H2_R1.H4 := by
  intro xs ys info _
  obtain ⟨hx,hy,hlen⟩ := info
  obtain ⟨⟨u,a⟩, xs1, h3, hx1, rfl⟩ := List.forall₂_cons_left_iff.mp hx
  obtain ⟨⟨v,b⟩, xs2, h5, hx2, rfl⟩ := List.forall₂_cons_left_iff.mp hx1
  obtain ⟨⟨w,c⟩, xs3, h37, hx3, rfl⟩ := List.forall₂_cons_left_iff.mp hx2
  obtain ⟨⟨z,d⟩, xs4, h43, hx4, rfl⟩ := List.forall₂_cons_left_iff.mp hx3
  obtain rfl := List.forall₂_nil_left_iff.mp hx4
  have hu : 3 = u := h3.2.1
  have ha : 6 = a := h3.2.2.2 rfl
  have hv : 5 = v := h5.2.1
  have hw : 37 = w := h37.2.1
  have hz : 43 = z := h43.2.1
  subst u a v w z
  obtain ⟨⟨p,e⟩, ys1, rfl, l1⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨⟨q,f⟩, ys2, rfl, l2⟩ := List.length_eq_succ_iff.mp l1
  obtain ⟨⟨r,g⟩, ys3, rfl, l3⟩ := List.length_eq_succ_iff.mp l2
  obtain ⟨⟨s,h⟩, ys4, rfl, l4⟩ := List.length_eq_succ_iff.mp l3
  obtain ⟨⟨t,i⟩, ys5, rfl, l5⟩ := List.length_eq_succ_iff.mp l4
  obtain rfl := List.length_eq_zero_iff.mp l5
  obtain ⟨p0,_,P,_,ep,pq,_,Q,_,fp,qr,_,R,_,gp,rs,_,U,_,hp,st,_,V,_,ip,_⟩ := hy
  have hb : 2 ≤ b := h5.2.2.1
  have hc : 0 < c := h37.2.2.1
  have hd : 0 < d := h43.2.2.1
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, ← mul_assoc]
  intro lim weird _
  exact core (prefixMark hb hc hd) (patternBase hb hc hd) (prefixSize hb hc hd) P Q R U V p0 pq qr rs st
    ep fp gp hp ip lim weird
