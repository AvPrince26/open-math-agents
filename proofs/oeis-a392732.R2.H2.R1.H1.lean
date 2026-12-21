import OMAReductions.R_oeis_a392732_R2_H2_R1

-- Credit: @AvPrince26
-- Source: https://oeis.org/A392732, conjecture (ii), n < 128.
-- Uses attained from the merged R2.H2.R1 reduction by @William7743.

/-!
# Triangular powers, the finite window

For n ≥ 6, choose a safe prime p = 2q+1 with q ≥ 2n−1. Every permitted
base has square of order q modulo p, so p separates all n powers.
This gives a common monotone upper bound on the minimum D. The two
smaller lengths are handled directly.

To exclude nonprime minima below 563, the ordinary rows (i,j) check
the same collision for every residue of the modulus. The upper bound
forces j ≤ n. There are 445 such rows, including modulus 1.
The tag (0,0) checks primality directly. The tag (0,1) invokes a short
list of alternatives for the 15 remaining moduli. For each permitted
signed base either a collision occurs by n or a strictly smaller
modulus separates through n. All finite checks run in the kernel.

The argument proves the specified step only. It gives no upper bound
on D in the unbounded range of part (ii).
-/

open OMA.S_oeis_a392732 OMA.R_oeis_a392732_R2_H2_R1

namespace Tri392732

noncomputable def triWalk (x m : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool) (fun _ _ _ => true)
    (fun _ next y z seen =>
      !seen.testBit y && next (y*z % m) (z*x % m) (seen ||| (1 <<< y)))

noncomputable def test (x n m : ℕ) : Bool :=
  triWalk x m n (1 % m) (x % m) 0

private theorem triWalk_ok (x m : ℕ) (r : ℕ → ℕ)
    (step : ∀ i, r (i+1) = r i * (x^i % m) % m)
    (l k seen : ℕ)
    (marked : ∀ i, 1 ≤ i → i < k → seen.testBit (r i) = true)
    (prev : ∀ i j, 1 ≤ i → i < j → j < k → r i ≠ r j)
    (run : triWalk x m l (r k) (x^k % m) seen = true) :
    ∀ i j, 1 ≤ i → i < j → j < k+l → r i ≠ r j := by
  induction l generalizing k seen with
  | zero => exact prev
  | succ l ih =>
    change (!seen.testBit (r k) &&
      triWalk x m l (r k * (x^k % m) % m) ((x^k % m)*x % m)
        (seen ||| (1 <<< r k))) = true at run
    rw [Bool.and_eq_true, Bool.not_eq_true', ← step, Nat.mod_mul_mod, ← pow_succ] at run
    have marked' : ∀ i, 1 ≤ i → i < k+1 → (seen ||| (1 <<< r k)).testBit (r i) = true := by
      intro i hi hik
      rw [Nat.testBit_or]
      by_cases h : i=k
      · subst i
        simp
      · rw [marked i hi (by omega)]
        rfl
    have prev' : ∀ i j, 1 ≤ i → i < j → j < k+1 → r i ≠ r j := by
      intro i j hi hij hj
      by_cases h : j=k
      · subst j
        intro same
        have bit := marked i hi hij
        rw [same, run.1] at bit
        contradiction
      exact prev i j hi hij (by omega)
    rw [show k+l.succ = k+1+l by omega]
    exact ih _ _ marked' prev' run.2

theorem test_ok (c : ℤ) (x n m : ℕ) (_hm : 0 < m)
    (hx : c ≡ (x : ℤ) [ZMOD (m : ℤ)]) (ht : test x n m = true) :
    Separates c n m := by
  let r := fun i : ℕ => x^(i*(i-1)/2) % m
  have step : ∀ i, r (i+1) = r i * (x^i % m) % m := by
    intro i
    have eq : (i+1)*i = i*(i-1)+2*i := by
      cases i with
      | zero => rfl
      | succ i => rw [Nat.succ_sub_one]; ring
    have he : (i+1)*((i+1)-1)/2 = i*(i-1)/2 + i := by
      rw [Nat.add_sub_cancel, eq]
      omega
    unfold r
    rw [he, pow_add, Nat.mul_mod]
  have ok : triWalk x m n (r 1) (x^1 % m) 0 = true := by
    simpa [r,test] using ht
  have distinct := triWalk_ok x m r step n 1 0 (by intros; omega) (by intros; omega) ok
  intro i hi j hj hne h
  obtain ⟨il,iu⟩ := Finset.mem_Icc.mp hi
  obtain ⟨jl,ju⟩ := Finset.mem_Icc.mp hj
  have hc := (hx.pow (i*(i-1)/2)).symm.trans (h.trans (hx.pow (j*(j-1)/2)))
  have eq : r i = r j := by
    rw [← Int.natCast_pow, ← Int.natCast_pow, Int.natCast_modEq_iff] at hc
    exact hc
  rcases lt_or_gt_of_ne hne with lt | gt
  · exact distinct i j il lt (by omega) eq
  · exact distinct j i jl gt (by omega) eq.symm

/-- At a safe prime the square of every permitted base has order q.
The doubled triangular differences are products of positive factors below q. -/
theorem safe_sep (c : ℤ) (n q p : ℕ) (hc : 1 < |c|) (hn : c.natAbs+1 < n)
    (hq : q.Prime) (hp : p.Prime) (hpq : p=2*q+1) (hq2 : 2*n ≤ q+1) :
    Separates c n p := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← Int.natCast_natAbs] at hc
  have avoid (a : ℤ) (ha : -1 ≤ a) (ha' : a ≤ 1) : (c : ZMod p) ≠ (a : ZMod p) := by
    intro he
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
    rw [← Int.dvd_natAbs, Int.natCast_dvd_natCast] at hd
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hd
  have h0 : (c : ZMod p) ≠ 0 := by simpa using avoid 0 (by decide) (by decide)
  have hsq : (c : ZMod p)^2 ≠ 1 := by
    intro hs
    rcases sq_eq_one_iff.mp hs with h | h
    · exact avoid 1 (by decide) (by decide) (by simpa using h)
    · exact avoid (-1) (by decide) (by decide) (by simpa using h)
  have ho : orderOf ((c : ZMod p)^2) = q := by
    have hh : ((c : ZMod p)^2)^q = 1 := by
      rw [← pow_mul, show 2*q = p-1 by omega]
      exact ZMod.pow_card_sub_one_eq_one h0
    exact ((Nat.dvd_prime hq).mp (orderOf_dvd_of_pow_eq_one hh)).resolve_left
      (fun he => hsq (orderOf_eq_one_iff.mp he))
  have hf : IsOfFinOrder ((c : ZMod p)^2) := orderOf_pos_iff.mp (by rw [ho]; exact hq.pos)
  have distinct (a b : ℕ) (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ n) :
      ¬ a*(a-1)/2 ≡ b*(b-1)/2 [MOD q] := by
    intro he
    have he' := he.mul_right 2
    rw [Nat.div_mul_cancel (Nat.even_mul_pred_self a).two_dvd,
        Nat.div_mul_cancel (Nat.even_mul_pred_self b).two_dvd] at he'
    have hprod : b*(b-1) = a*(a-1)+(b-a)*(b+a-1) := by
      zify [show 1 ≤ b by omega, ha, hab.le, show 1 ≤ b+a by omega]
      ring
    rw [hprod, Nat.modEq_iff_dvd' (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at he'
    rcases hq.dvd_mul.mp he' with h | h
    · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) h
    · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) h
  intro i hi j hj hne h
  obtain ⟨hi,hi'⟩ := Finset.mem_Icc.mp hi
  obtain ⟨hj,hj'⟩ := Finset.mem_Icc.mp hj
  have he := (ZMod.intCast_eq_intCast_iff _ _ _).mpr h
  push_cast at he
  have hs := congrArg (fun x : ZMod p => x^2) he
  rw [pow_right_comm, pow_right_comm (c : ZMod p) (j*(j-1)/2)] at hs
  have hm := hf.pow_eq_pow_iff_modEq.mp hs
  rw [ho] at hm
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact distinct i j hi hlt hj' hm
  · exact distinct j i hj hgt hi' hm.symm

def ceilingP (n : ℕ) : ℕ :=
  if n ≤ 4 then 5 else
  if n ≤ 5 then 13 else
  if n ≤ 6 then 23 else
  if n ≤ 12 then 47 else
  if n ≤ 15 then 59 else
  if n ≤ 21 then 83 else
  if n ≤ 27 then 107 else
  if n ≤ 42 then 167 else
  if n ≤ 45 then 179 else
  if n ≤ 57 then 227 else
  if n ≤ 66 then 263 else
  if n ≤ 87 then 347 else
  if n ≤ 90 then 359 else
  if n ≤ 96 then 383 else
  if n ≤ 117 then 467 else
  if n ≤ 120 then 479 else
  if n ≤ 126 then 503 else
  563

theorem ceiling_data (n : ℕ) (hn : 6 ≤ n) (hu : n < 128) :
    (ceilingP n).Prime ∧ ((ceilingP n)/2).Prime ∧
    ceilingP n=2*((ceilingP n)/2)+1 ∧ 2*n ≤ (ceilingP n)/2+1 := by
  unfold ceilingP
  rw [if_neg (by omega : ¬ n ≤ 4), if_neg (by omega : ¬ n ≤ 5)]
  by_cases h6 : n ≤ 6
  · rw [if_pos h6]
    exact ⟨by decide +kernel, by decide +kernel, rfl, by omega⟩
  rw [if_neg h6]
  by_cases h12 : n ≤ 12
  · rw [if_pos h12]
    exact ⟨by decide +kernel, by decide +kernel, rfl, by omega⟩
  rw [if_neg h12]
  by_cases h15 : n ≤ 15
  · rw [if_pos h15]
    exact ⟨by decide +kernel, by decide +kernel, rfl, by omega⟩
  rw [if_neg h15]
  by_cases h21 : n ≤ 21
  · rw [if_pos h21]
    exact ⟨by decide +kernel, by decide +kernel, rfl, by omega⟩
  rw [if_neg h21]
  by_cases h27 : n ≤ 27
  · rw [if_pos h27]
    exact ⟨by decide +kernel, by decide +kernel, rfl, by omega⟩
  rw [if_neg h27]
  by_cases h42 : n ≤ 42
  · rw [if_pos h42]
    exact ⟨by decide +kernel, by decide +kernel, rfl, by omega⟩
  rw [if_neg h42]
  by_cases h45 : n ≤ 45
  · rw [if_pos h45]
    exact ⟨by decide +kernel, by decide +kernel, rfl, by omega⟩
  rw [if_neg h45]
  by_cases h57 : n ≤ 57
  · rw [if_pos h57]
    exact ⟨by decide +kernel, by decide +kernel, rfl, by omega⟩
  rw [if_neg h57]
  by_cases h66 : n ≤ 66
  · rw [if_pos h66]
    exact ⟨by decide +kernel, by decide +kernel, rfl, by omega⟩
  rw [if_neg h66]
  by_cases h87 : n ≤ 87
  · rw [if_pos h87]
    exact ⟨by decide +kernel, by decide +kernel, rfl, by omega⟩
  rw [if_neg h87]
  by_cases h90 : n ≤ 90
  · rw [if_pos h90]
    exact ⟨by decide +kernel, by decide +kernel, rfl, by omega⟩
  rw [if_neg h90]
  by_cases h96 : n ≤ 96
  · rw [if_pos h96]
    exact ⟨by decide +kernel, by decide +kernel, rfl, by omega⟩
  rw [if_neg h96]
  by_cases h117 : n ≤ 117
  · rw [if_pos h117]
    exact ⟨by decide +kernel, by decide +kernel, rfl, by omega⟩
  rw [if_neg h117]
  by_cases h120 : n ≤ 120
  · rw [if_pos h120]
    exact ⟨by decide +kernel, by decide +kernel, rfl, by omega⟩
  rw [if_neg h120]
  by_cases h126 : n ≤ 126
  · rw [if_pos h126]
    exact ⟨by decide +kernel, by decide +kernel, rfl, by omega⟩
  rw [if_neg h126]
  exact ⟨by decide +kernel, by decide +kernel, rfl, by omega⟩

private theorem ceiling_tail (n : ℕ) (hn : 127 ≤ n) : ceilingP n = 563 := by
  simp only [ceilingP, if_neg (show ¬ n ≤ 4 by omega),
    if_neg (show ¬ n ≤ 5 by omega),
    if_neg (show ¬ n ≤ 6 by omega),
    if_neg (show ¬ n ≤ 12 by omega),
    if_neg (show ¬ n ≤ 15 by omega),
    if_neg (show ¬ n ≤ 21 by omega),
    if_neg (show ¬ n ≤ 27 by omega),
    if_neg (show ¬ n ≤ 42 by omega),
    if_neg (show ¬ n ≤ 45 by omega),
    if_neg (show ¬ n ≤ 57 by omega),
    if_neg (show ¬ n ≤ 66 by omega),
    if_neg (show ¬ n ≤ 87 by omega),
    if_neg (show ¬ n ≤ 90 by omega),
    if_neg (show ¬ n ≤ 96 by omega),
    if_neg (show ¬ n ≤ 117 by omega),
    if_neg (show ¬ n ≤ 120 by omega),
    if_neg (show ¬ n ≤ 126 by omega)]

private theorem upper_step (a b : ℕ) {f : ℕ → ℕ} (mono : Monotone f) (lo : b ≤ f 0) :
    Monotone (fun i => if i ≤ a then b else f i) := by
  intro i j ij
  change (if i ≤ a then b else f i) ≤ (if j ≤ a then b else f j)
  by_cases hj : j ≤ a
  · rw [if_pos hj, if_pos (ij.trans hj)]
  rw [if_neg hj]
  by_cases hi : i ≤ a
  · rw [if_pos hi]
    exact lo.trans (mono (Nat.zero_le j))
  rw [if_neg hi]
  exact mono ij

theorem ceiling_mono {a b : ℕ} (h : a ≤ b) : ceilingP a ≤ ceilingP b := by
  have mono : Monotone ceilingP := by
    unfold ceilingP
    refine upper_step 4 5 ?_ (by decide)
    refine upper_step 5 13 ?_ (by decide)
    refine upper_step 6 23 ?_ (by decide)
    refine upper_step 12 47 ?_ (by decide)
    refine upper_step 15 59 ?_ (by decide)
    refine upper_step 21 83 ?_ (by decide)
    refine upper_step 27 107 ?_ (by decide)
    refine upper_step 42 167 ?_ (by decide)
    refine upper_step 45 179 ?_ (by decide)
    refine upper_step 57 227 ?_ (by decide)
    refine upper_step 66 263 ?_ (by decide)
    refine upper_step 87 347 ?_ (by decide)
    refine upper_step 90 359 ?_ (by decide)
    refine upper_step 96 383 ?_ (by decide)
    refine upper_step 117 467 ?_ (by decide)
    refine upper_step 120 479 ?_ (by decide)
    refine upper_step 126 503 ?_ (by decide)
    exact monotone_const
  exact mono h

theorem ceiling_le (n : ℕ) : ceilingP n ≤ 563 := by
  calc
    _ ≤ ceilingP (n+127) := ceiling_mono (by omega)
    _ = 563 := ceiling_tail _ (by omega)

/-- Check each argument below a given exclusive bound in the kernel. -/
noncomputable def upTo (f : ℕ → Bool) : ℕ → Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun k prev => f k && prev)

private theorem upTo_ok (f : ℕ → Bool) (n i : ℕ) (hi : i < n)
    (h : upTo f n = true) : f i = true := by
  induction n with
  | zero => omega
  | succ k ih =>
    change (f k && upTo f k) = true at h
    obtain ⟨this, prev⟩ := Bool.and_eq_true_iff.mp h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|e
    · exact this
    exact ih e prev

def tri (i : ℕ) : ℕ := i * (i-1) / 2

noncomputable def fixed (m i j : ℕ) : Bool :=
  upTo (fun x => x ^ tri i % m == x ^ tri j % m) m

def rem (c : ℤ) (m : ℕ) : ℕ := (c % (m:ℤ)).toNat

private theorem residue (c : ℤ) (m : ℕ) (hm : 0 < m) :
    c ≡ (rem c m : ℤ) [ZMOD (m:ℤ)] := by
  have pos : 0 ≤ c % (m:ℤ) := Int.emod_nonneg _ (by omega)
  unfold rem Int.ModEq
  rw [Int.toNat_of_nonneg pos, Int.emod_emod]

private theorem limit (c : ℤ) (n p : ℕ) (hp : 0 < p)
    (ht : test (rem c p) n p = true) : D c n ≤ p :=
  Nat.sInf_le (show p ∈ {m : ℕ | 0 < m ∧ Separates c n m} from
    ⟨hp, test_ok c _ n p hp (residue c p hp) ht⟩)

private theorem collision (c : ℤ) (n m i j : ℕ) (hm : 0 < m)
    (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n)
    (he : rem c m ^ tri i % m = rem c m ^ tri j % m) : ¬ Separates c n m := by
  intro sep
  have eq : ((rem c m : ℤ)^tri i) ≡ ((rem c m : ℤ)^tri j) [ZMOD (m:ℤ)] := by
    rw [← Int.natCast_pow, ← Int.natCast_pow, Int.natCast_modEq_iff]
    exact he
  have r := residue c m hm
  exact sep i (Finset.mem_Icc.mpr ⟨hi,by omega⟩) j (Finset.mem_Icc.mpr ⟨by omega,hj⟩)
    hij.ne ((r.pow (tri i)).trans (eq.trans (r.pow (tri j)).symm))

private theorem mono_sep (c : ℤ) (a b m : ℕ) (hab : a ≤ b) (h : Separates c b m) :
    Separates c a m := by
  intro i hi j hj
  rw [Finset.mem_Icc] at hi hj
  exact h i (Finset.mem_Icc.mpr ⟨hi.1,hi.2.trans hab⟩)
    j (Finset.mem_Icc.mpr ⟨hj.1,hj.2.trans hab⟩)

private theorem small_ceiling (c : ℤ) (n : ℕ) (hc : 1 < |c|)
    (h : c % 8 ≠ 3) (h' : (-c) % 8 ≠ 3) (hn : c.natAbs+1 < n) (hu : n < 6) :
    D c n ≤ ceilingP n := by
  rw [← Int.natCast_natAbs] at hc
  have cs : c = 2 ∨ c = -2 := by omega
  have ns : n = 4 ∨ n = 5 := by omega
  rcases cs with rfl|rfl <;> rcases ns with rfl|rfl <;>
    exact limit _ _ _ (by decide) (by decide +kernel)

private theorem upper (c : ℤ) (n : ℕ) (hc : 1 < |c|) (h : c % 8 ≠ 3)
    (h' : (-c) % 8 ≠ 3) (hn : c.natAbs+1 < n) (hu : n < 128) :
    D c n ≤ ceilingP n := by
  by_cases low : n < 6
  · exact small_ceiling c n hc h h' hn low
  obtain ⟨hp,hq,eq,sz⟩ := ceiling_data n (by omega) hu
  exact Nat.sInf_le (show ceilingP n ∈ {m : ℕ | 0 < m ∧ Separates c n m} from
    ⟨hp.pos, safe_sep c n _ _ hc hn hq hp eq sz⟩)

/-- A row for an exceptional modulus. Either j is in range, giving
a collision, or p is a smaller separator up to index j-1. -/
noncomputable def rule (c : ℤ) (m i j p : ℕ) : Bool :=
  decide (1 ≤ i ∧ i < j) &&
    (decide (128 ≤ j) || (rem c m ^ tri i % m == rem c m ^ tri j % m)) &&
    (decide (j ≤ c.natAbs+2 ∨ ceilingP (j-1) < m) ||
      (decide (0 < p ∧ p < m) && test (rem c p) (j-1) p))

private theorem rule_ok (c : ℤ) (n m i j p : ℕ) (hn : c.natAbs+1 < n) (hu : n < 128)
    (hm : 0 < m) (hs : Separates c n m) (eq : D c n = m) (up : m ≤ ceilingP n)
    (r : rule c m i j p = true) : False := by
  simp only [rule, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at r
  obtain ⟨⟨⟨hi,hij⟩,one⟩,two⟩ := r
  have gt : n < j := by
    by_contra! hle
    rcases one with e|e
    · omega
    exact collision c n m i j hm hi hij hle e hs
  rcases two with (e|e)|⟨⟨pos,lt⟩,ht⟩
  · omega
  · exact e.not_ge (up.trans (ceiling_mono (by omega)))
  have hp := test_ok c _ _ _ pos (residue c p pos) ht
  have bound : D c n ≤ p := Nat.sInf_le
    (show p ∈ {k : ℕ | 0 < k ∧ Separates c n k} from
      ⟨pos,mono_sep c n (j-1) p (by omega) hp⟩)
  omega

noncomputable def checkSigns (m : ℕ) (rs : List (ℕ × ℕ × ℕ)) : Bool :=
  upTo (fun k =>
    let c := (k:ℤ)-125
    !decide (1 < c.natAbs ∧ c%8 ≠ 3 ∧ (-c)%8 ≠ 3) ||
    rs.any (fun r => rule c m r.1 r.2.1 r.2.2)) 251

private theorem signs_ok (c : ℤ) (n m : ℕ) (rs : List (ℕ × ℕ × ℕ))
    (hc : 1 < |c|) (h : c%8 ≠ 3) (h' : (-c)%8 ≠ 3)
    (hn : c.natAbs+1 < n) (hu : n < 128)
    (hm : 0 < m) (hs : Separates c n m) (eq : D c n = m) (up : m ≤ ceilingP n)
    (ok : checkSigns m rs = true) : False := by
  rw [← Int.natCast_natAbs] at hc
  have good : 1 < c.natAbs ∧ c%8 ≠ 3 ∧ (-c)%8 ≠ 3 := ⟨by omega,h,h'⟩
  unfold checkSigns at ok
  have r := upTo_ok _ 251 (c+125).toNat (by omega) ok
  have pos : 0 ≤ c+125 := by omega
  simp only [Int.toNat_of_nonneg pos, add_sub_cancel_right, decide_eq_true good,
    Bool.not_true, Bool.false_or,List.any_eq_true] at r
  obtain ⟨⟨i,j,p⟩,_,hr⟩ := r
  exact rule_ok c n m i j p hn hu hm hs eq up hr

private theorem fixed_ok (c : ℤ) (n m i j : ℕ) (hn : c.natAbs+1 < n)
    (hm : 0 < m) (hs : Separates c n m) (up : m ≤ ceilingP n)
    (hc : 1 < |c|) (hi : 1 ≤ i) (hij : i < j)
    (hj : j ≤ 4 ∨ ceilingP (j-1) < m) (hf : fixed m i j = true) : False := by
  have jn : j ≤ n := by
    rw [← Int.natCast_natAbs] at hc
    by_contra! lt
    have := ceiling_mono (show n ≤ j-1 by omega)
    omega
  have bound : rem c m < m := by
    have := Int.emod_lt_of_pos c (show 0 < (m:ℤ) by omega)
    unfold rem
    omega
  unfold fixed at hf
  have step := upTo_ok _ _ _ bound hf
  exact collision c n m i j hm hi hij jn (eq_of_beq step) hs

/-- Short lists of alternatives for the fifteen exceptional moduli. -/
def choices (m : ℕ) : List (ℕ × ℕ × ℕ) :=
  if m = 4 then [(4,5,0), (3,4,0)] else
  if m = 9 then [(3,6,0), (1,4,0)] else
  if m = 22 then [(2,4,0), (2,7,19)] else
  if m = 25 then [(6,11,0), (2,7,0)] else
  if m = 32 then [(4,5,0)] else
  if m = 34 then [(4,5,0), (16,17,17), (8,9,17)] else
  if m = 44 then [(5,6,0), (2,7,0), (4,9,17)] else
  if m = 46 then [(5,7,0), (4,8,23)] else
  if m = 51 then [(8,9,0), (16,17,17)] else
  if m = 64 then [(8,9,0)] else
  if m = 68 then [(8,9,0), (16,17,17)] else
  if m = 128 then [(16,17,0)] else
  if m = 256 then [(32,33,0)] else
  if m = 512 then [(64,65,0)] else
  if m = 514 then [(64,65,0), (1,128,257)] else
  []

noncomputable def row (m : ℕ) (r : ℕ × ℕ) : Bool :=
  if r.1 = 0 then
    if r.2 = 0 then decide m.Prime else checkSigns m (choices m)
  else
    decide (1 ≤ r.1 ∧ r.1 < r.2 ∧ (r.2 ≤ 4 ∨ ceilingP (r.2-1) < m)) &&
    fixed m r.1 r.2

private theorem row_sound (c : ℤ) (n m : ℕ) (r : ℕ × ℕ)
    (hc : 1 < |c|) (h : c%8 ≠ 3) (h' : (-c)%8 ≠ 3)
    (hn : c.natAbs+1 < n) (hu : n < 128)
    (hm : 0 < m) (hs : Separates c n m) (eq : D c n = m) (up : m ≤ ceilingP n)
    (ok : row m r = true) : m.Prime := by
  unfold row at ok
  split at ok
  · split at ok
    · exact of_decide_eq_true ok
    · exact (signs_ok c n m _ hc h h' hn hu hm hs eq up ok).elim
  · obtain ⟨le,fx⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨hi,hij,hj⟩ := of_decide_eq_true le
    exact (fixed_ok c n m _ _ hn hm hs up hc hi hij hj fx).elim

noncomputable def batch (k : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | r :: rs => row k r && batch (k+1) rs

private theorem batch_sound (k m : ℕ) (rs : List (ℕ × ℕ))
    (ok : batch k rs = true) (lo : k ≤ m) (hi : m < k + rs.length) :
    ∃ r, row m r = true := by
  induction rs generalizing k with
  | nil => simp at hi; omega
  | cons r rs ih =>
    rw [batch] at ok
    rw [List.length_cons] at hi
    obtain ⟨front,more⟩ := Bool.and_eq_true_iff.mp ok
    rcases lo.eq_or_lt with e|e
    · subst k
      exact ⟨r,front⟩
    exact ih _ more (by omega) (by omega)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem range1 (m : ℕ) (lo : 1 ≤ m) (hi : m < 49) :
    ∃ r, row m r = true := by
  refine batch_sound 1 m [
    (1,2),(0,0),(0,0),(0,1),(0,0),(2,3),(0,0),(4,5),
    (0,1),(4,5),(0,0),(4,5),(0,0),(3,6),(4,5),(4,5),
    (0,0),(3,6),(0,0),(4,5),(3,6),(0,1),(0,0),(4,5),
    (0,1),(3,6),(3,7),(3,6),(0,0),(4,5),(0,0),(0,1),
    (2,7),(0,1),(3,6),(3,6),(0,0),(3,7),(3,6),(4,5),
    (0,0),(3,6),(0,0),(0,1),(3,6),(0,1),(0,0),(4,5)] (by decide +kernel) lo ?_
  change m < 49
  exact hi

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem range49 (m : ℕ) (lo : 49 ≤ m) (hi : m < 97) :
    ∃ r, row m r = true := by
  refine batch_sound 49 m [
    (3,10),(6,11),(0,1),(3,6),(0,0),(3,7),(2,7),(3,6),
    (3,7),(5,12),(0,0),(4,5),(0,0),(4,9),(3,6),(0,1),
    (3,6),(2,7),(0,0),(0,1),(4,8),(3,6),(0,0),(3,6),
    (0,0),(4,13),(6,11),(3,7),(4,9),(3,6),(0,0),(4,5),
    (12,16),(6,11),(0,0),(3,6),(16,17),(3,10),(5,12),(4,9),
    (0,0),(3,6),(3,6),(4,8),(4,9),(10,14),(4,13),(8,9)] (by decide +kernel) lo ?_
  change m < 97
  exact hi

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem range97 (m : ℕ) (lo : 97 ≤ m) (hi : m < 145) :
    ∃ r, row m r = true := by
  refine batch_sound 97 m [
    (0,0),(3,10),(4,9),(6,11),(0,0),(16,17),(0,0),(3,6),
    (3,6),(3,11),(0,0),(3,7),(0,0),(2,7),(4,13),(7,10),
    (0,0),(3,7),(2,10),(5,12),(3,6),(13,17),(15,18),(4,5),
    (5,16),(4,12),(6,11),(4,9),(9,17),(3,6),(0,0),(0,1),
    (3,10),(3,6),(0,0),(4,9),(3,7),(7,18),(4,13),(16,17),
    (0,0),(4,8),(0,0),(3,6),(10,14),(7,14),(4,12),(7,10)] (by decide +kernel) lo ?_
  change m < 145
  exact hi

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem range145 (m : ℕ) (lo : 145 ≤ m) (hi : m < 193) :
    ∃ r, row m r = true := by
  refine batch_sound 145 m [
    (5,12),(4,13),(3,10),(4,13),(0,0),(6,11),(0,0),(3,7),
    (15,18),(4,9),(4,12),(3,6),(0,0),(6,19),(3,11),(8,9),
    (7,18),(12,16),(0,0),(6,11),(2,7),(19,23),(0,0),(3,6),
    (6,19),(16,17),(3,7),(3,10),(0,0),(5,12),(4,12),(6,11),
    (13,17),(3,14),(0,0),(3,6),(0,0),(3,6),(4,12),(4,8),
    (4,13),(4,9),(14,19),(10,14),(3,7),(4,13),(0,0),(16,17)] (by decide +kernel) lo ?_
  change m < 193
  exact hi

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem range193 (m : ℕ) (lo : 193 ≤ m) (hi : m < 241) :
    ∃ r, row m r = true := by
  refine batch_sound 193 m [
    (0,0),(31,34),(3,6),(3,10),(0,0),(4,9),(0,0),(6,11),
    (7,18),(9,17),(7,15),(16,17),(6,11),(3,15),(7,18),(7,10),
    (2,14),(3,6),(0,0),(3,11),(7,14),(25,29),(7,15),(3,7),
    (4,9),(8,17),(4,13),(6,11),(15,18),(4,13),(0,0),(7,10),
    (4,12),(13,20),(0,0),(3,7),(0,0),(2,10),(4,9),(5,12),
    (0,0),(3,6),(8,16),(13,17),(6,19),(15,18),(0,0),(4,5)] (by decide +kernel) lo ?_
  change m < 241
  exact hi

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem range241 (m : ℕ) (lo : 241 ≤ m) (hi : m < 289) :
    ∃ r, row m r = true := by
  refine batch_sound 241 m [
    (0,0),(5,16),(8,20),(4,12),(7,15),(6,11),(4,13),(4,9),
    (19,23),(9,17),(0,0),(3,6),(5,16),(5,17),(16,17),(0,1),
    (0,0),(3,10),(4,13),(3,6),(7,15),(4,17),(0,0),(4,9),
    (3,11),(3,7),(3,14),(7,18),(0,0),(4,13),(0,0),(16,17),
    (3,6),(8,25),(6,11),(4,8),(0,0),(6,18),(4,9),(3,6),
    (0,0),(10,14),(0,0),(7,14),(4,13),(4,12),(9,24),(7,10)] (by decide +kernel) lo ?_
  change m < 289
  exact hi

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem range289 (m : ℕ) (lo : 289 ≤ m) (hi : m < 337) :
    ∃ r, row m r = true := by
  refine batch_sound 289 m [
    (8,25),(5,12),(31,34),(4,13),(0,0),(3,10),(11,19),(4,13),
    (6,15),(15,23),(7,18),(6,11),(3,10),(3,18),(9,17),(4,13),
    (4,12),(15,18),(0,0),(4,9),(3,15),(4,12),(0,0),(3,6),
    (0,0),(6,19),(3,6),(6,19),(0,0),(3,11),(14,22),(16,17),
    (25,29),(7,18),(12,21),(12,16),(4,12),(8,20),(8,17),(6,11),
    (6,18),(2,7),(0,0),(19,23),(4,13),(40,44),(7,18),(7,10)] (by decide +kernel) lo ?_
  change m < 337
  exact hi

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem range337 (m : ℕ) (lo : 337 ≤ m) (hi : m < 385) :
    ∃ r, row m r = true := by
  refine batch_sound 337 m [
    (0,0),(6,19),(13,20),(16,17),(4,9),(3,7),(4,25),(3,10),
    (2,10),(18,26),(0,0),(5,12),(0,0),(4,12),(4,13),(6,11),
    (0,0),(13,17),(14,22),(3,14),(15,18),(43,47),(0,0),(3,6),
    (9,28),(5,20),(5,16),(3,6),(4,13),(4,12),(0,0),(7,18),
    (9,24),(4,13),(6,19),(4,9),(0,0),(14,19),(9,17),(10,14),
    (7,15),(3,7),(0,0),(4,13),(5,17),(11,30),(0,0),(32,33)] (by decide +kernel) lo ?_
  change m < 385
  exact hi

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem range385 (m : ℕ) (lo : 385 ≤ m) (hi : m < 433) :
    ∃ r, row m r = true := by
  refine batch_sound 385 m [
    (4,12),(63,66),(3,10),(31,34),(0,0),(3,6),(11,22),(3,10),
    (4,17),(21,29),(6,19),(4,9),(0,0),(11,23),(3,7),(6,11),
    (0,0),(7,18),(4,12),(9,17),(8,17),(7,15),(5,20),(16,17),
    (0,0),(6,11),(8,25),(3,15),(9,21),(7,18),(17,25),(7,10),
    (6,18),(2,14),(0,0),(3,6),(0,0),(7,22),(6,18),(3,11),
    (14,19),(7,14),(4,12),(25,29),(4,12),(7,15),(0,0),(4,13)] (by decide +kernel) lo ?_
  change m < 433
  exact hi

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem range433 (m : ℕ) (lo : 433 ≤ m) (hi : m < 481) :
    ∃ r, row m r = true := by
  refine batch_sound 433 m [
    (0,0),(4,9),(5,12),(8,17),(11,23),(4,13),(0,0),(6,11),
    (3,10),(15,18),(0,0),(4,13),(3,14),(13,25),(15,23),(15,18),
    (0,0),(4,12),(6,11),(13,20),(3,18),(55,59),(3,6),(3,7),
    (0,0),(3,22),(12,21),(3,14),(0,0),(4,9),(0,0),(5,12),
    (4,12),(7,23),(0,0),(3,6),(7,18),(8,16),(6,19),(13,17),
    (7,22),(6,19),(5,20),(15,18),(6,19),(6,23),(0,0),(8,9)] (by decide +kernel) lo ?_
  change m < 481
  exact hi

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem range481 (m : ℕ) (lo : 481 ≤ m) (hi : m < 529) :
    ∃ r, row m r = true := by
  refine batch_sound 481 m [
    (4,13),(9,24),(7,18),(5,16),(31,34),(8,20),(0,0),(4,12),
    (8,20),(7,15),(0,0),(6,11),(13,20),(4,13),(4,12),(4,12),
    (7,22),(19,23),(0,0),(9,17),(40,44),(3,23),(0,0),(3,6),
    (9,17),(5,16),(6,19),(5,17),(0,0),(16,17),(4,13),(0,1),
    (3,7),(0,1),(4,21),(3,10),(2,22),(4,13),(18,26),(3,6),
    (0,0),(7,15),(0,0),(4,17),(4,12),(64,68),(9,24),(6,11)] (by decide +kernel) lo ?_
  change m < 529
  exact hi

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem range529 (m : ℕ) (lo : 529 ≤ m) (hi : m < 563) :
    ∃ r, row m r = true := by
  refine batch_sound 529 m [
    (11,34),(3,11),(9,21),(3,7),(9,24),(3,14),(23,31),(7,18),
    (43,47),(30,38),(7,22),(4,13),(0,0),(4,24),(5,20),(16,17),
    (8,17),(3,6),(0,0),(8,25),(4,12),(6,11),(2,23),(4,8),
    (6,19),(13,36),(4,13),(6,18),(0,0),(4,9),(7,15),(7,10),
    (14,19),(10,26)] (by decide +kernel) lo ?_
  change m < 563
  exact hi

private theorem cover (m : ℕ) (lo : 0 < m) (hi : m < 563) : ∃ r, row m r = true := by
  by_cases v1 : m < 49
  · exact range1 m (by omega) v1
  by_cases v49 : m < 97
  · exact range49 m (by omega) v49
  by_cases v97 : m < 145
  · exact range97 m (by omega) v97
  by_cases v145 : m < 193
  · exact range145 m (by omega) v145
  by_cases v193 : m < 241
  · exact range193 m (by omega) v193
  by_cases v241 : m < 289
  · exact range241 m (by omega) v241
  by_cases v289 : m < 337
  · exact range289 m (by omega) v289
  by_cases v337 : m < 385
  · exact range337 m (by omega) v337
  by_cases v385 : m < 433
  · exact range385 m (by omega) v385
  by_cases v433 : m < 481
  · exact range433 m (by omega) v433
  by_cases v481 : m < 529
  · exact range481 m (by omega) v481
  exact range529 m (by omega) hi

end Tri392732

theorem OMA.solution : OMA.R_oeis_a392732_R2_H2_R1.H1 := by
  intro c hc h h' n hn hu
  obtain ⟨pos,sep⟩ := attained c n hc
  have up := Tri392732.upper c n hc h h' hn hu
  have cap := up.trans (Tri392732.ceiling_le n)
  have prime : (D c n).Prime := by
    rcases cap.eq_or_lt with e|e
    · rw [e]
      norm_num
    obtain ⟨r,ok⟩ := Tri392732.cover _ pos e
    exact Tri392732.row_sound c n _ r hc h h' hn hu pos sep rfl up ok
  refine ⟨D c n,prime,sep,?_⟩
  intro m hm lt hs
  exact lt.not_ge (Nat.sInf_le
    (show m ∈ {a : ℕ | 0 < a ∧ Separates c n a} from ⟨hm,hs⟩))
