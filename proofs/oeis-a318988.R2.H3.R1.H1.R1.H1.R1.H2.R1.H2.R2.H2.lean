import OMAReductions.R_oeis_a318988_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R2
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

-- Credit: @AvPrince26
-- Reduce the 26 support pairs to 336 coefficient rows. For 295 rows, descent
-- excludes every positive solution. In the remaining 41, use the specific
-- height bound from the support and a checked continued fraction certificate.
-- The final partition compares the coefficients, including the bounded metadata.

namespace JadeIndex
section

namespace Ivy28

-- Allocate each prime to the divisor or to its complementary factor.
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
lemma primeDivisorSubset (P : Finset ℕ) (f : ℕ)
    (pr : ∀ p ∈ P, Nat.Prime p) (dv : f ∣ ∏ p ∈ P, p) :
    ∃ S : Finset ℕ, S ⊆ P ∧ f = ∏ p ∈ S, p := by
  induction P using Finset.induction_on generalizing f with
  | empty =>
    refine ⟨∅, Finset.empty_subset _, ?_⟩
    rw [Finset.prod_empty] at dv ⊢
    exact Nat.eq_one_of_dvd_one dv
  | @insert p P fresh ih =>
    have hp : Nat.Prime p := pr p (Finset.mem_insert_self _ _)
    have rest : ∀ q ∈ P, Nat.Prime q :=
      fun q h => pr q (Finset.mem_insert.mpr (Or.inr h))
    rw [Finset.prod_insert fresh] at dv
    obtain ⟨k, hk⟩ := dv
    have pk : p ∣ f*k := ⟨∏ q ∈ P, q, hk.symm⟩
    rcases hp.dvd_mul.mp pk with ⟨r, hr⟩ | ⟨r, hr⟩
    · have rd : r ∣ ∏ q ∈ P, q := by
        refine ⟨k, Nat.eq_of_mul_eq_mul_left hp.pos ?_⟩
        rw [hk, hr, mul_assoc p r k]
      obtain ⟨S, sub, eq⟩ := ih r rest rd
      refine ⟨insert p S, ?_, ?_⟩
      · intro q hq
        rcases Finset.mem_insert.mp hq with h | h
        · exact Finset.mem_insert.mpr (Or.inl h)
        · exact Finset.mem_insert.mpr (Or.inr (sub h))
      · rw [Finset.prod_insert (show p ∉ S from fun h => fresh (sub h)), hr, eq]
    · have fd : f ∣ ∏ q ∈ P, q := by
        refine ⟨r, Nat.eq_of_mul_eq_mul_left hp.pos ?_⟩
        rw [hk, hr, mul_left_comm f p r]
      obtain ⟨S, sub, eq⟩ := ih f rest fd
      exact ⟨S, fun _ h => Finset.mem_insert.mpr (Or.inr (sub h)), eq⟩

end Ivy28

namespace Ivy28

-- All characters below are computed by powers in ℕ. The table checks
-- only primes that can occur in P or Q and all their nonzero residues.
def oddPrimes : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,
  61,67,71,73,79,83,89,97,101,103,107,109,113]

def alpha (p : ℕ) : Bool := decide (p%4=3)
def beta (p : ℕ) : Bool := decide (p%8=3 ∨ p%8=5)
def symbol (p x : ℕ) : Bool := decide (x^((p-1)/2)%p = p-1)
def HasSign (p x : ℕ) (b : Bool) : Prop :=
  x^((p-1)/2)%p = if b then p-1 else 1

instance (p x : ℕ) (b : Bool) : Decidable (HasSign p x b) := by
  unfold HasSign
  infer_instance

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
theorem inOddPrimes (p : ℕ) (pr : p.Prime) (low : 2 < p) (high : p ≤ 113) :
    p ∈ oddPrimes := by
  have t : (List.range 114).all (fun n => decide (n.Prime → 2 < n → n ∈ oddPrimes)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp t p (List.mem_range.mpr (by omega))) pr low

def checkRow (p : ℕ) : Bool :=
  decide (2 < p ∧ (p-1)*(p-1)%p = 1 ∧ HasSign p (p-1) (alpha p) ∧ HasSign p 2 (beta p)) &&
  (List.range p).all (fun w => decide (0 < w → HasSign p (w^2) false)) &&
  oddPrimes.all (fun q => decide (q ≠ p → HasSign p q (symbol p q) ∧
    Bool.xor (symbol p q) (symbol q p) = (alpha p && alpha q)))

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
theorem allCharacters : oddPrimes.all checkRow = true := by
  decide +kernel

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
theorem characterRow (p : ℕ) (hp : p ∈ oddPrimes) :
    (2 < p ∧ (p-1)*(p-1)%p = 1 ∧ HasSign p (p-1) (alpha p) ∧ HasSign p 2 (beta p)) ∧
    (∀ w : ℕ, w < p → 0 < w → HasSign p (w^2) false) ∧
    (∀ q ∈ oddPrimes, q ≠ p → HasSign p q (symbol p q) ∧
      Bool.xor (symbol p q) (symbol q p) = (alpha p && alpha q)) := by
  have row := List.all_eq_true.mp allCharacters p hp
  unfold checkRow at row
  rw [Bool.and_eq_true, Bool.and_eq_true] at row
  exact ⟨of_decide_eq_true row.1.1,
    fun w hw => of_decide_eq_true (List.all_eq_true.mp row.1.2 w (List.mem_range.mpr hw)),
    fun q hq => of_decide_eq_true (List.all_eq_true.mp row.2 q hq)⟩

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
theorem signMul {p x y : ℕ} {a b : Bool} (hp : p ∈ oddPrimes)
    (hx : HasSign p x a) (hy : HasSign p y b) :
    HasSign p (x*y) (Bool.xor a b) := by
  obtain ⟨⟨low, sqr, _, _⟩, _, _⟩ := characterRow p hp
  have one : 1%p = 1 := Nat.mod_eq_of_lt (by omega)
  have neg : (p-1)%p = p-1 := Nat.mod_eq_of_lt (by omega)
  unfold HasSign at *
  rw [Nat.mul_pow, Nat.mul_mod, hx, hy]
  cases a <;> cases b <;> simp [sqr, one, neg]

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
theorem signUnique {p x y : ℕ} {a b : Bool} (hp : p ∈ oddPrimes)
    (hx : HasSign p x a) (hy : HasSign p y b) (eq : x%p = y%p) : a = b := by
  have low := (characterRow p hp).1.1
  unfold HasSign at hx hy
  rw [Nat.pow_mod, eq, ← Nat.pow_mod] at hx
  cases a <;> cases b <;> simp at hx hy ⊢ <;> omega

-- A product of primes has sign equal to the parity of the selected bits.
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
theorem productSign {p : ℕ} (hp : p ∈ oddPrimes) (S : Finset ℕ)
    (hs : ∀ q ∈ S, q ∈ oddPrimes ∧ q ≠ p) :
    HasSign p (∏ q ∈ S, q) (decide ((∑ q ∈ S, (symbol p q).toNat)%2 = 1)) := by
  induction S using Finset.induction_on with
  | empty =>
    have low := (characterRow p hp).1.1
    simp [HasSign, Nat.mod_eq_of_lt (show 1 < p by omega)]
  | @insert q S fresh ih =>
    obtain ⟨inv, ne⟩ := hs q (Finset.mem_insert_self _ _)
    have hq := ((characterRow p hp).2.2 q inv ne).1
    have hS := ih (fun r hr => hs r (Finset.mem_insert.mpr (Or.inr hr)))
    have join := signMul hp hq hS
    have flip (b : Bool) (k : ℕ) :
        decide ((b.toNat+k)%2=1) = Bool.xor b (decide (k%2=1)) := by
      have alt : k%2=0 ∨ k%2=1 := by omega
      rcases alt with h | h
      · have hk : (1+k)%2=1 := by omega
        cases b <;> simp [h, hk]
      · have hk : (1+k)%2=0 := by omega
        cases b <;> simp [h, hk]
    rw [Finset.prod_insert fresh, Finset.sum_insert fresh, flip]
    exact join

-- Translate the two local conditions into prescribed parity bits.
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
theorem positiveTwo {p x w : ℕ} {a : Bool} (hp : p ∈ oddPrimes)
    (hx : HasSign p x a) (lt : w < p) (hit : x*w^2%p = 2%p) : a = beta p := by
  obtain ⟨⟨low, _, _, two⟩, units, _⟩ := characterRow p hp
  have pos : 0 < w := by
    by_contra h
    rw [show w = 0 by omega, Nat.mod_eq_of_lt low] at hit
    simp at hit
  have hv := signMul hp hx (units w lt pos)
  simpa using signUnique hp hv two hit

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
theorem negativeTwo {p x w : ℕ} {a : Bool} (hp : p ∈ oddPrimes)
    (hx : HasSign p x a) (lt : w < p) (hit : (x*w^2+2)%p = 0) :
    a = Bool.xor (alpha p) (beta p) := by
  obtain ⟨⟨low, _, neg, two⟩, units, _⟩ := characterRow p hp
  have pos : 0 < w := by
    by_contra h
    simp [show w = 0 by omega, Nat.mod_eq_of_lt low] at hit
  have hv := signMul hp hx (units w lt pos)
  have both : Nat.ModEq p (x*w^2+2) ((p-1)*2+2) := by
    change (x*w^2+2)%p = ((p-1)*2+2)%p
    rw [hit, show (p-1)*2+2 = p*2 by omega, Nat.mul_mod_right]
  have eq : Nat.ModEq p (x*w^2) ((p-1)*2) := Nat.ModEq.add_right_cancel' 2 both
  simpa using signUnique hp hv (signMul hp neg two) eq

end Ivy28

namespace Ivy28

def dot (p : ℕ) (S : Finset ℕ) : Bool :=
  decide ((∑ q ∈ S, (symbol p q).toNat)%2 = 1)

def rootTest (neg : Bool) (x p : ℕ) : Prop :=
  ∃ w : ℕ, w < p ∧ (if neg then (x*w^2+2)%p = 0 else x*w^2%p = 2%p)

def requiredBit (neg : Bool) (p : ℕ) : Bool :=
  if neg then Bool.xor (alpha p) (beta p) else beta p

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
theorem rootBit {p x : ℕ} {a neg : Bool} (hp : p ∈ oddPrimes)
    (hx : HasSign p x a) (hit : rootTest neg x p) : a = requiredBit neg p := by
  obtain ⟨w, lt, h⟩ := hit
  cases neg
  · exact positiveTwo hp hx lt h
  · exact negativeTwo hp hx lt h

-- The prime factors in S are precisely the extra copies contributed by f.
-- They disappear from the parity calculation.
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
theorem doubledFactors {p : ℕ} (hp : p ∈ oddPrimes) (P S : Finset ℕ)
    (pr : ∀ q ∈ P, q ∈ oddPrimes ∧ q ≠ p) (sub : S ⊆ P) :
    HasSign p ((∏ q ∈ P, q)*(∏ q ∈ S, q)) (dot p (P \ S)) := by
  have hs : HasSign p (∏ q ∈ S, q) (dot p S) :=
    productSign hp S (fun q h => pr q (sub h))
  have hr : HasSign p (∏ q ∈ P \ S, q) (dot p (P \ S)) :=
    productSign hp _ (fun q h => pr q (Finset.mem_sdiff.mp h).1)
  have both := signMul hp (signMul hp hr hs) hs
  rw [Finset.prod_sdiff sub] at both
  have cancel (a b : Bool) : Bool.xor (Bool.xor a b) b = a := by
    cases a <;> cases b <;> rfl
  rw [cancel] at both
  exact both

-- neg = false corresponds to a*u²+2=b*v². The other sign swaps the local tests.
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
theorem supportBits (P Q : Finset ℕ) (dis : Disjoint P Q) (three : 3 ∈ P)
    (pr : ∀ p ∈ P ∪ Q, Nat.Prime p ∧ 2 < p ∧ p ≤ 113)
    (f g : ℕ) (fd : f ∣ ∏ p ∈ P, p) (gd : g ∣ ∏ p ∈ Q, p)
    (neg : Bool)
    (rp : ∀ p ∈ P, rootTest neg ((∏ q ∈ Q, q)*g) p)
    (rq : ∀ q ∈ Q, rootTest (!neg) (3*(∏ p ∈ P, p)*f) q) :
    ∃ S T : Finset ℕ, S ⊆ P ∧ T ⊆ Q ∧ f = (∏ p ∈ S, p) ∧ g = (∏ p ∈ T, p) ∧
      (∀ p ∈ P, dot p (Q \ T) = requiredBit neg p) ∧
      (∀ q ∈ Q, Bool.xor (symbol q 3) (dot q (P \ S)) = requiredBit (!neg) q) := by
  have lp (p : ℕ) (h : p ∈ P) := pr p (Finset.mem_union.mpr (Or.inl h))
  have lq (q : ℕ) (h : q ∈ Q) := pr q (Finset.mem_union.mpr (Or.inr h))
  have mp (p : ℕ) (h : p ∈ P) : p ∈ oddPrimes :=
    inOddPrimes p (lp p h).1 (lp p h).2.1 (lp p h).2.2
  have mq (q : ℕ) (h : q ∈ Q) : q ∈ oddPrimes :=
    inOddPrimes q (lq q h).1 (lq q h).2.1 (lq q h).2.2
  have sep (p q : ℕ) (h : p ∈ P) (k : q ∈ Q) : p ≠ q := by
    rintro rfl
    exact Finset.disjoint_left.mp dis h k
  obtain ⟨S, sub, fs⟩ := primeDivisorSubset P f (fun p h => (lp p h).1) fd
  obtain ⟨T, inc, gt⟩ := primeDivisorSubset Q g (fun q h => (lq q h).1) gd
  refine ⟨S,T,sub,inc,fs,gt,?_,?_⟩
  · intro p h
    have rhs := doubledFactors (mp p h) Q T
      (fun q k => ⟨mq q k, (sep p q h k).symm⟩) inc
    rw [← gt] at rhs
    exact rootBit (mp p h) rhs (rp p h)
  · intro q k
    have lhs := doubledFactors (mq q k) P S (fun p h => ⟨mp p h, sep p q h k⟩) sub
    rw [← fs] at lhs
    have h3 := ((characterRow q (mq q k)).2.2 3 (mp 3 three) (sep 3 q three k)).1
    have coeff := signMul (mq q k) h3 lhs
    rw [← Nat.mul_assoc] at coeff
    exact rootBit (mq q k) coeff (rq q k)

end Ivy28

namespace Ivy28

def B (a : Bool) : ZMod 2 := if a then 1 else 0

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
lemma xorSum (a b : Bool) : B (Bool.xor a b) = B a + B b := by
  cases a <;> cases b <;> decide

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
lemma dotSum (p : ℕ) (S : Finset ℕ) :
    B (dot p S) = ∑ q ∈ S, B (symbol p q) := by
  have step (a : Bool) (n : ℕ) :
      B (decide ((a.toNat + n) % 2 = 1)) = B a + B (decide (n % 2 = 1)) := by
    rw [Nat.add_mod]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] <;> cases a <;> decide
  unfold dot
  induction S using Finset.induction_on with
  | empty => simp [B]
  | @insert q s h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h, step, ih]

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
lemma oddAlpha (u v : ℕ) (hu : u % 2 = 1) (hv : v % 2 = 1) :
    alpha (u*v) = Bool.xor (alpha u) (alpha v) := by
  have residues (x : ℕ) (hx : x % 2 = 1) : x % 4 = 1 ∨ x % 4 = 3 := by
    have parity : x % 4 % 2 = 1 := (Nat.mod_mod_of_dvd x (by decide : 2 ∣ 4)).trans hx
    omega
  unfold alpha
  rw [Nat.mul_mod u v 4]
  rcases residues u hu with a | a <;>
    rcases residues v hv with b | b <;> rw [a,b] <;> decide

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
lemma oddBeta (u v : ℕ) (hu : u % 2 = 1) (hv : v % 2 = 1) :
    beta (u*v) = Bool.xor (beta u) (beta v) := by
  have residues (x : ℕ) (hx : x % 2 = 1) :
      x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by
    have parity : x % 8 % 2 = 1 := (Nat.mod_mod_of_dvd x (by decide : 2 ∣ 8)).trans hx
    omega
  unfold beta
  rw [Nat.mul_mod u v 8]
  rcases residues u hu with a | a | a | a <;>
    rcases residues v hv with b | b | b | b <;> rw [a,b] <;> decide

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
lemma oddSelected (P : Finset ℕ) (h : ∀ p ∈ P, p % 2 = 1) :
    (∏ p ∈ P, p) % 2 = 1 := by
  revert h
  refine Finset.induction_on P ?_ ?_
  · intro _
    simp
  · intro p T fresh ih odd
    have hp : p % 2 = 1 := odd p (by simp)
    have ht : ∀ q ∈ T, q % 2 = 1 := fun q hq => odd q (by simp [hq])
    calc
      _ = (p % 2 * ((∏ q ∈ T, q) % 2)) % 2 := by
        rw [Finset.prod_insert fresh, Nat.mul_mod]
      _ = 1 := by simp [hp, ih ht]

-- Each element of S occurs twice, so only the complement contributes.
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
lemma bitsSelected (P S : Finset ℕ) (h : ∀ p ∈ P, p % 2 = 1) (sub : S ⊆ P)
    (c : ℕ → Bool)
    (mul : ∀ u v : ℕ, u % 2 = 1 → v % 2 = 1 → c (u*v) = Bool.xor (c u) (c v)) :
    B (c ((∏ p ∈ P, p) * (∏ p ∈ S, p))) = ∑ p ∈ P \ S, B (c p) := by
  have cancel (b : Bool) : Bool.xor b b = false := by cases b <;> rfl
  have one : c 1 = false := by
    have eq := mul 1 1 (by decide) (by decide)
    rw [one_mul, cancel] at eq
    exact eq
  have eval : ∀ T : Finset ℕ, (∀ p ∈ T, p % 2 = 1) →
      B (c (∏ p ∈ T, p)) = ∑ p ∈ T, B (c p) := by
    intro T
    refine Finset.induction_on T ?_ ?_
    · intro _
      simp [one, B]
    · intro p U fresh ih odd
      have hp : p % 2 = 1 := odd p (by simp)
      have hu : ∀ q ∈ U, q % 2 = 1 := fun q hq => odd q (by simp [hq])
      rw [Finset.prod_insert fresh, mul p _ hp (oddSelected U hu), xorSum,
        ih hu, Finset.sum_insert fresh]
  have hs : ∀ p ∈ S, p % 2 = 1 := fun p hp => h p (sub hp)
  have splitSum : (∑ p ∈ P \ S, B (c p)) + (∑ p ∈ S, B (c p)) =
      ∑ p ∈ P, B (c p) := Finset.sum_sdiff sub
  rw [mul _ _ (oddSelected P h) (oddSelected S hs), xorSum, eval P h,
    ← splitSum, add_assoc, ← eval S hs, ← xorSum, cancel]
  simp [B]

end Ivy28

namespace Quince
open Ivy28

def coeff (q p : ℕ) : Bool :=
  if q = 0 then alpha p else if q = 1 then beta p else symbol q p

def rhs (q : ℕ) : Bool :=
  if q = 0 then true else if q = 1 then false else
  Bool.xor (symbol q 3) (Bool.xor (alpha q) (beta q))

def permitted (Q : Finset ℕ) (q : ℕ) : Prop := q = 0 ∨ q = 1 ∨ q ∈ Q

def Necessary (P Q S : Finset ℕ) : Prop :=
  ∀ q, permitted Q q → (∑ p ∈ P \ S, B (coeff q p)) = B (rhs q)

def parity (f : ℕ → Bool) : List ℕ → Bool
  | [] => false
  | q :: qs => Bool.xor (f q) (parity f qs)

variable {P Q S : Finset ℕ}

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
lemma necessary (sub : S ⊆ P) (odd : ∀ p ∈ P, p%2 = 1)
    (res : ((∏ p ∈ P, p)*(∏ p ∈ S, p))%8 = 7)
    (loc : ∀ q ∈ Q, Bool.xor (symbol q 3) (dot q (P \ S)) =
      Bool.xor (alpha q) (beta q)) : Necessary P Q S := by
  intro q hq
  by_cases q0 : q = 0
  · subst q
    change (∑ p ∈ P \ S, B (alpha p)) = B true
    rw [← bitsSelected P S odd sub alpha oddAlpha]
    have rem : ((∏ p ∈ P, p)*(∏ p ∈ S, p))%4 = 3 := by
      rw [← Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 8), res]
    unfold alpha
    rw [rem]
    decide
  by_cases q1 : q = 1
  · subst q
    change (∑ p ∈ P \ S, B (beta p)) = B false
    rw [← bitsSelected P S odd sub beta oddBeta]
    unfold beta
    rw [res]
    decide
  unfold permitted at hq
  have mem : q ∈ Q := (hq.resolve_left q0).resolve_left q1
  have cancel (b : Bool) : B b + B b = 0 := by
    rw [← xorSum]
    cases b <;> decide
  simp only [coeff, rhs, if_neg q0, if_neg q1]
  rw [← dotSum, ← loc q mem, xorSum, xorSum, ← add_assoc, cancel, zero_add]

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
lemma paritySum (h : Necessary P Q S) (qs : List ℕ)
    (ok : ∀ q ∈ qs, permitted Q q) :
    (∑ p ∈ P \ S, B (parity (fun q => coeff q p) qs)) = B (parity rhs qs) := by
  induction qs with
  | nil => simp [parity, B]
  | cons q qs ih =>
    have hd : permitted Q q := ok q (List.mem_cons.mpr (Or.inl rfl))
    have tl : ∀ u ∈ qs, permitted Q u :=
      fun u hu => ok u (List.mem_cons.mpr (Or.inr hu))
    simp only [parity, xorSum, Finset.sum_add_distrib]
    rw [h q hd, ih tl]

end Quince

namespace Quince
open Ivy28

def A (P : Finset ℕ) := ∏ p ∈ P, p
def T (P : Finset ℕ) := ∏ p ∈ P, (p-1)

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
lemma fromList (ls : List ℕ) (nd : ls.Nodup) :
    A ls.toFinset = ls.prod ∧ T ls.toFinset = (ls.map (fun p => p-1)).prod := by
  induction ls with
  | nil => simp [A, T]
  | cons p ls ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nd
    have miss : p ∉ ls.toFinset := by simpa using fresh
    obtain ⟨a, t⟩ := ih rest
    unfold A at a
    unfold T at t
    simp [A, T, Finset.prod_insert miss, a, t]

end Quince

namespace Rose
open Quince

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
lemma member (p : ℕ) (hp : Nat.Prime p) (S : Finset ℕ)
    (primes : ∀ q ∈ S, Nat.Prime q) (dv : p ∣ ∏ q ∈ S, q) : p ∈ S := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at dv
    exact False.elim (hp.ne_one (Nat.eq_one_of_dvd_one dv))
  | @insert q S fresh ih =>
    rw [Finset.prod_insert fresh] at dv
    apply Finset.mem_insert.mpr
    rcases hp.dvd_mul.mp dv with h | h
    · have hq := primes q (Finset.mem_insert_self _ _)
      exact Or.inl (((Nat.dvd_prime hq).mp h).resolve_left hp.ne_one)
    · exact Or.inr (ih (fun r hr => primes r (Finset.mem_insert.mpr (Or.inr hr))) h)

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
lemma uniqueSupport (P R : Finset ℕ)
    (pp : ∀ p ∈ P, Nat.Prime p) (pr : ∀ p ∈ R, Nat.Prime p)
    (eq : Quince.A P = Quince.A R) : P = R := by
  ext p
  constructor
  · intro h
    apply member p (pp p h) R pr
    change p ∣ Quince.A R
    rw [← eq]
    exact Finset.dvd_prod_of_mem (fun q : ℕ => q) h
  · intro h
    apply member p (pr p h) P pp
    change p ∣ Quince.A P
    rw [eq]
    exact Finset.dvd_prod_of_mem (fun q : ℕ => q) h

end Rose

namespace Sage
open Ivy28 Quince

def rhsR (q : ℕ) : Bool :=
  if q = 0 then true else if q = 1 then false else beta q

def NecessaryR (Q P R : Finset ℕ) : Prop :=
  ∀ p, permitted P p → (∑ q ∈ Q \ R, B (coeff p q)) = B (rhsR p)

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
lemma necessaryR {Q P R : Finset ℕ} (sub : R ⊆ Q) (odd : ∀ q ∈ Q, q%2 = 1)
    (res : ((∏ q ∈ Q, q)*(∏ q ∈ R, q))%8 = 7)
    (loc : ∀ p ∈ P, dot p (Q \ R) = beta p) : NecessaryR Q P R := by
  intro p hp
  by_cases p0 : p = 0
  · subst p
    change (∑ q ∈ Q \ R, B (alpha q)) = B true
    rw [← bitsSelected Q R odd sub alpha oddAlpha]
    have rem : ((∏ q ∈ Q, q)*(∏ q ∈ R, q))%4 = 3 := by
      rw [← Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 8), res]
    unfold alpha
    rw [rem]
    decide
  by_cases p1 : p = 1
  · subst p
    change (∑ q ∈ Q \ R, B (beta q)) = B false
    rw [← bitsSelected Q R odd sub beta oddBeta]
    unfold beta
    rw [res]
    decide
  unfold permitted at hp
  have mem : p ∈ P := (hp.resolve_left p0).resolve_left p1
  simp only [coeff, rhsR, if_neg p0, if_neg p1]
  rw [← dotSum, loc p mem]

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
lemma paritySumR {P Q S : Finset ℕ} (h : NecessaryR P Q S) (qs : List ℕ)
    (ok : ∀ q ∈ qs, permitted Q q) :
    (∑ p ∈ P \ S, B (parity (fun q => coeff q p) qs)) = B (parity rhsR qs) := by
  induction qs with
  | nil => simp [parity, B]
  | cons q qs ih =>
    have hd : permitted Q q := ok q (List.mem_cons.mpr (Or.inl rfl))
    have tl : ∀ u ∈ qs, permitted Q u :=
      fun u hu => ok u (List.mem_cons.mpr (Or.inr hu))
    simp only [parity, xorSum, Finset.sum_add_distrib]
    rw [h q hd, ih tl]

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
lemma isolate (X H : Finset ℕ) (p : ℕ) (c : ℕ → Bool) (b : Bool)
    (hp : p ∉ H) (cp : c p = true)
    (off : ∀ q ∈ X, q ∉ H → q ≠ p → c q = false)
    (eq : (∑ q ∈ X, B (c q)) = B b) :
    (p ∈ X ↔ Bool.xor b (decide ((∑ q ∈ X ∩ H, (c q).toNat) % 2 = 1)) = true) := by
  have bits (L : Finset ℕ) :
      B (decide ((∑ q ∈ L, (c q).toNat) % 2 = 1)) = ∑ q ∈ L, B (c q) := by
    have step (a : Bool) (n : ℕ) :
        B (decide ((a.toNat + n) % 2 = 1)) = B a + B (decide (n % 2 = 1)) := by
      rw [Nat.add_mod]
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] <;> cases a <;> decide
    induction L using Finset.induction_on with
    | empty => simp [B]
    | @insert q s h ih =>
      rw [Finset.sum_insert h, Finset.sum_insert h, step, ih]
  have vanish (q : ℕ) (hq : q ∈ X \ (X ∩ H)) (ne : q ≠ p) : B (c q) = 0 := by
    obtain ⟨hx,miss⟩ := Finset.mem_sdiff.mp hq
    have nh : q ∉ H := fun h => miss (Finset.mem_inter.mpr ⟨hx,h⟩)
    simp [off q hx nh ne, B]
  have outside : (∑ q ∈ X \ (X ∩ H), B (c q)) = B (decide (p ∈ X)) := by
    by_cases hx : p ∈ X
    · have mem : p ∈ X \ (X ∩ H) :=
        Finset.mem_sdiff.mpr ⟨hx, fun h => hp (Finset.mem_inter.mp h).2⟩
      rw [Finset.sum_eq_single_of_mem p mem vanish, cp, decide_eq_true hx]
    · have zero : (∑ q ∈ X \ (X ∩ H), B (c q)) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro q hq
        exact vanish q hq (fun e => hx (e ▸ (Finset.mem_sdiff.mp hq).1))
      rw [zero]
      simp [hx, B]
  have sub : X ∩ H ⊆ X := fun _ h => (Finset.mem_inter.mp h).1
  have total : (∑ q ∈ X \ (X ∩ H), B (c q)) + (∑ q ∈ X ∩ H, B (c q)) =
      ∑ q ∈ X, B (c q) := Finset.sum_sdiff sub
  rw [outside, ← bits (X ∩ H), eq] at total
  have solve : ∀ u v w : Bool, B u + B v = B w →
      (u = true ↔ Bool.xor w v = true) := by decide
  simpa only [decide_eq_true_eq] using solve _ _ _ total

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
lemma freeChoice (X : Finset ℕ) (free : List ℕ) :
    ∃ d ∈ free.sublists, d.toFinset = X ∩ free.toFinset := by
  refine ⟨free.filter (fun p => decide (p ∈ X)), ?_, ?_⟩
  · apply List.mem_sublists.mpr
    apply List.filter_sublist
  · ext p
    simp [and_comm]

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
lemma prodMask (S : Finset ℕ) (ps : List ℕ) (b : ℕ → Bool) (nd : ps.Nodup)
    (sub : S ⊆ ps.toFinset) (ok : ∀ p ∈ ps, (p ∈ ps.toFinset \ S ↔ b p = true)) :
    A S = (ps.filter (fun p => !(b p))).prod := by
  have eq : S = (ps.filter (fun p => !(b p))).toFinset := by
    ext p
    rw [List.mem_toFinset, List.mem_filter]
    constructor
    · intro hp
      have mem := List.mem_toFinset.mp (sub hp)
      refine ⟨mem, ?_⟩
      have no : ¬ b p = true := fun h => (Finset.mem_sdiff.mp ((ok p mem).mpr h)).2 hp
      simpa using no
    · rintro ⟨mem, bit⟩
      by_contra miss
      have yes := (ok p mem).mp (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr mem, miss⟩)
      simp [yes] at bit
  rw [eq]
  have nd' : (ps.filter (fun p => !(b p))).Nodup := by
    apply List.Nodup.filter
    exact nd
  exact (Quince.fromList _ nd').1

def which (rows : List (ℕ × List ℕ)) (p : ℕ) := (rows.lookup p).getD []

def color (ids : List ℕ) (p : ℕ) := parity (fun q => coeff q p) ids

def predict (rows : List (ℕ × List ℕ)) (right : ℕ → Bool) (free d : List ℕ) (p : ℕ) :=
  if p ∈ free then decide (p ∈ d.toFinset) else
  Bool.xor (parity right (which rows p))
    (decide ((∑ q ∈ d.toFinset, (color (which rows p) q).toNat)%2 = 1))

def checkPivots (ps qs free : List ℕ) (rows : List (ℕ × List ℕ)) : Bool :=
  ps.all (fun p => free.contains p ||
    (((which rows p).all (fun q => q == 0 || q == 1 || qs.contains q)) &&
     color (which rows p) p &&
     ps.all (fun x => free.contains x || x == p || !(color (which rows p) x))))

def checkProducts (ps free : List ℕ) (rows : List (ℕ × List ℕ))
    (right : ℕ → Bool) (out : List ℕ) : Bool :=
  free.sublists.all (fun d => out.contains
    (ps.filter (fun p => !(predict rows right free d p))).prod)

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
lemma byPivots (ps qs free : List ℕ) (rows : List (ℕ × List ℕ))
    (right : ℕ → Bool) (out : List ℕ) (S : Finset ℕ)
    (sub : S ⊆ ps.toFinset) (nd : ps.Nodup)
    (c : checkPivots ps qs free rows = true)
    (u : checkProducts ps free rows right out = true)
    (law : ∀ ids : List ℕ, (∀ q ∈ ids, permitted qs.toFinset q) →
        (∑ p ∈ ps.toFinset \ S, B (color ids p)) = B (parity right ids)) :
    A S ∈ out := by
  obtain ⟨d,hd,de⟩ := freeChoice (ps.toFinset \ S) free
  have res := List.all_eq_true.mp u d hd
  rw [prodMask S ps (predict rows right free d) nd sub]
  · simpa using res
  intro p hp
  unfold predict
  by_cases fr : p ∈ free
  · rw [if_pos fr, decide_eq_true_eq, de, Finset.mem_inter]
    simp [fr]
  rw [if_neg fr,de]
  have h := List.all_eq_true.mp c p hp
  rw [Bool.or_eq_true] at h
  have triple := h.resolve_left (by simpa using fr)
  rw [Bool.and_eq_true, Bool.and_eq_true] at triple
  refine isolate _ _ _ _ _ (by simpa using fr) triple.1.2 ?_ (law (which rows p) ?_)
  · intro q hq nf ne
    have mem := List.mem_toFinset.mp (Finset.mem_sdiff.mp hq).1
    have nf' : q ∉ free := by simpa using nf
    have ok := List.all_eq_true.mp triple.2 q mem
    simpa [nf',ne] using ok
  · intro q hq
    have ok := List.all_eq_true.mp triple.1.1 q hq
    simpa [permitted, or_assoc] using ok

end Sage
end
end JadeIndex

namespace JadeIndex
open Quince Ivy28

abbrev Row := (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ

-- Each support pair has only one possible f. The labels store (row ID,g).
private structure Group where
  a : ℕ
  b : ℕ
  t : ℕ
  v : ℕ
  ps : List ℕ
  qs : List ℕ
  f : ℕ
  labels : List (ℕ × ℕ)
  hs : List ℕ
  js : List ℕ
  left : List (ℕ × List ℕ)
  right : List (ℕ × List ℕ)

private def key (r : Group) : ℕ × ℕ := (r.a,r.b)

private def entries (r : Group) : List Row :=
  r.labels.map (fun x => ((x.1,3*r.a*r.f,r.b*x.2),r.a,r.b,r.t,r.v))

private def check (r : Group) : Bool :=
  decide (r.ps.Nodup ∧ r.qs.Nodup ∧
    (∀ p ∈ r.ps, Nat.Prime p) ∧ (∀ q ∈ r.qs, Nat.Prime q) ∧
    r.ps.prod = r.a ∧ r.qs.prod = r.b ∧
    (r.ps.map (fun p => p-1)).prod = r.t ∧ (r.qs.map (fun p => p-1)).prod = r.v ∧
    Sage.checkPivots r.ps r.qs r.hs r.left = true ∧
    Sage.checkProducts r.ps r.hs r.left rhs [r.f] = true ∧
    Sage.checkPivots r.qs r.ps r.js r.right = true ∧
    Sage.checkProducts r.qs r.js r.right Sage.rhsR (r.labels.map Prod.snd) = true)



def supports : List (ℕ × ℕ) := [(81288162813,19791594839846051005),(81288162813,20793700907686357385),(82665202983,20447318628328281235),(82665202983,22127920159423756405),(82665202983,22751241854055411515),(85427696013,22015530252561346865),(85427696013,25728993186728321035),(103202559141,17724453994122709015),(194139097089,8286957175518320585),(194139097089,8706549943898995045),(194139097089,9422156788603022035),(218922811611,7348811080176623915),(218922811611,7720902780438731455),(218922811611,8355497529515887465),(218922811611,8590863657107884295),(218922811611,9395315431618215385),(218922811611,10167533138326561855),(235127325867,7779653023422196345),(355606647501,5795039183195155465),(2118191403729,940905892778116265),(3477886719801,525954166694379115),(4264811227599,483199453879023035),(4340059583457,473921804691844355),(4340059583457,483306394883762065),(4690594219047,439337610511030595),(5065007175969,333717541978696645)]

private def group1 : Group :=
  ⟨81288162813,19791594839846051005,40507084800,9885695413321728000,[3,11,13,29,43,47,53,61],[5,7,17,19,23,31,37,41,59,67,71,73,79],2067,[(103,191771),(98,1907771),(107,2207603),(97,11554619),(99,108574835),(93,203627003),(105,322215395),(106,730791995),(104,2330887187),(102,12878744315),(95,23047036955),(92,67407492995),(94,166720907723),(100,494774347451),(96,775972299035),(101,28158538491635)],[],[41,67,73,79],[(3,[5,7,19,37]),(11,[5,7,23]),(13,[1,7,73]),(29,[1,67]),(43,[5,37,79]),(47,[0,7,59]),(53,[1,19,23]),(61,[5,17,73])],[(5,[0,1,43,47]),(7,[3,11,13,43,53]),(17,[0,13,29,47]),(19,[1,11,53,61]),(23,[11,29,43,53]),(31,[0,29,61]),(37,[1,11,13,29,47,53]),(41,[]),(59,[1,3,11,13,47]),(67,[]),(71,[47,53]),(73,[]),(79,[])]⟩

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
private theorem ok1 : check group1 = true := by decide +kernel

private def group2 : Group :=
  ⟨81288162813,20793700907686357385,40507084800,10392654152466432000,[3,11,13,29,43,47,53,61],[5,7,17,19,23,31,37,41,59,67,71,73,83],2067,[(1063,2911),(1055,2004367),(1054,12139663),(1060,35166655),(1058,112165303),(1056,114072295),(1064,159209335),(1050,213937231),(1062,6116488759),(1052,24213975535),(1049,70820530615),(1051,175162472671),(1059,244472163823),(1061,427434312535),(1053,815262035695),(1057,35682455057695)],[],[41,67,73,83],[(3,[5,83]),(11,[5,7,23]),(13,[1,7,73]),(29,[1,67]),(43,[23,59,83]),(47,[0,7,59]),(53,[1,19,23]),(61,[5,17,73])],[(5,[0,1,43,47]),(7,[3,11,13,43,53]),(17,[0,13,29,47]),(19,[1,11,53,61]),(23,[11,29,43,53]),(31,[0,29,61]),(37,[1,11,13,29,47,53]),(41,[]),(59,[1,3,11,13,47]),(67,[]),(71,[47,53]),(73,[]),(83,[])]⟩

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
private theorem ok2 : check group2 = true := by decide +kernel

private def group3 : Group :=
  ⟨82665202983,20447318628328281235,41261875200,10202544625287168000,[3,11,17,19,41,43,53,83],[5,7,13,23,29,31,37,47,59,61,67,71,73],33,[(912,251045),(913,863765),(909,6984341),(906,43502765),(905,62809565),(907,149679005),(911,328683173),(908,1707172493),(904,15352452245),(902,19028528429),(903,65471038493),(910,80339558429),(900,1005597838853),(901,3459938326901),(899,8202132925805),(898,2004835633721765)],[],[59,67,71,73],[(3,[31,73]),(11,[5,31]),(17,[0,5,37,61]),(19,[23,73]),(41,[1,7,61]),(43,[1,31,37]),(53,[0,1]),(83,[61,73])],[(5,[0,1,17,83]),(7,[0,3,11,19,43]),(13,[0,1,3,11,19]),(23,[1,19,53]),(29,[0,11,53,83]),(31,[0,3,41,83]),(37,[0,1,41,53]),(47,[3,11,17,19]),(59,[]),(61,[3,17,19,41]),(67,[]),(71,[]),(73,[])]⟩

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
private theorem ok3 : check group3 = true := by decide +kernel

private def group4 : Group :=
  ⟨82665202983,22127920159423756405,41261875200,11052756677394432000,[3,11,17,19,41,43,53,83],[5,7,13,23,29,31,37,47,59,61,67,71,79],33,[(4681,1739),(4677,133835),(4676,1905995),(4680,20828003),(4673,67971995),(4675,159411827),(4679,3331788395),(4672,16614297635),(4670,20592517067),(4678,47449262315),(4671,70852219739),(4668,1088249716019),(4674,1909275451979),(4669,3744316819523),(4667,8876280837515),(4666,2169616644712595)],[],[59,67,71,79],[(3,[13,23,79]),(11,[5,31]),(17,[1,13,79]),(19,[13,31,79]),(41,[1,7,61]),(43,[1,31,37]),(53,[0,1]),(83,[0,7,13,37])],[(5,[0,1,17,83]),(7,[0,3,11,19,43]),(13,[0,1,3,11,19]),(23,[1,19,53]),(29,[0,11,53,83]),(31,[0,3,41,83]),(37,[0,1,41,53]),(47,[3,11,17,19]),(59,[]),(61,[3,17,19,41]),(67,[]),(71,[]),(79,[])]⟩

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
private theorem ok4 : check group4 = true := by decide +kernel

private def group5 : Group :=
  ⟨82665202983,22751241854055411515,41261875200,11368549725319987200,[3,11,17,19,41,43,53,83],[5,7,13,23,29,31,37,47,59,61,67,73,79],33,[(6769,137605),(6768,1959685),(6765,7771309),(6773,8046205),(6762,48404485),(6767,163902301),(6763,166544245),(6764,1899529957),(6771,2679449461),(6770,38159056117),(6772,96369397285),(6760,1118904637597),(6766,1963057859077),(6761,3849790532749),(6759,9126316917445),(6758,2230732606535485)],[],[59,67,73,79],[(3,[31,73]),(11,[5,31]),(17,[1,13,79]),(19,[23,73]),(41,[1,7,61]),(43,[1,31,37]),(53,[0,1]),(83,[61,73])],[(5,[0,1,17,83]),(7,[0,3,11,19,43]),(13,[0,1,3,11,19]),(23,[1,19,53]),(29,[0,11,53,83]),(31,[0,3,41,83]),(37,[0,1,41,53]),(47,[3,11,17,19]),(59,[]),(61,[3,17,19,41]),(67,[]),(73,[]),(79,[])]⟩

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
private theorem ok5 : check group5 = true := by decide +kernel

private def group6 : Group :=
  ⟨85427696013,22015530252561346865,42699571200,10985770273289011200,[3,11,17,19,37,53,61,67],[5,7,13,23,29,31,41,43,47,59,73,79,83],4990227,[(7092,11294311),(7085,24322735),(7090,27103951),(7089,28273231),(7093,33392983),(7091,44112367),(7086,207894583),(7084,1588660255),(7081,3976918855),(7082,6668808055),(7087,35892521959),(7080,60638840935),(7088,83251812943),(7079,8831197324495),(7083,51904935394615),(7078,244619720803135)],[],[59,73,79,83],[(3,[0,47]),(11,[31,79]),(17,[1,47,79]),(19,[23,41,43]),(37,[13,47]),(53,[29,43,73]),(61,[13,41,79]),(67,[5,13,41])],[(5,[1,19,37,61,67]),(7,[11,37,53]),(13,[0,3,11,17,37,67]),(23,[17,19,37,61]),(29,[11,17,37]),(31,[1,17,19,61]),(41,[19,53,61,67]),(43,[0,3,19,37,61]),(47,[0,11,17,37,61]),(59,[]),(73,[]),(79,[]),(83,[])]⟩

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
private theorem ok6 : check group6 = true := by decide +kernel

private def group7 : Group :=
  ⟨85427696013,25728993186728321035,42699571200,12861389588240793600,[3,11,17,19,37,53,61,67],[5,7,13,23,29,31,41,43,47,59,73,79,97],4990227,[(7933,1829),(7930,2422061),(7931,4061501),(7928,10167221),(7926,28425365),(7934,122668637),(7929,578117813),(7925,1856627045),(7922,4647724445),(7923,7793667245),(7921,70867079165),(7932,494850615077),(7920,10320796873205),(7924,60659984738285),(7919,285880878528965),(7927,1233708616002317)],[],[59,73,79,97],[(3,[0,47]),(11,[31,79]),(17,[1,47,79]),(19,[23,41,43]),(37,[13,47]),(53,[29,43,73]),(61,[13,41,79]),(67,[5,13,41])],[(5,[1,19,37,61,67]),(7,[11,37,53]),(13,[0,3,11,17,37,67]),(23,[17,19,37,61]),(29,[11,17,37]),(31,[1,17,19,61]),(41,[19,53,61,67]),(43,[0,3,19,37,61]),(47,[0,11,17,37,61]),(59,[]),(73,[]),(79,[]),(97,[])]⟩

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
private theorem ok7 : check group7 = true := by decide +kernel

private def group8 : Group :=
  ⟨103202559141,17724453994122709015,51577344000,8842205341915545600,[3,11,17,19,31,53,71,83],[5,7,13,23,29,37,41,43,47,59,61,67,79],93651,[(4846,13601),(4838,5234777),(4848,5726009),(4844,10534745),(4849,100032497),(4845,202433465),(4835,601777049),(4837,3282533345),(4842,10929082385),(4840,49117305713),(4850,52504105745),(4839,1381943642105),(4843,1529328769577),(4847,1899409733585),(4841,2999196071249),(4836,167087302803785)],[],[47,59,67,79],[(3,[0,13]),(11,[13,23,61]),(17,[5,59,67]),(19,[0,5,61]),(31,[5,13,41]),(53,[23,37,59]),(71,[1,7,61]),(83,[0,7,13,37])],[(5,[3,11,17,31,53]),(7,[0,1,19,53]),(13,[19,31,53,83]),(23,[0,53,71,83]),(29,[1,11,19,53,71]),(37,[1,3,53,83]),(41,[3,11,19,31,53,71]),(43,[3,11,17,19]),(47,[]),(59,[]),(61,[0,17,19,83]),(67,[]),(79,[])]⟩

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
private theorem ok8 : check group8 = true := by decide +kernel

private def group9 : Group :=
  ⟨194139097089,8286957175518320585,96816384000,4136084057987481600,[3,7,31,41,43,47,59,61],[5,11,13,17,19,23,29,37,53,67,71,73,79],3821711,[(201,87295),(199,100567),(206,4492015),(209,27270295),(205,29444623),(207,31416367),(208,56304391),(203,678895255),(196,15516373015),(198,16555418935),(197,108518798167),(200,207511057039),(195,2502083220895),(204,4847197084015),(194,5165997360271),(202,1613818339925671)],[],[53,67,73,79],[(3,[0,73]),(7,[17,53]),(31,[0,13,17,23]),(41,[11,23]),(43,[17,67]),(47,[11,13,37]),(59,[19,23,67]),(61,[13,71])],[(5,[3,7,43,59]),(11,[1,31,43,61]),(13,[31,43,47,59,61]),(17,[0,3,7,43,47,61]),(19,[0,7,31,43]),(23,[0,41,43,47,61]),(29,[1,3,31,41,43,47,61]),(37,[7,43,59,61]),(53,[]),(67,[]),(71,[43,47,59]),(73,[]),(79,[])]⟩

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
private theorem ok9 : check group9 = true := by decide +kernel

private def group10 : Group :=
  ⟨194139097089,8706549943898995045,96816384000,4348190932756070400,[3,7,31,41,43,47,59,61],[5,11,13,17,19,23,29,37,53,67,71,73,83],3821711,[(1164,91715),(1162,105659),(1172,11697179),(1168,68645915),(1166,79082579),(1170,269698115),(1171,2289653795),(1165,9509595755),(1159,16302012155),(1161,17393667995),(1160,114013420859),(1167,119196395747),(1163,218017946003),(1169,762313811963),(1158,2628770978915),(1157,5427566846867)],[],[53,67,73,83],[(3,[0,73]),(7,[17,53]),(31,[0,13,17,23]),(41,[11,23]),(43,[17,67]),(47,[11,13,37]),(59,[19,23,67]),(61,[13,71])],[(5,[3,7,43,59]),(11,[1,31,43,61]),(13,[31,43,47,59,61]),(17,[0,3,7,43,47,61]),(19,[0,7,31,43]),(23,[0,41,43,47,61]),(29,[1,3,31,41,43,47,61]),(37,[7,43,59,61]),(53,[]),(67,[]),(71,[43,47,59]),(73,[]),(83,[])]⟩

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
private theorem ok10 : check group10 = true := by decide +kernel

private def group11 : Group :=
  ⟨194139097089,9422156788603022035,96816384000,4710540177152409600,[3,7,31,41,43,47,59,61],[5,11,13,17,19,23,29,37,53,67,71,79,83],3821711,[(4795,32045),(4793,36917),(4792,7226285),(4787,33478133),(4791,74288045),(4789,85582517),(4794,90576629),(4785,771894605),(4788,10291206365),(4782,17641903565),(4783,123384386957),(4790,128993359781),(4781,2844834347045),(4786,5511196684565),(4780,5873668231541),(4784,1834889345394941)],[],[53,67,79,83],[(3,[5,17,29]),(7,[17,53]),(31,[0,13,17,23]),(41,[11,23]),(43,[17,67]),(47,[11,13,37]),(59,[19,23,67]),(61,[13,71])],[(5,[3,7,43,59]),(11,[1,31,43,61]),(13,[31,43,47,59,61]),(17,[0,3,7,43,47,61]),(19,[0,7,31,43]),(23,[0,41,43,47,61]),(29,[1,3,31,41,43,47,61]),(37,[7,43,59,61]),(53,[]),(67,[]),(71,[43,47,59]),(79,[]),(83,[])]⟩

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
private theorem ok11 : check group11 = true := by decide +kernel

private def group12 : Group :=
  ⟨218922811611,7348811080176623915,109444608000,3658843589758156800,[3,7,31,41,43,53,59,61],[5,11,13,17,19,23,29,37,47,67,71,73,79],4309589,[(213,1078429),(223,1706485),(225,6697405),(222,20225557),(219,27423253),(224,49930309),(220,118695445),(221,336893029),(215,6289287565),(210,13759802485),(217,15526201405),(211,39054418117),(214,46887723157),(212,169038353605),(216,184019239261),(218,4298457791485)],[],[47,71,73,79],[(3,[1,19,29]),(7,[11,71,73]),(31,[0,1,37,73]),(41,[1,17,73]),(43,[5,13,19]),(53,[1,5,17,19]),(59,[5,29,71]),(61,[1,19,47])],[(5,[0,1,31,43,53,61]),(11,[1,31,43,61]),(13,[3,41,53]),(17,[1,31,53]),(19,[1,3,43,53,59,61]),(23,[1,7,61]),(29,[0,3,7,31,61]),(37,[7,43,59,61]),(47,[]),(67,[3,31,41,53,61]),(71,[]),(73,[]),(79,[])]⟩

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
private theorem ok12 : check group12 = true := by decide +kernel

private def group13 : Group :=
  ⟨218922811611,7720902780438731455,109444608000,3846476594361139200,[3,7,31,41,43,53,59,61],[5,11,13,17,19,23,29,37,47,67,71,73,83],4309589,[(1184,53801),(1176,1133033),(1188,774575945),(1178,6607732505),(1183,8433037745),(1187,9180408809),(1173,14456501345),(1180,16312338185),(1174,41031857009),(1177,49261785089),(1186,90677196665),(1175,177597257585),(1179,193336669097),(1181,198385000385),(1182,563075724497),(1185,676014135137)],[],[47,71,73,83],[(3,[1,19,29]),(7,[11,71,73]),(31,[0,1,37,73]),(41,[1,17,73]),(43,[5,13,19]),(53,[1,5,17,19]),(59,[5,29,71]),(61,[1,19,47])],[(5,[0,1,31,43,53,61]),(11,[1,31,43,61]),(13,[3,41,53]),(17,[1,31,53]),(19,[1,3,43,53,59,61]),(23,[1,7,61]),(29,[0,3,7,31,61]),(37,[7,43,59,61]),(47,[]),(67,[3,31,41,53,61]),(71,[]),(73,[]),(83,[])]⟩

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
private theorem ok13 : check group13 = true := by decide +kernel

private def group14 : Group :=
  ⟨218922811611,8355497529515887465,109444608000,4167016310557900800,[3,7,31,41,43,53,59,61],[5,11,13,17,19,23,29,37,47,67,71,79,83],4309589,[(4807,58223),(4799,1226159),(4810,6408215),(4811,18188423),(4801,31179863),(4802,134955095),(4803,383042759),(4809,427877879),(4806,9126164135),(4796,15644706935),(4797,44404338407),(4798,192194292455),(4804,214690616855),(4805,609355921031),(4800,4887287625935),(4808,67067718143855)],[],[47,71,79,83],[(3,[1,19,29]),(7,[0,5,23,37]),(31,[5,11,29,83]),(41,[0,1,5,29]),(43,[5,13,19]),(53,[1,5,17,19]),(59,[5,29,71]),(61,[1,19,47])],[(5,[0,1,31,43,53,61]),(11,[1,31,43,61]),(13,[3,41,53]),(17,[1,31,53]),(19,[1,3,43,53,59,61]),(23,[1,7,61]),(29,[0,3,7,31,61]),(37,[7,43,59,61]),(47,[]),(67,[3,31,41,53,61]),(71,[]),(79,[]),(83,[])]⟩

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
private theorem ok14 : check group14 = true := by decide +kernel

private def group15 : Group :=
  ⟨218922811611,8590863657107884295,109444608000,4286073919430983680,[3,7,31,41,43,53,59,61],[5,11,13,17,19,23,29,37,47,67,73,79,83],4309589,[(6910,1994905),(6909,23643961),(6918,27375865),(6908,32058169),(6917,324463513),(6916,439930777),(6906,7352265745),(6903,16085402905),(6904,45655164841),(6905,54812408761),(6914,100894345585),(6911,220738239865),(6912,626520876553),(6913,752184741913),(6907,5024957699905),(6915,68956949640865)],[],[47,73,79,83],[(3,[1,19,29]),(7,[17,73,79]),(31,[0,1,37,73]),(41,[1,17,73]),(43,[5,13,19]),(53,[1,5,17,19]),(59,[5,13,17,23]),(61,[1,19,47])],[(5,[0,1,31,43,53,61]),(11,[1,31,43,61]),(13,[3,41,53]),(17,[1,31,53]),(19,[1,3,43,53,59,61]),(23,[1,7,61]),(29,[0,3,7,31,61]),(37,[7,43,59,61]),(47,[]),(67,[3,31,41,53,61]),(73,[]),(79,[]),(83,[])]⟩

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
private theorem ok15 : check group15 = true := by decide +kernel

private def group16 : Group :=
  ⟨218922811611,9395315431618215385,109444608000,4690825115074560000,[3,7,31,41,43,53,59,61],[5,11,13,17,19,23,29,37,47,67,71,73,101],4309589,[(3137,5423),(3135,233519),(3136,1010735),(3125,1378751),(3134,69192695),(3131,200400695),(3132,5863554983),(3127,8040734735),(3122,17591646215),(3129,19849953695),(3123,49930332023),(3126,59945063783),(3124,216112325495),(3128,235265103359),(3133,416062890815),(3130,1256472277511)],[],[47,71,73,101],[(3,[1,19,29]),(7,[11,71,73]),(31,[0,1,37,73]),(41,[1,17,73]),(43,[5,13,19]),(53,[1,5,17,19]),(59,[5,29,71]),(61,[1,19,47])],[(5,[0,1,31,43,53,61]),(11,[1,31,43,61]),(13,[3,41,53]),(17,[1,31,53]),(19,[1,3,43,53,59,61]),(23,[1,7,61]),(29,[0,3,7,31,61]),(37,[7,43,59,61]),(47,[]),(67,[3,31,41,53,61]),(71,[]),(73,[]),(101,[])]⟩

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
private theorem ok16 : check group16 = true := by decide +kernel

private def group17 : Group :=
  ⟨218922811611,10167533138326561855,109444608000,5081727207997440000,[3,7,31,41,43,53,59,61],[5,11,13,17,19,23,29,37,47,67,71,79,101],4309589,[(6128,230945),(6125,697433),(6116,1492073),(6118,37941761),(6126,49488065),(6119,164222465),(6122,216871985),(6120,466112273),(6127,1447978961),(6123,6345491009),(6113,19037534945),(6114,54034194929),(6115,233874982385),(6124,450259840745),(6121,1359743971553),(6117,5947181327945)],[],[47,71,79,101],[(3,[1,19,29]),(7,[0,5,23,37]),(31,[1,5,17,29,37]),(41,[0,1,5,29]),(43,[79,101]),(53,[1,5,17,19]),(59,[5,29,71]),(61,[1,19,47])],[(5,[0,1,31,43,53,61]),(11,[1,31,43,61]),(13,[3,41,53]),(17,[1,31,53]),(19,[1,3,43,53,59,61]),(23,[1,7,61]),(29,[0,3,7,31,61]),(37,[7,43,59,61]),(47,[]),(67,[3,31,41,53,61]),(71,[]),(79,[]),(101,[])]⟩

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
private theorem ok17 : check group17 = true := by decide +kernel

private def group18 : Group :=
  ⟨235127325867,7779653023422196345,117470545920,3882313332817920000,[3,7,29,37,47,53,59,71],[5,11,13,17,19,23,31,41,43,61,67,79,83],2773,[(5135,66263),(5136,741455),(5131,4123247),(5133,4417127),(5130,69417695),(5137,81431207),(5127,120156527),(5129,160789343),(5134,366133895),(5125,51245440103),(5124,168444313895),(5126,730273272695),(5123,4350513234383),(5128,4550465345855),(5132,45127953451295),(5122,66588944915495)],[],[61,67,79,83],[(3,[11,23,31]),(7,[5,11,17,83]),(29,[5,17,83]),(37,[11,31,67]),(47,[5,11,31]),(53,[19,61,67]),(59,[1,31]),(71,[1,19])],[(5,[7,29,47,53]),(11,[0,3,7,47,53]),(13,[37,53,59,71]),(17,[3,29,53,59,71]),(19,[1,7,29]),(23,[0,1,3,71]),(31,[3,7,29,37,47,59]),(41,[1,53,59]),(43,[1,3,29,59]),(61,[]),(67,[]),(79,[]),(83,[])]⟩

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
private theorem ok18 : check group18 = true := by decide +kernel

private def group19 : Group :=
  ⟨355606647501,5795039183195155465,177741527040,2894801126031360000,[3,7,23,37,47,67,71,89],[5,11,13,17,19,29,31,41,43,53,59,61,83],33299,[(6531,5423),(6524,28939559),(6529,42973535),(6530,226645991),(6525,654129047),(6521,683890535),(6527,744987815),(6528,1068419495),(6522,1354931591),(6517,3910504247),(6519,20738579615),(6520,29742100895),(6523,52372105343),(6526,55404540455),(6518,881720361455),(6516,279481031260919)],[],[43,59,61,83],[(3,[19,31,53]),(7,[11]),(23,[5,43,83]),(37,[11,13,83]),(47,[0,11,53]),(67,[1,13,41]),(71,[29,53,59]),(89,[5,17,83])],[(5,[7,23,67]),(11,[0,1,7,37,67]),(13,[1,67,89]),(17,[7,23,71]),(19,[3,7,23,37]),(29,[7,67,71,89]),(31,[1,3,23,67]),(41,[37,67,71,89]),(43,[]),(53,[0,1,3,71]),(59,[]),(61,[]),(83,[])]⟩

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
private theorem ok19 : check group19 = true := by decide +kernel

private def group20 : Group :=
  ⟨2118191403729,940905892778116265,1057635532800,470405182980096000,[3,17,19,23,31,37,41,43,47],[5,7,11,13,29,53,59,61,71,73,79,83],30039,[(8578,5767),(8581,333487),(8579,9083815),(8576,123633895),(8580,752286535),(8575,7525567255),(8577,7789612831),(8574,679052906311)],[],[73,79,83],[(3,[5,29,53]),(17,[0,7,71,73]),(19,[1,5,7,53]),(23,[1,29,71]),(31,[0,1,61,73]),(37,[11,13,73]),(41,[1,7,11,13]),(43,[0,1,59]),(47,[0,11,59,79])],[(5,[0,3,19,37,43]),(7,[1,3,17,47]),(11,[17,43]),(13,[0,17,37]),(29,[3,19,47]),(53,[1,17,37,43]),(59,[0,19,23,37]),(61,[1,3,17,19,37,41]),(71,[0,19,41]),(73,[]),(79,[]),(83,[])]⟩

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
private theorem ok20 : check group20 = true := by decide +kernel

private def group21 : Group :=
  ⟨3477886719801,525954166694379115,1734949601280,262864965242880000,[3,13,17,29,37,41,43,47,59],[5,7,11,19,23,31,53,61,67,71,79,83],1591,[(5150,1260605),(5149,240053429),(5148,867988685),(5147,2401756973)],[],[79,83],[(3,[7,71]),(13,[0,1,5,11,53]),(17,[19,61,67]),(29,[0,7,11]),(37,[11,31,53]),(41,[7,53,71]),(43,[5,7,19,23,31]),(47,[53,61,79]),(59,[1,71,79])],[(5,[0,43,59]),(7,[0,3,29,41,43]),(11,[0,13,29,37]),(19,[1,41,43]),(23,[13,43,59]),(31,[13,37,43,47]),(53,[1,13,17,29,37]),(61,[0,1,41,47]),(67,[1,13,29,41]),(71,[1,3,13,17]),(79,[]),(83,[])]⟩

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
private theorem ok21 : check group21 = true := by decide +kernel

private def group22 : Group :=
  ⟨4264811227599,483199453879023035,2129960448000,241566162930892800,[3,13,19,23,31,41,47,59,71],[5,7,11,17,29,37,43,53,61,67,83,89],36049,[(6397,13702885),(6398,51110653),(6399,426927349),(6400,1424905405)],[],[53,89],[(3,[1,5,11,29,37]),(13,[5,17,29,43]),(19,[17,53]),(23,[5,43,83]),(31,[11,29,43,83]),(41,[0,7,17,67]),(47,[37,61,83]),(59,[5,7,17,43]),(71,[29,67,83])],[(5,[3,13,19,23,59]),(7,[1,13,23,47,59,71]),(11,[0,13,19,47]),(17,[0,3,31,41,47,59]),(29,[1,3,13,19,23]),(37,[0,3,19,41,47]),(43,[23,41,47,59]),(53,[]),(61,[0,3,13,31]),(67,[13,31,47,71]),(83,[0,13,23,71]),(89,[])]⟩

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
private theorem ok22 : check group22 = true := by decide +kernel

private def group23 : Group :=
  ⟨4340059583457,473921804691844355,2167003238400,236910359347200000,[3,13,19,23,31,37,53,59,71],[5,7,11,17,29,41,43,47,61,67,73,101],181263,[(3430,2365),(3428,247703005),(3427,318475503709),(3429,3269892052933)],[],[73,101],[(3,[0,5,43,73]),(13,[17,43,47]),(19,[11,17,43,47]),(23,[0,41,73]),(31,[0,5,47,61]),(37,[1,11,101]),(53,[5,29,47]),(59,[0,5,43,67]),(71,[1,7,11,43,67])],[(5,[23,31,37,53,59,71]),(7,[1,13,19,23,53,71]),(11,[23,53,59,71]),(17,[0,1,19,31,37,71]),(29,[3,19,37,59]),(41,[1,13,23,37,59]),(43,[0,1,31,53,71]),(47,[0,13,23,71]),(61,[3,23,31,71]),(67,[1,3,13,23]),(73,[]),(101,[])]⟩

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
private theorem ok23 : check group23 = true := by decide +kernel

private def group24 : Group :=
  ⟨4340059583457,483306394883762065,2167003238400,241648566534144000,[3,13,19,23,31,37,53,59,71],[5,7,11,17,29,41,43,47,61,67,73,103],181263,[(3801,119892815),(3799,252608015),(3800,43908623927),(3798,324781949327)],[],[73,103],[(3,[0,5,43,73]),(13,[17,43,47]),(19,[11,17,43,47]),(23,[0,41,73]),(31,[0,5,47,61]),(37,[5,17,29,41]),(53,[5,29,47]),(59,[0,5,43,67]),(71,[1,7,11,43,67])],[(5,[23,31,37,53,59,71]),(7,[1,13,19,23,53,71]),(11,[23,53,59,71]),(17,[0,1,19,31,37,71]),(29,[3,19,37,59]),(41,[1,13,23,37,59]),(43,[0,1,31,53,71]),(47,[0,13,23,71]),(61,[3,23,31,71]),(67,[1,3,13,23]),(73,[]),(103,[])]⟩

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
private theorem ok24 : check group24 = true := by decide +kernel

private def group25 : Group :=
  ⟨4690594219047,439337610511030595,2342956492800,219605602664448000,[3,11,23,29,31,37,47,59,67],[5,7,13,17,19,41,43,53,61,71,83,89],2697,[(6679,2173),(6678,13206805),(6676,20888413),(6677,57352391005)],[],[61,71],[(3,[0,71]),(11,[0,7,19,89]),(23,[13,41,89]),(29,[0,41,43,89]),(31,[7,17,61,83]),(37,[41,71,89]),(47,[0,43,61]),(59,[0,7,17,19]),(67,[13,19,41])],[(5,[0,29,31,67]),(7,[3,11,31,37,59]),(13,[1,3,29]),(17,[11,31,37,67]),(19,[3,31,47]),(41,[11,23,29,31,47,59]),(43,[3,29,31,37]),(53,[11,37,59,67]),(61,[]),(71,[]),(83,[1,23,29,31,37,67]),(89,[23,29,59,67])]⟩

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
private theorem ok25 : check group25 = true := by decide +kernel

private def group26 : Group :=
  ⟨5065007175969,333717541978696645,2529511649280,166425848709120000,[3,13,19,23,29,37,47,71,83],[5,7,11,17,31,41,43,53,59,61,67,73],111,[(1699,4163555),(1697,78026123),(1698,4845999515),(1696,224258224091)],[],[59,67],[(3,[5,59]),(13,[1,53,61]),(19,[0,11,53,73]),(23,[41,53,73]),(29,[0,5,31,53]),(37,[1,5,7,31]),(47,[0,53]),(71,[5,17,73]),(83,[43,53,59,73])],[(5,[0,19,37,71]),(7,[0,19,29,37,83]),(11,[19,47,83]),(17,[3,13,37,47,71]),(31,[0,13,19,83]),(41,[0,19,23,29,47]),(43,[1,3,23,37,71]),(53,[0,1,3,71]),(59,[]),(61,[0,3,13,19,29]),(67,[]),(73,[19,23,71,83])]⟩

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
private theorem ok26 : check group26 = true := by decide +kernel

private def groups : List Group := [group1,group2,group3,group4,group5,group6,group7,group8,group9,group10,group11,group12,group13,group14,group15,group16,group17,group18,group19,group20,group21,group22,group23,group24,group25,group26]

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
private theorem checked : groups.all check = true := by
  simp only [groups,List.all_cons,List.all_nil,Bool.true_and,
    ok1,ok2,ok3,ok4,ok5,ok6,ok7,ok8,ok9,ok10,ok11,ok12,ok13,ok14,ok15,ok16,ok17,ok18,ok19,ok20,ok21,ok22,ok23,ok24,ok25,ok26]

def rows : List Row := groups.flatMap entries

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
theorem size : rows.length = 336 := by decide +kernel

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
private theorem aligned : groups.map key = supports := by decide +kernel

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
private theorem fromGroup (r : Group) (ok : check r = true)
    {P Q S R : Finset ℕ}
    (pr : ∀ p ∈ P ∪ Q, Nat.Prime p ∧ 2 < p ∧ p ≤ 113)
    (eq : key r = (A P,A Q)) (sub : S ⊆ P) (inc : R ⊆ Q)
    (nec : Necessary P Q S) (nr : Sage.NecessaryR Q P R) :
    ∃ i : ℕ, ((i,3*A P*A S,A Q*A R),A P,A Q,T P,T Q) ∈ entries r := by
  unfold check at ok
  obtain ⟨pn,qn,pp,qp,ap,aq,tp,tq,lc,lp,rc,rp⟩ := of_decide_eq_true ok
  obtain ⟨pa,pt⟩ := Quince.fromList r.ps pn
  obtain ⟨qa,qt⟩ := Quince.fromList r.qs qn
  change (r.a,r.b) = (A P,A Q) at eq
  obtain ⟨ea,eb⟩ := Prod.mk.inj eq
  have ep := Rose.uniqueSupport P r.ps.toFinset
    (fun p h => (pr p (Finset.mem_union.mpr (Or.inl h))).1)
    (fun p h => pp p (List.mem_toFinset.mp h)) (ea.symm.trans (pa.trans ap).symm)
  have eq' := Rose.uniqueSupport Q r.qs.toFinset
    (fun q h => (pr q (Finset.mem_union.mpr (Or.inr h))).1)
    (fun q h => qp q (List.mem_toFinset.mp h)) (eb.symm.trans (qa.trans aq).symm)
  subst P Q
  have lf := Sage.byPivots r.ps r.qs r.hs r.left rhs [r.f] S sub pn lc lp (paritySum nec)
  have rg := Sage.byPivots r.qs r.ps r.js r.right Sage.rhsR (r.labels.map Prod.snd)
    R inc qn rc rp (Sage.paritySumR nr)
  have hf : A S = r.f := List.mem_singleton.mp lf
  obtain ⟨⟨i,g⟩,m,hg⟩ := List.mem_map.mp rg
  change g = A R at hg
  rw [pa.trans ap,qa.trans aq,pt.trans tp,qt.trans tq,hf,← hg]
  exact ⟨i,List.mem_map.mpr ⟨(i,g),m,rfl⟩⟩

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
theorem indexed (P Q : Finset ℕ) (dis : Disjoint P Q) (three : 3 ∈ P)
    (pr : ∀ p ∈ P ∪ Q, Nat.Prime p ∧ 2 < p ∧ p ≤ 113)
    (sel : (A P,A Q) ∈ supports)
    (f g : ℕ) (fd : f ∣ A P) (gd : g ∣ A Q) (af : A P*f%8 = 7) (bg : A Q*g%8 = 7)
    (rp : ∀ p ∈ P, ∃ w : ℕ, w < p ∧ A Q*g*w^2%p = 2%p)
    (rq : ∀ p ∈ Q, ∃ w : ℕ, w < p ∧ (3*A P*f*w^2+2)%p = 0) :
    ∃ i : ℕ, ((i,3*A P*f,A Q*g),A P,A Q,T P,T Q) ∈ rows := by
  obtain ⟨S,R,sub,inc,fs,gr,lp,lq⟩ :=
    supportBits P Q dis three pr f g fd gd false rp rq
  change f = A S at fs
  change g = A R at gr
  rw [fs] at af
  rw [gr] at bg
  have odd (p : ℕ) (h : p ∈ P ∪ Q) : p%2 = 1 := by
    obtain ⟨prime,lo,_⟩ := pr p h
    exact Nat.odd_iff.mp (prime.odd_of_ne_two (by omega))
  have nec := necessary sub (fun p h => odd p (Finset.mem_union.mpr (Or.inl h))) af lq
  have nr := Sage.necessaryR inc (fun p h => odd p (Finset.mem_union.mpr (Or.inr h))) bg lp
  rw [← aligned] at sel
  obtain ⟨r,m,eq⟩ := List.mem_map.mp sel
  obtain ⟨i,row⟩ := fromGroup r (List.all_eq_true.mp checked r m) pr eq sub inc nec nr
  rw [fs,gr]
  exact ⟨i,List.mem_flatMap.mpr ⟨r,m,row⟩⟩

def limits (U W t v K : ℕ) : Prop :=
  K ≤ (2^108)^(2^17) ∧
  (∀ j : ℕ, j ≤ 17 → ¬ 2^(j+3) ∣ t → K ≤ (18*U)^(2^j)) ∧
  (∀ j : ℕ, j ≤ 17 → ¬ 2^(j+2) ∣ v → K ≤ (18*W)^(2^j))

def ProvenRows : Prop :=
  ∀ i a b U W t v u w : ℕ, ((i,a,b),U,W,t,v) ∈ rows →
    0 < u → 0 < w → limits U W t v (b*w^2+1) → a*u^2+2 ≠ b*w^2

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
theorem solve (allRows : ProvenRows) : OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R2.H2 := by
  intro P Q dis three pr aa bb tt vv sel f g fd gd af bg a b rp rq u v up vp K maxK ta tb
  obtain ⟨i,row⟩ := indexed P Q dis three pr sel f g fd gd af bg rp rq
  exact allRows i a b aa bb tt vv u v row up vp ⟨maxK,ta,tb⟩

end JadeIndex

namespace KiteDove

namespace Cove28

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
lemma orth (A B U V Z x y : ℤ)
    (aux : B*V^2-A*U^2=2*Z^2) (sol : B*y^2-A*x^2=2)
    (ox : x%2=1) (oy : y%2=1) (oU : U%2=1) (oV : V%2=1)
    (oA : A%2=1) (oB : B%2=1) :
    ∃ w t : ℤ, w^2-(A*B)*t^2=Z^2 ∧ U=x*w+B*y*t ∧
      V=y*w+A*x*t ∧ 2*w=B*V*y-A*U*x := by
  have oddMul (a b : ℤ) (ha : a%2=1) (hb : b%2=1) : (a*b)%2=1 := by
    rw [Int.mul_emod, ha, hb, one_mul, show (1:ℤ)%2=1 by decide]
  let w := (B*V*y-A*U*x)/2
  let t := (U*y-V*x)/2
  have hw : 2*w = B*V*y-A*U*x := by
    have h₁ := oddMul _ _ (oddMul _ _ oB oV) oy
    have h₂ := oddMul _ _ (oddMul _ _ oA oU) ox
    unfold w
    omega
  have ht : 2*t = U*y-V*x := by
    have h₁ := oddMul _ _ oU oy
    have h₂ := oddMul _ _ oV ox
    unfold t
    omega
  have hu : U = x*w+B*y*t := by
    apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
    calc
      2*U = (B*y^2-A*x^2)*U := by rw [sol]
      _ = x*(B*V*y-A*U*x)+B*y*(U*y-V*x) := by ring
      _ = 2*(x*w+B*y*t) := by rw [← hw, ← ht]; ring
  have hv : V = y*w+A*x*t := by
    apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
    calc
      2*V = (B*y^2-A*x^2)*V := by rw [sol]
      _ = y*(B*V*y-A*U*x)+A*x*(U*y-V*x) := by ring
      _ = 2*(y*w+A*x*t) := by rw [← hw, ← ht]; ring
  refine ⟨w, t, ?_, hu, hv, hw⟩
  apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
  calc
    2*(w^2-(A*B)*t^2) = (B*y^2-A*x^2)*(w^2-(A*B)*t^2) := by rw [sol]
    _ = B*(y*w+A*x*t)^2-A*(x*w+B*y*t)^2 := by ring
    _ = 2*Z^2 := by rw [← hu, ← hv]; exact aux

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
lemma primitiveW (A B U V Z x y w t : ℤ)
    (prim : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ Z → (p:ℤ) ∣ U → (p:ℤ) ∣ V → False)
    (unitD : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ Z → ¬ (p:ℤ) ∣ A*B)
    (norm : w^2-(A*B)*t^2=Z^2)
    (u : U=x*w+B*y*t) (v : V=y*w+A*x*t) : Nat.Coprime w.natAbs Z.natAbs := by
  apply Nat.coprime_of_dvd
  intro p hp hw hz
  have cast (n : ℤ) : (p:ℤ) ∣ n ↔ p ∣ n.natAbs := by
    rw [← Int.dvd_natAbs, Int.natCast_dvd_natCast]
  have pw := (cast w).mpr hw
  have pz := (cast Z).mpr hz
  have cut : (p:ℤ) ∣ (A*B)*t^2 := by
    rw [show (A*B)*t^2 = w^2-Z^2 by linarith only [norm]]
    exact dvd_sub (dvd_pow pw (by decide : 2 ≠ 0)) (dvd_pow pz (by decide : 2 ≠ 0))
  rw [cast, Int.natAbs_mul, hp.dvd_mul] at cut
  have tsq := cut.resolve_left (fun h => unitD p hp pz ((cast (A*B)).mpr h))
  rw [sq, Int.natAbs_mul, hp.dvd_mul] at tsq
  have pt := (cast t).mpr (tsq.elim id id)
  apply prim p hp pz
  · rw [u]
    exact dvd_add (dvd_mul_of_dvd_right pw _) (dvd_mul_of_dvd_right pt _)
  · rw [v]
    exact dvd_add (dvd_mul_of_dvd_right pw _) (dvd_mul_of_dvd_right pt _)

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
lemma splitSquare (a b D t : ℕ) (ap : 0 < a) (bp : 0 < b)
    (cop : Nat.Coprime a b) (he : a*b = D*t^2) :
    ∃ g h r s : ℕ, g*h = D ∧ a = g*r^2 ∧ b = h*s^2 := by
  have tp : 0 < t := by
    by_contra! h
    have pos := Nat.mul_pos ap bp
    rw [he, show t = 0 by omega, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero] at pos
    omega
  have dt : t ∣ a*b := by
    rw [he, sq]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  obtain ⟨r,s,h1,h2,h3⟩ := Nat.dvd_mul.mp dt
  have ra : r ∣ a := by assumption
  have sb : s ∣ b := by assumption
  have ts : t = r*s := by
    first
    | assumption
    | exact Eq.symm (by assumption)
  have prod : r^2*s^2 ∣ a*b := by
    rw [he, ts, mul_pow]
    exact dvd_mul_left _ _
  have dr : r^2 ∣ a := by
    apply ((Nat.Coprime.of_dvd_left ra cop).pow_left 2).dvd_of_dvd_mul_right
    exact dvd_trans (dvd_mul_right _ _) prod
  have ds : s^2 ∣ b := by
    apply ((Nat.Coprime.of_dvd_left sb cop.symm).pow_left 2).dvd_of_dvd_mul_left
    exact dvd_trans (dvd_mul_left _ _) prod
  obtain ⟨g,ag⟩ := dr
  obtain ⟨h,bh⟩ := ds
  rw [Nat.mul_comm] at ag bh
  refine ⟨g,h,r,s,?_,ag,bh⟩
  apply Nat.eq_of_mul_eq_mul_right (pow_pos tp 2)
  calc
    g*h*t^2 = (g*r^2)*(h*s^2) := by rw [ts]; ring
    _ = a*b := by rw [ag,bh]
    _ = D*t^2 := he

-- Divide |w|+Z and |w|-Z by their common divisor. It is at most 2.
-- The output retains both original equations for later residue tests.
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
lemma parts (W Z D T : ℕ) (large : 1 < Z) (odd : D%2=1)
    (cop : Nat.Coprime W Z) (norm : W^2=Z^2+D*T^2) :
    ∃ c a b r s : ℕ, (c=1 ∨ c=2) ∧ a*b=D ∧
      2*(a*r^2)=c*(W+Z) ∧ 2*(b*s^2)=c*(W-Z) ∧ a*r^2=b*s^2+c*Z := by
  have gt : Z < W := by
    by_contra! h
    have le := Nat.pow_le_pow_left h 2
    have eq : W^2=Z^2 := by omega
    have same : W=Z := by
      by_contra ne
      have hh := Nat.pow_lt_pow_left (show W<Z by omega) (by decide : (2:ℕ) ≠ 0)
      omega
    have z := cop.gcd_eq_one
    rw [same,Nat.gcd_self] at z
    omega
  let L := W+Z
  let R := W-Z
  let e := Nat.gcd L R
  have lp : 0<L := by unfold L; omega
  have rp : 0<R := by unfold R; omega
  have el : e ∣ L := Nat.gcd_dvd_left _ _
  have er : e ∣ R := Nat.gcd_dvd_right _ _
  have twice : e ∣ 2 := by
    have ew : e ∣ 2*W := by
      rw [show 2*W=L+R by unfold L R; omega]
      exact Nat.dvd_add el er
    have ez : e ∣ 2*Z := by
      rw [show 2*Z=L-R by unfold L R; omega]
      exact Nat.dvd_sub el er
    have g := Nat.dvd_gcd ew ez
    rwa [Nat.gcd_mul_left,cop.gcd_eq_one,mul_one] at g
  have prod : L*R = D*T^2 := by
    have sub : R+Z=W := Nat.sub_add_cancel gt.le
    change (W+Z)*R=_
    nlinarith only [norm,congrArg (fun x : ℕ => x^2) sub,congrArg (fun x : ℕ => x*R) sub]
  have te : e ∣ T := by
    rcases (Nat.dvd_prime Nat.prime_two).mp twice with eq|eq
    · rw [eq]; exact one_dvd _
    · have h : 2 ∣ D*T^2 := by
        rw [← prod,← eq]
        exact dvd_mul_of_dvd_left el _
      have ts := (Nat.prime_two.dvd_mul.mp h).resolve_left (by omega)
      rw [sq,Nat.prime_two.dvd_mul] at ts
      rw [eq]
      exact ts.elim id id
  have ep : 0<e := Nat.pos_of_dvd_of_pos twice (by decide)
  obtain ⟨p,hp⟩ := el
  obtain ⟨q,hq⟩ := er
  obtain ⟨t,ht⟩ := te
  have cl : Nat.Coprime p q := by
    have g : Nat.gcd L R=e := rfl
    rw [hp,hq,Nat.gcd_mul_left] at g
    exact Nat.eq_of_mul_eq_mul_left ep (g.trans (mul_one e).symm)
  have pq : p*q=D*t^2 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos ep 2)
    calc
      e^2*(p*q) = (e*p)*(e*q) := by ring
      _ = D*(e*t)^2 := by rw [← hp,← hq,← ht,prod]
      _ = e^2*(D*t^2) := by ring
  have pp : 0<p := by by_contra! h; rw [hp,show p=0 by omega,mul_zero] at lp; omega
  have qp : 0<q := by by_contra! h; rw [hq,show q=0 by omega,mul_zero] at rp; omega
  obtain ⟨a,b,r,s,ab,pr,qs⟩ := splitSquare p q D t pp qp cl pq
  obtain ⟨c,hc⟩ := twice
  have fc : c=1 ∨ c=2 := (Nat.dvd_prime Nat.prime_two).mp ⟨e,hc.trans (mul_comm _ _)⟩
  have hl : 2*(a*r^2)=c*(W+Z) := by
    change 2*(a*r^2)=c*L
    rw [← pr,hp,hc]
    ring
  have hr : 2*(b*s^2)=c*(W-Z) := by
    change 2*(b*s^2)=c*R
    rw [← qs,hq,hc]
    ring
  refine ⟨c,a,b,r,s,fc,ab,hl,hr,?_⟩
  have h : W+Z=W-Z+2*Z := by omega
  rw [h,mul_add,show c*(2*Z)=2*(c*Z) by ring] at hl
  omega

-- A primitive auxiliary point forces every integral solution to split
-- through a divisor a of the small squarefree kernel A*B. Both signs
-- of w are allowed. The residue tests use the equation for 2*w.
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem descent (A B U V Z x y : ℤ)
    (aux : B*V^2-A*U^2=2*Z^2) (sol : B*y^2-A*x^2=2)
    (ox : x%2=1) (oy : y%2=1) (oU : U%2=1) (oV : V%2=1)
    (oA : A%2=1) (oB : B%2=1) (pos : 0 < A*B) (large : 1 < Z)
    (prim : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ Z → (p:ℤ) ∣ U → (p:ℤ) ∣ V → False)
    (unitD : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ Z → ¬ (p:ℤ) ∣ A*B) :
    ∃ (w : ℤ) (c a b r s : ℕ), 2*w=B*V*y-A*U*x ∧
      (c=1 ∨ c=2) ∧ a*b=(A*B).natAbs ∧
      2*(a*r^2)=c*(w.natAbs+Z.natAbs) ∧ 2*(b*s^2)=c*(w.natAbs-Z.natAbs) ∧
      a*r^2=b*s^2+c*Z.natAbs := by
  obtain ⟨w,t,norm,u,v,eq⟩ := orth A B U V Z x y aux sol ox oy oU oV oA oB
  have cop := primitiveW A B U V Z x y w t prim unitD norm u v
  have odd : (A*B).natAbs%2=1 := by
    have q : (A*B)%2=1 := by rw [Int.mul_emod,oA,oB]; decide
    omega
  have h : w.natAbs^2=Z.natAbs^2+(A*B).natAbs*t.natAbs^2 := by
    have e : (w.natAbs:ℤ)^2=(Z.natAbs:ℤ)^2+((A*B).natAbs:ℤ)*(t.natAbs:ℤ)^2 := by
      rw [Int.natCast_natAbs,Int.natCast_natAbs,Int.natCast_natAbs,Int.natCast_natAbs,
        sq_abs,sq_abs,sq_abs,abs_of_pos pos]
      linarith only [norm]
    exact_mod_cast e
  obtain ⟨c,a,b,r,s,rest⟩ := parts _ _ _ _ (by omega : 1 < Z.natAbs) odd cop h
  exact ⟨w,c,a,b,r,s,eq,rest⟩

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
lemma oddInputs (A B x y : ℤ) (a : A%2=1) (b : B%2=1)
    (sol : B*y^2-A*x^2=2) : x%2=1 ∧ y%2=1 := by
  have x1 : (A*x^2)%2=x%2 := by
    rw [Int.mul_emod,a,one_mul,Int.emod_emod,sq,Int.mul_emod]
    rcases (show x%2=0 ∨ x%2=1 by omega) with z|z <;> rw [z] <;> decide
  have y1 : (B*y^2)%2=y%2 := by
    rw [Int.mul_emod,b,one_mul,Int.emod_emod,sq,Int.mul_emod]
    rcases (show y%2=0 ∨ y%2=1 by omega) with z|z <;> rw [z] <;> decide
  by_contra h
  obtain ⟨i,hi⟩ : (2:ℤ) ∣ x := ⟨x/2, by omega⟩
  obtain ⟨j,hj⟩ : (2:ℤ) ∣ y := ⟨y/2, by omega⟩
  have eq : 4*(B*j^2-A*i^2)=2 := by rw [← sol,hi,hj]; ring
  omega

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
lemma primeSeparate (k l : ℤ) (ok : Nat.Coprime k.natAbs l.natAbs)
    (p : ℕ) (hp : p.Prime) (a : (p:ℤ) ∣ k) : ¬ (p:ℤ) ∣ l := by
  intro b
  rw [← Int.dvd_natAbs, Int.natCast_dvd_natCast] at a b
  have bad := Nat.dvd_gcd a b
  rw [ok.gcd_eq_one] at bad
  exact hp.not_dvd_one bad

end Cove28

namespace Dove28

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
def primes : List Nat :=
  [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,
   67,71,73,79,83,89,97,101,103,107,109,113]

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
def sign (x : Nat) : Int := if x=0 then 0 else if x=1 then 1 else -1

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
def chi (p x : Nat) : Int := sign ((x%p)^((p-1)/2)%p)

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem birchChiTable :
    ∀ p ∈ primes,
      (2 < p ∧ (p-1)*(p-1)%p = 1) ∧
      (∀ t ∈ List.range p, t^((p-1)/2)%p ∈ [0, 1, p-1]) ∧
      (∀ a ∈ [0, 1, p-1], ∀ b ∈ [0, 1, p-1],
        sign (a*b%p) = sign a * sign b) := by
  have check : (primes.all fun p =>
      decide (2 < p ∧ (p-1)*(p-1)%p = 1) &&
      (((List.range p).all fun t => decide (t^((p-1)/2)%p ∈ [0, 1, p-1])) &&
       ([0, 1, p-1].all fun a => [0, 1, p-1].all fun b =>
         decide (sign (a*b%p) = sign a * sign b)))) = true := by
    decide +kernel
  simpa only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] using check

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem chiMul {p : Nat} (hp : p ∈ primes) (x y : Nat) :
    chi p (x*y) = chi p x * chi p y := by
  obtain ⟨⟨lo, _⟩, powers, products⟩ := birchChiTable p hp
  have pos : 0 < p := Nat.lt_trans (by decide : 0 < 2) lo
  have h (n : Nat) : (n%p)^((p-1)/2)%p ∈ [0, 1, p-1] :=
    powers (n%p) (List.mem_range.mpr (Nat.mod_lt n pos))
  unfold chi
  rw [← Nat.pow_mod (x*y), Nat.mul_pow,
    Nat.mul_mod (x^((p-1)/2)) (y^((p-1)/2)) p, Nat.pow_mod x, Nat.pow_mod y]
  exact products _ (h x) _ (h y)

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem large {p : Nat} (hp : p ∈ primes) : 2 < p := (birchChiTable p hp).1.1

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem inheritSmall {p a : Nat} (pm : p ∈ primes) (ad : a ∣ p) :
    a = 1 ∨ a = p := by
  have tab : primes.all (fun q =>
      decide (0 < q) && (List.range (q+1)).all
        (fun k => decide (k ∣ q → k = 1 ∨ k = q))) = true := by
    decide +kernel
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_range] at tab
  have hp := tab p pm
  exact hp.2 a (Nat.lt_succ_of_le (Nat.le_of_dvd hp.1 ad)) ad

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem inheritProd {F : Nat → Prop} (one : F 1)
    (mul : ∀ a b, F a → F b → F (a*b))
    (S : List Nat) (ok : ∀ p ∈ S, p ∈ primes ∧ F p)
    {d : Nat} (hd : d ∣ S.prod) : F d := by
  induction S generalizing d with
  | nil =>
    rw [List.prod_nil] at hd
    rw [Nat.eq_one_of_dvd_one hd]
    exact one
  | cons p S ih =>
    have hp := ok p List.mem_cons_self
    have tail : ∀ q ∈ S, q ∈ primes ∧ F q :=
      fun q hq => ok q (List.mem_cons_of_mem p hq)
    rw [List.prod_cons] at hd
    obtain ⟨a, b, ha, hb, eq⟩ := Nat.dvd_mul.mp hd
    have fa : F a := by
      rcases inheritSmall hp.1 ha with e | e
      · rw [e]
        exact one
      · rw [e]
        exact hp.2
    rw [← eq]
    exact mul a b fa (ih tail hb)

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
def psi (D p x : Nat) : Int :=
  if p ∣ x then chi p (p-1)*chi p (D/x) else chi p x

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem dividesProduct {p a b : Nat} (hp : p ∈ primes)
    (div : p ∣ a*b) : p ∣ a ∨ p ∣ b := by
  obtain ⟨i,j,hi,hj,prod⟩ := Nat.dvd_mul.mp div
  have iv : i ∣ p := ⟨j,prod.symm⟩
  rcases inheritSmall hp iv with e|e
  · rw [e,Nat.one_mul] at prod
    exact Or.inr (prod ▸ hj)
  · exact Or.inl (e ▸ hi)

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem chiZero {p a : Nat} (hp : p ∈ primes) (h : p ∣ a) : chi p a=0 := by
  have table : primes.all (fun q => decide (chi q 0=0)) = true := by decide +kernel
  have zero := of_decide_eq_true (List.all_eq_true.mp table p hp)
  unfold chi at *
  rw [Nat.mod_eq_zero_of_dvd h]
  rw [Nat.zero_mod] at zero
  exact zero

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem clean {p a b : Nat} (hp : p ∈ primes)
    (nz : chi p (a*b) ≠ 0) : chi p a*chi p a=1 ∧ ¬ p ∣ a := by
  have ha : chi p a ≠ 0 := by
    intro e
    rw [chiMul hp,e,Int.zero_mul] at nz
    exact nz rfl
  refine ⟨?_,fun h => ha (chiZero hp h)⟩
  unfold chi sign at ha ⊢
  split <;> rename_i hh
  · rw [if_pos hh] at ha
    exact False.elim (ha rfl)
  · split <;> decide

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem mulLeft {D p x y : Nat} (hp : p ∈ primes)
    (ok : p ∣ D → chi p (D/p) ≠ 0) (dv : x*y ∣ D) (px : p ∣ x) :
    psi D p (x*y) = psi D p x * psi D p y := by
  obtain ⟨z,hz⟩ := dv
  obtain ⟨u,hu⟩ := px
  have prod : D = p*(y*(u*z)) := by
    rw [hz,hu,Nat.mul_assoc p u y,Nat.mul_comm u y,Nat.mul_assoc p,Nat.mul_assoc y]
  have pp : 0 < p := Nat.lt_trans (by decide : 0 < 2) (large hp)
  have nz := ok ⟨_,prod⟩
  rw [prod,Nat.mul_div_cancel_left _ pp] at nz
  obtain ⟨unit,ny⟩ := clean hp nz
  have dp : 0 < D := by
    apply Classical.byContradiction
    intro h
    have d0 : D=0 := by omega
    have bad : chi p (D/p)=0 := by
      rw [d0,Nat.zero_div]
      exact chiZero hp (Nat.dvd_zero p)
    exact ok ⟨_,prod⟩ bad
  have xp : 0 < x := Nat.pos_of_dvd_of_pos
    (show x ∣ D from ⟨y*z,by rw [hz,Nat.mul_assoc]⟩) dp
  have xyp : 0 < x*y := Nat.pos_of_dvd_of_pos ⟨z,hz⟩ dp
  have hxy : p ∣ x*y := Nat.dvd_trans ⟨u,hu⟩ (Nat.dvd_mul_right x y)
  have q : D/x=y*z := by rw [hz,Nat.mul_assoc,Nat.mul_div_cancel_left _ xp]
  have r : D/(x*y)=z := by rw [hz,Nat.mul_div_cancel_left _ xyp]
  have px : p ∣ x := ⟨u,hu⟩
  simp only [psi,if_pos px,if_pos hxy,if_neg ny,q,r,chiMul hp y z]
  rw [Int.mul_comm (chi p y) (chi p z),← Int.mul_assoc (chi p (p-1)),
      Int.mul_assoc _ (chi p y) (chi p y),unit,Int.mul_one]

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem psiMul {D p x y : Nat} (hp : p ∈ primes)
    (ok : p ∣ D → chi p (D/p) ≠ 0) (dv : x*y ∣ D) :
    psi D p (x*y) = psi D p x * psi D p y := by
  by_cases px : p ∣ x
  · exact mulLeft hp ok dv px
  by_cases py : p ∣ y
  · rw [Nat.mul_comm x y,Int.mul_comm]
    exact mulLeft hp ok (by rw [Nat.mul_comm]; exact dv) py
  have n : ¬ p ∣ x*y := fun h => (dividesProduct hp h).elim px py
  simp only [psi, if_neg n, if_neg px, if_neg py, chiMul hp]

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
def weightD (D : Nat) (T : List Nat) (x : Nat) : Int :=
  (T.map (fun p => psi D p x)).prod

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem constantWeight {D : Nat} {T S : List Nat}
    (ok : ∀ p ∈ T, p ∈ primes ∧ (p ∣ D → chi p (D/p) ≠ 0))
    (one : weightD D T 1 = 1)
    (support : ∀ p ∈ S, p ∈ primes ∧ weightD D T p = 1)
    (eq : S.prod = D) {d : Nat} (hd : d ∣ D) : weightD D T d = 1 := by
  have mult (x y : Nat) (dv : x*y ∣ D) (L : List Nat)
      (valid : ∀ p ∈ L, p ∈ primes ∧ (p ∣ D → chi p (D/p) ≠ 0)) :
      weightD D L (x*y) = weightD D L x * weightD D L y := by
    induction L with
    | nil => exact (Int.one_mul 1).symm
    | cons p ps ih =>
      have hp := valid p List.mem_cons_self
      have rest : ∀ q ∈ ps, q ∈ primes ∧ (q ∣ D → chi q (D/q) ≠ 0) :=
        fun q hq => valid q (List.mem_cons_of_mem p hq)
      change psi D p (x*y) * weightD D ps (x*y) =
        (psi D p x * weightD D ps x) * (psi D p y * weightD D ps y)
      rw [psiMul hp.1 hp.2 dv, ih rest,
        Int.mul_assoc (psi D p x) (psi D p y),
        Int.mul_assoc (psi D p x) (weightD D ps x),
        ← Int.mul_assoc (psi D p y) (weightD D ps x) (weightD D ps y),
        Int.mul_comm (psi D p y) (weightD D ps x),
        Int.mul_assoc (weightD D ps x) (psi D p y) (weightD D ps y)]
  have ds : d ∣ S.prod := by rw [eq]; exact hd
  refine inheritProd (F := fun x => x ∣ D → weightD D T x = 1)
    (fun _ => one) ?_ S ?_ ds hd
  · intro x y hx hy dv
    have dx : x ∣ D := Nat.dvd_trans (show x ∣ x*y from ⟨y,rfl⟩) dv
    have dy : y ∣ D := Nat.dvd_trans (show y ∣ x*y from ⟨x,Nat.mul_comm x y⟩) dv
    rw [mult x y dv T ok, hx dx, hy dy, Int.one_mul]
  · intro p hp
    exact ⟨(support p hp).1, fun _ => (support p hp).2⟩

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem plusChi {p x r z : Nat} (hp : p ∈ primes) (nz : chi p z ≠ 0)
    (eq : x*r^2%p=z%p) : chi p x=chi p z := by
  have hit : chi p (x*r^2) = chi p z := by
    unfold chi
    rw [eq]
  rw [chiMul hp x (r^2), Nat.pow_two r, chiMul hp r r] at hit
  have trich : chi p r = 0 ∨ chi p r = 1 ∨ chi p r = -1 := by
    unfold chi sign
    split
    · exact Or.inl rfl
    · split
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  rcases trich with e | e | e
  · simp only [e, Int.mul_zero] at hit
    exact False.elim (nz hit.symm)
  · simp only [e, Int.mul_one] at hit
    exact hit
  · rw [e, show (-1 : Int)*(-1) = 1 by decide, Int.mul_one] at hit
    exact hit

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem minusChi {p x r z : Nat} (hp : p ∈ primes) (nz : chi p z ≠ 0)
    (eq : (x*r^2+z)%p=0) : chi p (p-1)*chi p x=chi p z := by
  rw [← chiMul hp (p-1) x]
  apply plusChi (r := r) hp nz
  rw [Nat.mul_assoc]
  have lp := large hp
  have shift : (p-1)*(x*r^2)+(x*r^2+z) = p*(x*r^2)+z := by
    rw [← Nat.add_assoc, ← Nat.succ_mul, show (p-1).succ = p by omega]
  calc
    _ = ((p-1)*(x*r^2)+(x*r^2+z))%p := by
      rw [Nat.add_mod ((p-1)*(x*r^2)) (x*r^2+z) p, eq, Nat.add_zero, Nat.mod_mod]
    _ = z%p := by
      rw [shift, Nat.add_mod, Nat.mul_mod p (x*r^2) p, Nat.mod_self, Nat.zero_mul,
        Nat.zero_mod, Nat.zero_add, Nat.mod_mod]

-- Transfer the difference of the two squares to the active character.
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem ramified {D p a b r s z : Nat} (hp : p ∈ primes)
    (div : p ∣ D) (dp : 0 < D) (eq : a*b = D)
    (nz : chi p z ≠ 0) (diff : a*r^2=b*s^2+z) :
    psi D p a = chi p z := by
  by_cases ha : p ∣ a
  · have ap : 0 < a := Nat.pos_of_dvd_of_pos ⟨b,eq.symm⟩ dp
    have q : D/a=b := by rw [← eq,Nat.mul_div_cancel_left _ ap]
    rw [psi,if_pos ha,q]
    apply minusChi (r := s) hp nz
    rw [← diff]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans ha (Nat.dvd_mul_right _ _))
  · have hb := (dividesProduct hp (show p ∣ a*b by rw [eq]; exact div)).resolve_left ha
    rw [psi,if_neg ha]
    apply plusChi (r := r) hp nz
    rw [diff,Nat.add_mod,
      Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hb (Nat.dvd_mul_right b (s^2))),
      Nat.zero_add,Nat.mod_mod]

-- This only needs the primes in T. The checker need not examine
-- the other divisors of D or trust the search for the auxiliary point.
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem rejectRamified {D z : Nat} {T S : List Nat}
    (dp : 0 < D)
    (ok : ∀ p ∈ T, p ∈ primes ∧ p ∣ D ∧ chi p (D/p) ≠ 0 ∧ chi p z ≠ 0)
    (one : weightD D T 1 = 1)
    (support : ∀ p ∈ S, p ∈ primes ∧ weightD D T p = 1)
    (eq : S.prod = D)
    (negative : (T.map (fun p => chi p z)).prod = -1)
    (a b r s : Nat) (ab : a*b=D) (diff : a*r^2=b*s^2+z) : False := by
  have good : ∀ p ∈ T, p ∈ primes ∧ (p ∣ D → chi p (D/p) ≠ 0) :=
    fun p h => ⟨(ok p h).1,fun _ => (ok p h).2.2.1⟩
  have inherited := constantWeight good one support eq (show a ∣ D from ⟨b,ab.symm⟩)
  have changeSign : T.map (fun p => psi D p a) = T.map (fun p => chi p z) := by
    apply List.map_congr_left
    intro p h
    obtain ⟨hp,dv,_,nz⟩ := ok p h
    exact ramified hp dv dp ab nz diff
  unfold weightD at inherited
  rw [changeSign,negative] at inherited
  exact (by decide : (-1:Int) ≠ 1) inherited

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
def ramTest (D Z : Nat) (S T : List Nat) : Bool :=
  decide (0 < D ∧ S.prod = D ∧ weightD D T 1 = 1) &&
  (S.all fun q => decide (q ∈ primes ∧ weightD D T q = 1)) &&
  ([1,2].all fun c =>
    (T.all fun p => decide (p ∈ primes ∧ p ∣ D ∧ chi p (D/p) ≠ 0 ∧ chi p (c*Z) ≠ 0)) &&
    decide ((T.map (fun p => chi p (c*Z))).prod = -1))

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem checkedRam (D Z : Nat) (S T : List Nat) (h : ramTest D Z S T = true)
    (a b r s c : Nat) (mode : c=1 ∨ c=2) (ab : a*b = D)
    (gap : a*r^2=b*s^2+c*Z) : False := by
  unfold ramTest at h
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨header,support⟩,modes⟩ := h
  obtain ⟨dp,eq,one⟩ := header
  have hc : c ∈ [1,2] := by
    rcases mode with e|e <;> rw [e] <;> decide
  obtain ⟨valid,negative⟩ := modes c hc
  exact rejectRamified dp valid one support eq negative a b r s ab gap

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
structure Row where
  id : Nat
  a : Nat
  b : Nat
  h : Nat
  k : Nat

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
structure Group where
  A : Nat
  B : Nat
  U : Nat
  V : Nat
  Z : Nat
  P : List Nat
  T : List Nat
  rows : List Row

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
def good (g : Group) : Bool :=
  let D := g.A*g.B
  decide (0 < D ∧ 1 < g.Z ∧ g.A%2=1 ∧ g.B%2=1 ∧
    g.U%2=1 ∧ g.V%2=1 ∧ g.B*g.V^2=g.A*g.U^2+2*g.Z^2 ∧
    Nat.gcd g.Z g.U=1 ∧ Nat.gcd g.Z D=1) &&
  ramTest D g.Z g.P g.T &&
  g.rows.all (fun r => decide (r.a=g.A*r.h^2 ∧ r.b=g.B*r.k^2))

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
structure Witness where
  id : Nat
  a : Nat
  b : Nat
  h : Nat
  k : Nat
  A : Nat
  B : Nat
  U : Nat
  V : Nat
  Z : Nat
  P : List Nat
  T : List (Nat × Int)

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
def requested (c : Nat) (q : Nat × Int) : Int :=
  if c=1 then q.2 else chi q.1 2 * q.2

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
def possible (g : Witness) (p j : Nat) : Prop :=
  if p ∣ g.h then (2*j)^2%p=(2*g.B*g.V^2)%p
  else ((2*j)^2+2*g.A*g.U^2)%p=0

instance (g : Witness) (p j : Nat) : Decidable (possible g p j) := by
  unfold possible
  split <;> infer_instance

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
def testAt (g : Witness) (c : Nat) (q : Nat × Int) : Bool :=
  let p := q.1
  let e := requested c q
  let D := g.A*g.B
  decide (p ∈ primes ∧ e ≠ 0) &&
  if p ∣ D then decide (chi p (D/p) ≠ 0 ∧ chi p (c*g.Z)=e)
  else decide (p ∣ g.h ∨ p ∣ g.k) &&
    (List.range p).all fun j => decide (possible g p j →
       chi p (2*c*(j+g.Z))=e ∨ chi p (2*D*c*(j+p-g.Z%p))=e)

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
def pass (g : Witness) : Bool :=
  let D := g.A*g.B
  let T := g.T.map Prod.fst
  decide (0 < D ∧ 1 < g.Z ∧ g.A%2=1 ∧ g.B%2=1 ∧
    g.U%2=1 ∧ g.V%2=1 ∧ g.B*g.V^2=g.A*g.U^2+2*g.Z^2 ∧
    Nat.gcd g.Z g.U=1 ∧ Nat.gcd g.Z D=1 ∧
    g.a=g.A*g.h^2 ∧ g.b=g.B*g.k^2) &&
  decide (g.P.prod = D ∧ weightD D T 1 = 1) &&
  (g.P.all fun t => decide (t ∈ primes ∧ weightD D T t = 1)) &&
  ([1,2].all fun c =>
    (g.T.all (testAt g c)) &&
    decide ((g.T.map (requested c)).prod = -1))

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem mirror {D p c a b r s W Z : Nat} (hp : p ∈ primes) (ab : a*b=D)
    (hl : 2*(a*r^2)=c*(W+Z)) (hr : 2*(b*s^2)=c*(W-Z)) (le : Z≤W)
    (e : Int) (ne : e ≠ 0)
    (test : chi p (2*c*(W%p+Z))=e ∨ chi p (2*D*c*(W%p+p-Z%p))=e) :
    chi p a=e := by
  have twice (x : Nat) : a*(2*x)^2 = 2*(2*(a*x^2)) := by
    rw [Nat.mul_pow, Nat.pow_two 2, Nat.mul_left_comm a (2*2), Nat.mul_assoc 2 2]
  rcases test with h | h
  · rw [← h]
    apply plusChi (r := 2*r) (z := 2*c*(W%p+Z)) hp (by rw [h]; exact ne)
    rw [twice, hl, ← Nat.mul_assoc 2 c,
      Nat.mul_mod (2*c) (W+Z) p, Nat.mul_mod (2*c) (W%p+Z) p,
      Nat.add_mod W Z p, Nat.add_mod (W%p) Z p, Nat.mod_mod]
  · have lp := large hp
    have lt := Nat.mod_lt Z (show 0 < p by omega)
    have add : ((W-Z)+Z%p)%p = W%p := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.sub_add_cancel le]
    have rem : (W-Z)%p = (W%p+p-Z%p)%p := by
      calc
        _ = ((W-Z)+p)%p := by
          rw [Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]
        _ = ((W-Z)+Z%p+(p-Z%p))%p := by
          rw [show (W-Z)+Z%p+(p-Z%p) = (W-Z)+p by omega]
        _ = (W%p+p-Z%p)%p := by
          rw [show W%p+p-Z%p = W%p+(p-Z%p) by omega,
            Nat.add_mod ((W-Z)+Z%p) (p-Z%p) p, add,
            Nat.add_mod (W%p) (p-Z%p) p, Nat.mod_mod]
    have right : a*(2*b*s)^2 = 2*D*c*(W-Z) := by
      rw [Nat.mul_assoc 2 b s, twice, Nat.mul_pow b s, Nat.pow_two b,
        Nat.mul_assoc b b, ← Nat.mul_assoc a b, ab, Nat.mul_left_comm 2 D, hr,
        Nat.mul_assoc (2*D) c, Nat.mul_assoc 2 D]
    rw [← h]
    apply plusChi (r := 2*b*s) (z := 2*D*c*(W%p+p-Z%p)) hp (by rw [h]; exact ne)
    rw [right, Nat.mul_mod (2*D*c) (W-Z) p,
      Nat.mul_mod (2*D*c) (W%p+p-Z%p) p, rem]

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem localConstraint (g : Witness) (a b r s c W : Nat) (q : Nat × Int)
    (dp : 0 < g.A*g.B) (ab : a*b=g.A*g.B)
    (hl : 2*(a*r^2)=c*(W+g.Z)) (hr : 2*(b*s^2)=c*(W-g.Z)) (le : g.Z≤W)
    (diff : a*r^2=b*s^2+c*g.Z)
    (res : ∀ p : Nat, p ∣ g.h ∨ p ∣ g.k → possible g p (W%p))
    (ok : testAt g c q = true) :
    (q.1 ∈ primes ∧ (q.1 ∣ g.A*g.B → chi q.1 (g.A*g.B/q.1) ≠ 0)) ∧
     psi (g.A*g.B) q.1 a = requested c q := by
  unfold testAt at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨hp,ne⟩,test⟩ := ok
  by_cases div : q.1 ∣ g.A*g.B
  · rw [if_pos div] at test
    obtain ⟨valid,eq⟩ := of_decide_eq_true test
    exact ⟨⟨hp,fun _ => valid⟩,(ramified hp div dp ab (by rw [eq]; exact ne) diff).trans eq⟩
  · rw [if_neg div] at test
    simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at test
    have nd : ¬ q.1 ∣ a := fun h => div (Nat.dvd_trans h ⟨b,ab.symm⟩)
    refine ⟨⟨hp,fun h => False.elim (div h)⟩,?_⟩
    rw [psi,if_neg nd]
    have pos := Nat.lt_trans (show 0<2 by decide) (large hp)
    exact mirror hp ab hl hr le _ ne
      (test.2 _ (List.mem_range.mpr (Nat.mod_lt W pos)) (res _ test.1))

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem checkedExtra (g : Witness) (ok : pass g=true)
    (a b r s c W : Nat) (mode : c=1 ∨ c=2)
    (ab : a*b=g.A*g.B)
    (hl : 2*(a*r^2)=c*(W+g.Z)) (hr : 2*(b*s^2)=c*(W-g.Z))
    (diff : a*r^2=b*s^2+c*g.Z)
    (res : ∀ p : Nat, p ∣ g.h ∨ p ∣ g.k → possible g p (W%p)) : False := by
  unfold pass at ok
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨header,eq,one⟩,support⟩,modes⟩ := ok
  have hc : c ∈ [1,2] := by
    rcases mode with e|e <;> rw [e] <;> decide
  obtain ⟨valid,negative⟩ := modes c hc
  have le : g.Z≤W := by
    rcases mode with e|e <;> rw [e] at hl diff <;> omega
  have forced (q : Nat × Int) (hq : q ∈ g.T) :=
    localConstraint g a b r s c W q header.1 ab hl hr le diff res (valid q hq)
  have cond : ∀ p ∈ g.T.map Prod.fst, p ∈ primes ∧
      (p ∣ g.A*g.B → chi p (g.A*g.B/p) ≠ 0) := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact (forced q hq).1
  have inherited := constantWeight cond one support eq (show a ∣ g.A*g.B from ⟨b,ab.symm⟩)
  have matchSigns : (g.T.map Prod.fst).map (fun p => psi (g.A*g.B) p a) =
      g.T.map (requested c) := by
    rw [List.map_map]
    exact List.map_congr_left (fun q hq => (forced q hq).2)
  unfold weightD at inherited
  rw [matchSigns,negative] at inherited
  exact (by decide : (-1:Int) ≠ 1) inherited

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem transfer (g : Group) (ok : good g = true) (m : Row) (mem : m ∈ g.rows)
    (u v : ℤ) : (m.b:ℤ)*v^2-(m.a:ℤ)*u^2 ≠ 2 := by
  intro hit
  unfold good at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨details,run⟩,scales⟩ := ok
  obtain ⟨dp,zp,ao,bo,uo,vo,q,prim,copr⟩ := of_decide_eq_true details
  obtain ⟨sa,sb⟩ := of_decide_eq_true (List.all_eq_true.mp scales m mem)
  let x := (m.h:ℤ)*u
  let y := (m.k:ℤ)*v
  have sol : (g.B:ℤ)*y^2-(g.A:ℤ)*x^2=2 := by
    unfold x y
    rw [sa,sb] at hit
    push_cast at hit
    rw [← hit]
    ring
  have oddA : (g.A:ℤ)%2=1 := by omega
  have oddB : (g.B:ℤ)%2=1 := by omega
  obtain ⟨ox,oy⟩ := Cove28.oddInputs g.A g.B x y oddA oddB sol
  have aux : (g.B:ℤ)*(g.V:ℤ)^2-(g.A:ℤ)*(g.U:ℤ)^2=2*(g.Z:ℤ)^2 := by
    apply sub_eq_iff_eq_add.mpr
    rw [add_comm]
    exact_mod_cast q
  have separate : Nat.Coprime (g.Z:ℤ).natAbs (g.U:ℤ).natAbs := by
    rw [Int.natAbs_natCast,Int.natAbs_natCast]
    exact prim
  have unit : Nat.Coprime (g.Z:ℤ).natAbs ((g.A:ℤ)*(g.B:ℤ)).natAbs := by
    rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,Int.natAbs_natCast]
    exact copr
  obtain ⟨_,c,a,b,r,s,_,mode,ab,_,_,diff⟩ :=
    Cove28.descent g.A g.B g.U g.V g.Z x y aux sol ox oy
      (by omega) (by omega) oddA oddB (by exact_mod_cast dp) (by omega)
      (fun p hp hz hu _ => Cove28.primeSeparate g.Z g.U separate p hp hz hu)
      (Cove28.primeSeparate g.Z ((g.A:ℤ)*g.B) unit)
  rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast] at ab
  rw [Int.natAbs_natCast] at diff
  exact checkedRam (g.A*g.B) g.Z g.P g.T run a b r s c mode ab diff

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem squareLeft (A B U V x y w p : ℤ)
    (norm : B*y^2-A*x^2=2) (eq : 2*w=B*V*y-A*U*x) (dx : p ∣ x) :
    (2*w)^2%p=(2*B*V^2)%p := by
  have idn : (2*w)^2=2*B*V^2+x*(A^2*U^2*x-2*B*V*y*A*U+A*B*V^2*x) := by
    calc
      _ = (B*V*y-A*U*x)^2 := by rw [eq]
      _ = (B*y^2-A*x^2)*B*V^2+x*(A^2*U^2*x-2*B*V*y*A*U+A*B*V^2*x) := by ring
      _ = _ := by rw [norm]
  rw [idn,Int.add_emod,Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_left dx _),add_zero,
    Int.emod_emod]

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem squareRight (A B U V x y w p : ℤ)
    (norm : B*y^2-A*x^2=2) (eq : 2*w=B*V*y-A*U*x) (dy : p ∣ y) :
    ((2*w)^2+2*A*U^2)%p=0 := by
  apply Int.emod_eq_zero_of_dvd
  have idn : (2*w)^2+2*A*U^2=y*(B^2*V^2*y-2*B*V*A*U*x+A*B*U^2*y) := by
    calc
      _ = (B*V*y-A*U*x)^2+(B*y^2-A*x^2)*A*U^2 := by rw [eq,norm]
      _ = _ := by ring
  rw [idn]
  exact dvd_mul_of_dvd_left dy _

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem transferExtra (g : Witness) (passOK : pass g=true)
    (u v : ℤ) : (g.b:ℤ)*v^2-(g.a:ℤ)*u^2 ≠ 2 := by
  intro hit
  have ok := passOK
  unfold pass at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨details,_⟩,_⟩,_⟩ := ok
  obtain ⟨dp,zp,ao,bo,uo,vo,q,prim,copr,sa,sb⟩ := of_decide_eq_true details
  let x := (g.h:ℤ)*u
  let y := (g.k:ℤ)*v
  have sol : (g.B:ℤ)*y^2-(g.A:ℤ)*x^2=2 := by
    unfold x y
    rw [sa,sb] at hit
    push_cast at hit
    rw [← hit]
    ring
  have oddA : (g.A:ℤ)%2=1 := by omega
  have oddB : (g.B:ℤ)%2=1 := by omega
  obtain ⟨ox,oy⟩ := Cove28.oddInputs g.A g.B x y oddA oddB sol
  have aux : (g.B:ℤ)*(g.V:ℤ)^2-(g.A:ℤ)*(g.U:ℤ)^2=2*(g.Z:ℤ)^2 := by
    apply sub_eq_iff_eq_add.mpr
    rw [add_comm]
    exact_mod_cast q
  have separate : Nat.Coprime (g.Z:ℤ).natAbs (g.U:ℤ).natAbs := by
    rw [Int.natAbs_natCast,Int.natAbs_natCast]
    exact prim
  have unit : Nat.Coprime (g.Z:ℤ).natAbs ((g.A:ℤ)*(g.B:ℤ)).natAbs := by
    rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,Int.natAbs_natCast]
    exact copr
  obtain ⟨w,c,a,b,r,s,turn,mode,ab,hl,hr,diff⟩ :=
    Cove28.descent g.A g.B g.U g.V g.Z x y aux sol ox oy
      (by omega) (by omega) oddA oddB (by exact_mod_cast dp) (by omega)
      (fun p hp hz hu _ => Cove28.primeSeparate g.Z g.U separate p hp hz hu)
      (Cove28.primeSeparate g.Z ((g.A:ℤ)*g.B) unit)
  rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast] at ab
  rw [Int.natAbs_natCast] at hl hr diff
  refine checkedExtra g passOK a b r s c w.natAbs mode ab hl hr diff ?_
  intro p hp
  have cut : (2*(w.natAbs%p))^2%p=(2*w.natAbs)^2%p := by
    rw [Nat.pow_mod (2*(w.natAbs%p)),Nat.mul_mod 2 (w.natAbs%p),Nat.mod_mod,
      Nat.pow_mod (2*w.natAbs),Nat.mul_mod 2 w.natAbs]
  have mag : (2*(w.natAbs:ℤ))^2=(2*w)^2 := by
    rw [Int.natCast_natAbs,mul_pow,sq_abs,← mul_pow]
  unfold possible
  split
  next h =>
    have dx : (p:ℤ) ∣ x :=
      dvd_mul_of_dvd_left (show (p:ℤ) ∣ (g.h:ℤ) by exact_mod_cast h) u
    have j := squareLeft g.A g.B g.U g.V x y w p sol turn dx
    rw [← mag] at j
    rw [cut]
    exact_mod_cast j
  next h =>
    have dy : (p:ℤ) ∣ y :=
      dvd_mul_of_dvd_left (show (p:ℤ) ∣ (g.k:ℤ) by exact_mod_cast hp.resolve_left h) v
    have j := squareRight g.A g.B g.U g.V x y w p sol turn dy
    rw [← mag] at j
    have eq : ((2*w.natAbs)^2+2*g.A*g.U^2)%p=0 := by exact_mod_cast j
    rw [Nat.add_mod] at eq
    rw [Nat.add_mod,cut]
    exact eq

end Dove28

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private theorem joinAll {α : Type} {xs ys : List α} {p : α → Bool}
    (l : xs.all p = true) (r : ys.all p = true) : (xs ++ ys).all p = true := by
  rw [List.all_append, l, r]
  rfl

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private def ram0 : List Dove28.Group := [
  ⟨16933,156732095,4957,81,553283,[5,7,13,17,29,41,59,67,73],[5,7,17,59,73],[⟨214,2830402022303513637,344569019460415672789425499655,12928767,46887723157⟩,⟨1177,2830402022303513637,380345453463035342067994274495,12928767,49261785089⟩,⟨3126,2830402022303513637,563202782809758096158456901455,12928767,59945063783⟩,⟨6905,2830402022303513637,470885930383416697053432308495,12928767,54812408761⟩]⟩,
  ⟨16933,1168464791,1399,9,175363,[7,13,17,23,41,47,59,67,73],[13,23,67,73],[⟨215,2830402022303513637,46218786144089058792291116975,12928767,6289287565⟩,⟨1178,2830402022303513637,51017660270249883996169444775,12928767,6607732505⟩,⟨3127,2830402022303513637,75545239137294101704880897975,12928767,8040734735⟩,⟨6906,2830402022303513637,63162312586119723471551974775,12928767,7352265745⟩]⟩,
  ⟨16933,267977365055,285369,131,40123639,[5,7,17,19,23,29,41,47,59,67,79],[5,17,23,29,41,47],[⟨219,2830402022303513637,201528305500886842306895495,12928767,27423253⟩,⟨4801,2830402022303513637,260523268267143827482117295,12928767,31179863⟩,⟨6118,2830402022303513637,385774112293966349854126655,12928767,37941761⟩,⟨6908,2830402022303513637,275407358975522605961555855,12928767,32058169⟩]⟩,
  ⟨16933,38918783,4001,99,234925,[7,19,23,29,37,41,59,83],[7,23,29,37],[⟨1181,2830402022303513637,1531711301069885310169086610175,12928767,198385000385⟩,⟨4804,2830402022303513637,1793846918742194449383612222575,12928767,214690616855⟩,⟨6911,2830402022303513637,1896332122590191275692376420175,12928767,220738239865⟩]⟩,
  ⟨51357,89999,251,275,42253,[3,7,13,17,19,23,43,53],[7,17,19,53],[⟨7078,1278910785575594853,5385432863714528842330035114421775,4990227,244619720803135⟩,⟨7919,1278910785575594853,7355427175887647245969415066278775,4990227,285880878528965⟩]⟩,
  ⟨51357,424151,397,145,20291,[3,7,13,17,19,53,59,79],[3,13,17,53,59],[⟨7083,1278910785575594853,1142714675437388763154774668131975,4990227,51904935394615⟩,⟨7924,1278910785575594853,1560720334038378701193681935324975,4990227,60659984738285⟩]⟩,
  ⟨3305973,11589695,359,427,918439,[3,5,11,13,17,37,61,71,79,83],[3,5,11,37,61,79,83],[⟨4843,28995068598341373,27106517418255825767463955636655,93651,1529328769577⟩]⟩,
  ⟨16933,1604135,9,1,341,[5,7,13,23,29,37,41,59],[7,37,41,59],[⟨194,2225830568625297837,42810398893406466168309120478535,11465133,5165997360271⟩,⟨1157,2225830568625297837,47255381826097924280320706774015,11465133,5427566846867⟩,⟨4780,2225830568625297837,55342623001815940220206705005935,11465133,5873668231541⟩]⟩]

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private theorem ram0OK : ram0.all Dove28.good = true := by
  decide +kernel

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private def ram8 : List Dove28.Group := [
  ⟨16933,3312023,45,101,129907,[7,11,13,19,23,41,53,59],[7,11,19,53,59],[⟨195,2225830568625297837,20734656501139811410397980623575,11465133,2502083220895⟩,⟨1158,2225830568625297837,22887525818995699536329384476175,11465133,2628770978915⟩,⟨4781,2225830568625297837,26804475255461092288652972136575,11465133,2844834347045⟩]⟩,
  ⟨16933,21813485135,7351,45,4650661,[5,7,13,19,41,47,59,67,71,79],[7,41,59,67,79],[⟨221,2830402022303513637,2475763224349464685718188535,12928767,336893029⟩,⟨4803,2830402022303513637,3200512826523449468927115935,12928767,383042759⟩,⟨6120,2830402022303513637,4739211981908217162509146415,12928767,466112273⟩]⟩,
  ⟨16933,61913168447,401407,219,10978255,[7,13,19,23,29,41,59,67,71,79],[13,19,23,71,79],[⟨220,2830402022303513637,872270401382495054188567175,12928767,118695445⟩,⟨4802,2830402022303513637,1127616962868081896848384175,12928767,134955095⟩,⟨6119,2830402022303513637,1669737354945173962803072575,12928767,164222465⟩]⟩,
  ⟨3305973,106079,83,911,180641,[3,11,17,37,47,61,71,83],[11,47,71,83],[⟨4836,28995068598341373,2961531211547737559913349195621775,93651,167087302803785⟩]⟩,
  ⟨7515018453,20333495,1607,34951,52113743,[3,5,7,13,17,19,23,29,41,43,53,67,83],[13,23,29,43,53,67,83],[⟨900,8183855095317,20561779422985607954135993823455,33,1005597838853⟩,⟨4668,8183855095317,24080702829584008114423482351695,33,1088249716019⟩,⟨6760,8183855095317,25456470021593568585947775729455,33,1118904637597⟩]⟩,
  ⟨16933,22581479,219,107,358973,[7,41,47,59,67,71,101],[7,59,101],[⟨3133,2830402022303513637,3909042098597854146494408188775,12928767,416062890815⟩,⟨6124,2830402022303513637,4578031851632427796635691781975,12928767,450259840745⟩]⟩,
  ⟨16933,73043735,2847,55,204583,[5,7,37,41,59,67,71,83],[41,67,83],[⟨1167,2225830568625297837,1037789372704005261579412073615,11465133,119196395747⟩,⟨4790,2225830568625297837,1215395660545261181744625774335,11465133,128993359781⟩]⟩,
  ⟨16933,12206532767,39945,67,3726713,[7,11,13,19,29,37,41,53,59,79],[7,13,59],[⟨203,2225830568625297837,5625975904847590010725324175,11465133,678895255⟩,⟨4785,2225830568625297837,7272911992586798195512621175,11465133,771894605⟩]⟩]

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private theorem ram8OK : ram8.all Dove28.good = true := by
  decide +kernel

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private def ram16 : List Dove28.Group := [
  ⟨16933,110094410855,171537,79,9717167,[5,7,11,13,17,29,41,53,59,71,83],[5,7,11,13,29,59,83],[⟨1166,2225830568625297837,688536423755837843666821055,11465133,79082579⟩,⟨4789,2225830568625297837,806371893537283539561762095,11465133,85582517⟩]⟩,
  ⟨16933,147181365935,95987,33,1460863,[5,7,29,37,41,59,67,71,73,79],[5,29,37,41,67,71],[⟨208,2225830568625297837,466592077010639149881188735,11465133,56304391⟩,⟨224,2830402022303513637,366928408015842606652739735,12928767,49930309⟩]⟩,
  ⟨16933,14578508814935,144987,5,2062793,[5,7,13,17,23,29,37,41,59,67,79,101],[5,7,13,29,41,59],[⟨6125,2830402022303513637,7091173139262509014218215,12928767,697433⟩]⟩,
  ⟨16933,94930490583863,7630607,153,786220145,[7,11,19,23,29,37,41,53,59,67,71,73],[7,19,29,37,41,67,71],[⟨201,2225830568625297837,723409926636871795467575,11465133,87295⟩,⟨1164,2225830568625297837,798521228104696330552175,11465133,91715⟩]⟩,
  ⟨51357,613373735,677,161,2817421,[3,5,13,17,19,41,47,53,59,83],[3,19,41,59,83],[⟨7087,1278910785575594853,790192903029086958346628308535,4990227,35892521959⟩]⟩,
  ⟨3305973,5399626487,17865,449,4089109,[3,11,17,23,37,41,43,59,61,71,83],[11,37,41,43,71,83],[⟨4837,28995068598341373,58181111257626226363469605175,93651,3282533345⟩]⟩,
  ⟨28263893,1709639,1,65,59979,[7,17,19,29,37,53,67,71,79],[17,19,29,37,53,79],[⟨5128,1956024223887573,35401041485858781106734141899975,8319,4550465345855⟩]⟩,
  ⟨28263893,1788215,653,2669,585867,[5,7,11,13,29,37,41,53,61,71],[5,7,11,29,41,53],[⟨5123,1956024223887573,33845483437305984276239630930135,8319,4350513234383⟩]⟩]

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private theorem ram16OK : ram16.all Dove28.good = true := by
  decide +kernel

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private def ram24 : List Dove28.Group := [
  ⟨28263893,10653071,549,895,85471,[7,11,13,23,29,37,41,53,71,79],[11,13,29,41,53,71],[⟨5126,1956024223887573,5681272673846078813568017299775,8319,730273272695⟩]⟩,
  ⟨28263893,46185311,2741,2711,7971543,[7,17,23,29,37,41,43,53,67,71],[7,29,37,43,67,71],[⟨5124,1956024223887573,1310438315871514228247501713775,8319,168444313895⟩]⟩,
  ⟨117979917,25505543,2803,6055,2020481,[3,7,11,19,29,37,43,47,61,71,73],[7,19,29,43,61,71,73],[⟨96,504067897603413,15357729349444582823815722280175,2067,775972299035⟩,⟨1053,504067897603413,16952314931633348994274396857575,2067,815262035695⟩]⟩,
  ⟨117979917,118710935,9481,13973,79286017,[3,5,7,11,23,29,31,43,47,61,67,71],[3,11,29,31,43],[⟨94,504067897603413,3299672656984976433130556411615,2067,166720907723⟩,⟨1051,504067897603413,3642276066971559469289601525335,2067,175162472671⟩]⟩,
  ⟨7515018453,312310895,469,2785,19613039,[3,5,13,17,19,31,37,41,43,53,59,71,83],[3,13,19,43,59,71,83],[⟨903,8183855095317,1338707184993916860977214578855,33,65471038493⟩,⟨4671,8183855095317,1567812261502539900423868678295,33,70852219739⟩]⟩,
  ⟨7515018453,11977300895,1871,6371,479503369,[3,5,7,17,19,31,37,41,43,53,61,67,73,83],[3,7,17,19,41,53,67,73],[⟨908,8183855095317,34907099917888532298360068855,33,1707172493⟩,⟨6764,8183855095317,43216665460730476110705254855,33,1899529957⟩]⟩,
  ⟨7515018453,470023425599,7201,3845,1810959869,[3,7,13,17,19,23,29,37,41,43,47,53,61,73,83],[3,7,13,19,23,29,37,41,43,53,83],[⟨906,8183855095317,889514897168287561420114775,33,43502765⟩,⟨6762,8183855095317,1101262145055997355846644775,33,48404485⟩]⟩,
  ⟨7515018453,165337319530943,365,103,936232459,[3,7,17,19,23,31,37,41,43,47,53,59,61,67,79,83],[3,7,19,31,37,53],[⟨4677,8183855095317,2961490194536478438463175,33,133835⟩,⟨6769,8183855095317,3130684635327294901521575,33,137605⟩]⟩]

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private theorem ram24OK : ram24.all Dove28.good = true := by
  decide +kernel

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private def ram32 : List Dove28.Group := [
  ⟨136892085837,68864543,15,4007,23182879,[3,11,13,19,23,29,41,43,47,53,67,71,83],[3,13,23,41,53,67,71],[⟨1698,1686647389597677,1617195046575756082002127175,111,4845999515⟩]⟩,
  ⟨16933,7021879055,22571,39,1013351,[5,7,37,41,59,67,71,79,101],[37,59,67,101],[⟨6127,2830402022303513637,14722374069567164313505132655,12928767,1447978961⟩]⟩,
  ⟨16933,1097262459143,276995,117,82828801,[7,23,37,41,47,59,67,71,73,79],[7,37,41,47,59,71,73],[⟨225,2830402022303513637,49217964072430321891440575,12928767,6697405⟩]⟩,
  ⟨16933,9295527939191,1737481,135,243200509,[7,13,19,29,37,41,59,67,71,73,101],[7,19,29,37,41,67,71],[⟨3136,2830402022303513637,9496174142776636927157975,12928767,1010735⟩]⟩,
  ⟨16933,294028921473023,6469731,65,516478709,[7,11,19,23,37,41,53,59,67,71,79,83],[19,23,37,41,59,71,79,83],[⟨4795,2225830568625297837,301933014290783841111575,11465133,32045⟩]⟩,
  ⟨16933,1732494086597495,1471101,11,294097291,[5,7,13,19,23,37,41,47,59,67,71,73,101],[5,7,13,41,47],[⟨3137,2830402022303513637,50950795585665582032855,12928767,5423⟩]⟩,
  ⟨51357,51993455,1819,77,263003,[3,5,17,19,23,53,59,79,97],[3,17,19],[⟨7932,1278910785575594853,12732008103764451977465267244695,4990227,494850615077⟩]⟩,
  ⟨51357,659286121655,24693,7,703699,[3,5,7,17,19,23,29,53,59,73,79,83],[3,5,17,23,29,59,79],[⟨7093,1278910785575594853,735164227459766762320048295,4990227,33392983⟩]⟩]

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private theorem ram32OK : ram32.all Dove28.good = true := by
  decide +kernel

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private def ram40 : List Dove28.Group := [
  ⟨51357,6334848418535,116169,11,6059777,[3,5,7,13,17,19,29,31,43,47,53,79,97],[3,5,7,13,17,31,43,47,79],[⟨7931,1278910785575594853,104498331556890262611973535,4990227,4061501⟩]⟩,
  ⟨3305973,337582247,10315,1093,5076383,[3,11,17,23,47,59,67,71,79,83],[3,17,23,59,67,71,83],[⟨4850,28995068598341373,930606606779806322629424791175,93651,52504105745⟩]⟩,
  ⟨3305973,87556936271,17879,115,7111879,[3,7,11,17,29,37,41,59,61,71,79,83],[3,7,29,41,71,79],[⟨4845,28995068598341373,3588022637263349621093186975,93651,202433465⟩]⟩,
  ⟨3305973,1682475844847,49673,469,425395045,[3,7,11,17,23,29,37,43,47,61,71,79,83],[11,17,23,61,71,79],[⟨4844,28995068598341373,186722603092314238182226175,93651,10534745⟩]⟩,
  ⟨3559733,6572423,225,1993,3600401,[11,13,19,23,37,41,47,59,89],[13,19,37,59],[⟨6518,35524037265407397,5109604043252720438404718601575,99897,881720361455⟩]⟩,
  ⟨3559733,104595023,5,1,2793,[13,23,31,37,47,53,59,83,89],[13,23,37,53,59],[⟨6526,35524037265407397,321071482863646147120606836575,99897,55404540455⟩]⟩,
  ⟨3559733,5423936207,259,17,815085,[17,23,29,37,41,47,53,61,83,89],[23,47,53,61],[⟨6528,35524037265407397,6191532837614580488361790175,99897,1068419495⟩]⟩,
  ⟨3559733,134851349399,11853,61,911629,[13,23,29,31,37,43,47,53,61,83,89],[13,23,37,53,83,89],[⟨6529,35524037265407397,249033319165408425205618775,99897,42973535⟩]⟩]

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private theorem ram40OK : ram40.all Dove28.good = true := by
  decide +kernel

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private def ram48 : List Dove28.Group := [
  ⟨28263893,112070172071,86407,6823,1582121451,[7,11,13,17,19,23,29,31,37,41,53,71,83],[7,13,19,23,29,41,83],[⟨5130,1956024223887573,540045580785749882107324775,8319,69417695⟩]⟩,
  ⟨28263893,1761247304735,3831,107,99372289,[5,7,19,29,31,37,41,43,53,61,67,71,83],[5,31,41,43,61,67,71],[⟨5133,1956024223887573,34363715420389815874800815,8319,4417127⟩]⟩,
  ⟨28263893,10492414271159,1102251,7213,15993018583,[7,19,23,29,31,37,41,43,53,67,71,79,83],[19,37,41,43,67,71],[⟨5136,1956024223887573,5768262632481504590981975,8319,741455⟩]⟩,
  ⟨28263893,117405686784815,8064523,7193,46023344637,[5,7,11,13,17,19,29,31,37,41,53,61,71,79,83],[7,19,31,37,41,53,83],[⟨5135,1956024223887573,515503148291024996408735,8319,66263⟩]⟩,
  ⟨39435317,35262607391,57407,2381,187013103,[11,17,19,23,29,31,37,41,43,61,67,71],[31,37,43,61,67,71],[⟨6397,461226539831149053,6621226548567056560955975,108147,13702885⟩]⟩,
  ⟨71830317,4031153951,1303,289,10361753,[3,11,13,17,19,31,47,53,59,61,73,103],[13,31,53,59,61],[⟨3801,2360076660828498573,57944964190115831763062975,181263,119892815⟩]⟩,
  ⟨117979917,702863,459,7573,2779685,[3,7,11,29,31,41,43,47,61,79],[3,41,47,61],[⟨101,504067897603413,557302385108649670461943975843175,2067,28158538491635⟩]⟩,
  ⟨117979917,40001255,61,113,189437,[3,5,7,11,17,23,29,37,43,47,61,79],[23,29,37,79],[⟨100,504067897603413,9792373421899408739298137738255,2067,494774347451⟩]⟩]

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private theorem ram48OK : ram48.all Dove28.good = true := by
  decide +kernel

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private def ram56 : List Dove28.Group := [
  ⟨117979917,1536764327,22031,7291,110519335,[3,7,11,19,29,37,43,47,59,61,67,79],[3,7,11,37,43,59,61,79],[⟨102,504067897603413,254890889528450664855843786575,2067,12878744315⟩]⟩,
  ⟨117979917,130606040831,33,1,32603,[3,7,11,19,29,41,43,47,59,61,67,73,83],[3,7,11,41,47,59,67],[⟨1064,504067897603413,3310551293701641347838188975,2067,159209335⟩]⟩,
  ⟨117979917,591290269367,1335,19,1262741,[3,7,11,17,19,29,31,37,41,43,47,61,67,83],[3,11,31,61,83],[⟨1060,504067897603413,731244905993792978364997175,2067,35166655⟩]⟩,
  ⟨211544133,120789815,127,583,4338383,[3,5,23,37,41,43,47,59,71,73,79],[3,23,41,47,59,73],[⟨8577,190885054729846293,7329292615147924693853796215,30039,7789612831⟩]⟩,
  ⟨211544133,1250728079,10879,5323,72117037,[3,23,37,41,43,47,53,59,61,79,83],[37,53,59,61,79],[⟨8580,190885054729846293,707830833839130608823991775,30039,752286535⟩]⟩,
  ⟨728658437,218987255,1719,12295,124399547,[5,13,17,19,23,29,31,41,47,53,59,61],[19,29,59,61],[⟨5147,16599953313610173,1263214087336629399356818895,4773,2401756973⟩]⟩,
  ⟨7515018453,236083679,2647,96125,1031688443,[3,13,17,19,41,43,47,53,67,73,79,83],[17,19,53,73,79],[⟨6772,8183855095317,2192523464960585940693198736775,33,96369397285⟩]⟩,
  ⟨7515018453,254511215,199,9541,106936259,[3,5,7,17,19,23,41,43,53,61,71,73,83],[7,17,23,43,53,71,73],[⟨910,8183855095317,1642728549656960084872426779815,33,80339558429⟩]⟩]

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private theorem ram56OK : ram56.all Dove28.good = true := by
  decide +kernel

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private def ram64 : List Dove28.Group := [
  ⟨7515018453,8491013615,17537,155395,10067930147,[3,5,7,17,19,23,31,41,43,53,59,73,79,83],[5,7,31,79,83],[⟨6771,8183855095317,60960802722929413047999943415,33,2679449461⟩]⟩,
  ⟨7515018453,1062411992135,626697,53417,6322333613,[3,5,13,17,19,23,31,41,43,53,61,67,71,79,83],[3,5,17,19,31,41,43,61,71,83],[⟨4680,8183855095317,460880387464238476674609215,33,20828003⟩]⟩]

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private theorem ram64OK : ram64.all Dove28.good = true := by
  decide +kernel

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private def ram : List Dove28.Group :=
  ((((ram0 ++ ram8) ++ (ram16 ++ ram24)) ++ ((ram32 ++ ram40) ++ (ram48 ++ ram56))) ++ ram64)

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private theorem ramOK : ram.all Dove28.good = true :=
  (joinAll (joinAll (joinAll (joinAll ram0OK ram8OK) (joinAll ram16OK ram24OK)) (joinAll (joinAll ram32OK ram40OK) (joinAll ram48OK ram56OK))) ram64OK)

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private def extra0 : List Dove28.Witness := [
  ⟨93,504067897603413,4030103141828116347533288015,2067,203627003,117979917,97195335335,11611,1223,254433077,[3,5,7,11,19,23,29,37,41,43,47,59,61,71],[(5,-1),(41,1),(47,1),(59,-1),(71,-1),(17,-1),(31,-1)]⟩,
  ⟨95,504067897603413,456137617672319244023049889775,2067,23047036955,117979917,858747911,1193,509,5223527,[3,7,11,17,29,37,41,43,47,61,67,71],[(7,1),(17,-1),(43,1),(47,-1),(67,1),(73,-1)]⟩,
  ⟨97,504067897603413,228684337776787138017342095,2067,11554619,117979917,1712872993895,709623,9155,6486611071,[3,5,7,11,17,19,23,29,31,41,43,47,61,71,73],[(11,-1),(17,1),(29,1),(47,1),(61,1),(73,-1),(37,-1)]⟩,
  ⟨98,504067897603413,37757830679207940571859855,2067,1907771,117979917,10374198391655,2433807,8285,2574247211,[3,5,7,11,17,23,29,37,43,47,59,61,67,71,73],[(3,-1),(5,1),(11,-1),(37,-1),(59,-1),(67,-1),(71,-1),(31,-1)]⟩,
  ⟨99,504067897603413,2148869144123136413269459175,2067,108574835,117979917,182285285903,1613,115,32432749,[3,7,11,29,31,41,43,47,59,61,67,71,73],[(3,1),(7,-1),(41,-1),(59,1),(61,1),(19,-1)]⟩,
  ⟨104,504067897603413,46131974822492477340102972935,2067,2330887187,117979917,8491013615,41081,5209,125067617,[3,5,7,11,23,29,31,43,47,59,61,73,79],[(23,-1),(31,1),(47,1),(61,1),(19,1)]⟩]

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private theorem extra0OK : extra0.all Dove28.pass = true := by
  decide +kernel

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private def extra6 : List Dove28.Witness := [
  ⟨106,504067897603413,14463539077242801106815704975,2067,730791995,117979917,27082391399,2131,2911,338347661,[3,7,11,17,19,29,31,43,47,61,67,73,79],[(7,1),(11,1),(17,-1),(29,-1),(31,-1),(43,1),(61,-1),(67,1),(73,-1),(59,1)]⟩,
  ⟨107,504067897603413,43691984143228661736791015,2067,2207603,117979917,8965196568335,2127,17,32071681,[3,5,7,11,19,23,29,37,41,43,47,61,67,73,79],[(3,1),(7,-1),(23,-1),(29,1),(43,-1),(67,1),(73,-1),(31,-1)]⟩,
  ⟨196,2225830568625297837,128583518694673088163213013775,11465133,15516373015,16933,534078239,1869,17,218173,[7,17,19,23,29,37,41,59,67],[(7,1),(17,-1),(29,1),(3,1)]⟩,
  ⟨197,2225830568625297837,899290633148645025174416367695,11465133,108518798167,16933,76364255,7137,107,76753,[5,7,11,17,23,41,53,59,67],[(5,-1),(7,-1),(11,-1),(17,1),(53,1),(59,1),(67,-1),(13,-1)]⟩,
  ⟨198,2225830568625297837,137194047737110123052309276975,11465133,16555418935,16933,500558591,7617,187,2874161,[7,13,17,19,23,41,59,71,73],[(13,1),(19,-1),(23,1),(41,1),(59,1),(73,-1),(3,-1)]⟩,
  ⟨199,2225830568625297837,833394422270350946271695,11465133,100567,16933,82402350428255,1823621,87,532630789,[5,7,11,13,17,23,29,37,41,53,59,71,73],[(5,1),(11,1),(17,1),(29,-1),(53,1),(59,1),(71,-1),(3,-1)]⟩]

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private theorem extra6OK : extra6.all Dove28.pass = true := by
  decide +kernel

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private def extra12 : List Dove28.Witness := [
  ⟨202,2225830568625297837,13373643472030103526173427649237535,11465133,1613818339925671,16933,5135,3,71,3587,[5,7,13,41,59,79],[(5,-1),(7,-1),(3,-1)]⟩,
  ⟨204,2225830568625297837,40168514656529584085821948948775,11465133,4847197084015,16933,1709639,31,33,30377,[7,17,19,41,59,67,79],[(41,1),(59,1),(11,-1)]⟩,
  ⟨207,2225830568625297837,260346087939366974722014695,11465133,31416367,16933,263778341255,3801,1,97819,[5,7,11,13,17,41,53,59,71,73,79],[(13,-1),(17,1),(53,-1),(59,-1),(3,1)]⟩,
  ⟨209,2225830568625297837,225987766828751380257522575,11465133,27270295,16933,303882197663,165719,99,35449415,[7,11,19,41,53,59,67,71,73,79],[(19,-1),(53,1),(59,-1),(71,1),(73,-1),(3,1)]⟩,
  ⟨210,2830402022303513637,101118188962809843984527428775,12928767,13759802485,16933,534078239,1869,17,218173,[7,17,19,23,29,37,41,59,67],[(7,1),(17,-1),(29,1),(3,1)]⟩,
  ⟨211,2830402022303513637,287003540588060280585871468055,12928767,39054418117,16933,188168495,93,1,4567,[5,7,17,19,37,41,47,59,67],[(5,-1),(7,-1),(17,-1),(41,1),(3,1)]⟩]

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private theorem extra12OK : extra12.all Dove28.pass = true := by
  decide +kernel

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private def extra18 : List Dove28.Witness := [
  ⟨212,2830402022303513637,1242230925947238159198869463575,12928767,169038353605,16933,43474223,6321,125,36919,[7,13,19,37,41,59,67,71],[(19,-1),(37,1),(67,-1),(71,-1),(3,1)]⟩,
  ⟨216,2830402022303513637,1352322624446910010353599526815,12928767,184019239261,16933,39935015,1757,45,119573,[5,7,23,41,59,67,71,73],[(23,-1),(41,-1),(59,-1),(53,1)]⟩,
  ⟨217,2830402022303513637,114099120918117865877229600575,12928767,15526201405,16933,473316743,2389,51,753145,[7,29,41,47,59,67,71,73],[(7,1),(29,-1),(41,1),(47,1),(67,1),(3,-1),(5,-1)]⟩,
  ⟨218,2830402022303513637,31588554245736508097394334363775,12928767,4298457791485,16933,1709639,31,33,30377,[7,17,19,41,59,67,79],[(41,1),(59,1),(11,-1)]⟩,
  ⟨222,2830402022303513637,148633797384343877060395655,12928767,20225557,16933,363342828095,13631,3,248861,[5,7,13,17,23,37,41,59,67,73,79],[(5,1),(7,1),(17,1),(37,1),(67,1),(53,-1)]⟩,
  ⟨223,2830402022303513637,12540635876155206061588775,12928767,1706485,16933,4306402388639,231917,15,5394013,[7,13,17,29,37,41,47,59,67,73,79],[(13,1),(37,-1),(41,-1),(47,-1),(73,-1),(71,-1)]⟩]

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private theorem extra18OK : extra18.all Dove28.pass = true := by
  decide +kernel

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private def extra24 : List Dove28.Witness := [
  ⟨898,8183855095317,40993513000135380371348608660579775,33,2004835633721765,7515018453,10199,27,23555,300287,[3,7,17,19,31,41,43,47,53,83],[(3,-1),(19,1),(31,-1),(41,-1),(43,-1),(37,-1)]⟩,
  ⟨899,8183855095317,167711625365837324722057428769175,33,8202132925805,7515018453,2492927,2265,147061,87637439,[3,17,19,29,31,41,43,47,53,59,83],[(3,-1),(29,-1),(31,1),(41,1),(53,-1),(13,1)]⟩,
  ⟨901,8183855095317,70746461404509803638806894002735,33,3459938326901,7515018453,5909735,127,4529,70043,[3,5,13,17,19,23,41,43,53,59,67,83],[(13,1),(17,-1),(19,1),(41,-1),(43,-1),(67,-1),(31,-1)]⟩,
  ⟨902,8183855095317,389082383815965984224904729815,33,19028528429,7515018453,1074561215,1,107,2479429,[3,5,7,13,17,19,29,31,37,41,43,53,71,83],[(5,1),(7,1),(13,1),(37,-1),(71,1),(47,-1),(59,-1)]⟩,
  ⟨904,8183855095317,313916482779708841843267122575,33,15352452245,7515018453,1331860103,5475,27059,612334297,[3,7,17,19,23,37,41,43,47,53,67,71,83],[(3,1),(7,1),(17,1),(19,1),(23,-1),(37,-1),(43,1),(47,1),(53,1),(71,-1),(13,1),(31,1)]⟩,
  ⟨909,8183855095317,142811045835896976089141135,33,6984341,7515018453,2927594547335,32089,10913,13056022351,[3,5,17,19,29,31,37,41,43,53,59,61,67,73,83],[(3,1),(17,1),(53,-1),(59,1),(83,1),(71,1)]⟩]

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private theorem extra24OK : extra24.all Dove28.pass = true := by
  decide +kernel

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private def extra30 : List Dove28.Witness := [
  ⟨911,8183855095317,6720689566100947161956158655,33,328683173,7515018453,62209812695,867,427,53355863,[3,5,17,19,23,29,41,43,53,59,61,71,73,83],[(17,-1),(23,1),(41,1),(53,-1),(59,-1),(71,1),(7,1)]⟩,
  ⟨913,8183855095317,17661678174997977840949775,33,863765,7515018453,23672316692999,23573,469,717981001,[3,13,17,19,31,41,43,47,53,59,61,67,71,73,83],[(3,1),(13,1),(17,1),(19,-1),(31,1),(41,-1),(43,1),(47,1),(7,-1)]⟩,
  ⟨1050,504067897603413,4448546794432605915423300935,2067,213937231,117979917,97195335335,11611,1223,254433077,[3,5,7,11,19,23,29,37,41,43,47,59,61,71],[(5,-1),(41,1),(47,1),(59,-1),(71,-1),(17,-1),(31,-1)]⟩,
  ⟨1052,504067897603413,503498165060824751173656575975,2067,24213975535,117979917,858747911,1193,509,5223527,[3,7,11,17,29,37,41,43,47,61,67,71],[(7,1),(17,-1),(43,1),(47,-1),(67,1),(73,-1)]⟩,
  ⟨1054,504067897603413,252428521542106488351461255,2067,12139663,117979917,1712872993895,709623,9155,6486611071,[3,5,7,11,17,19,23,29,31,41,43,47,61,71,73],[(11,-1),(17,1),(29,1),(47,1),(61,1),(73,-1),(37,-1)]⟩,
  ⟨1055,504067897603413,41678207907236581092700295,2067,2004367,117979917,10374198391655,2433807,8285,2574247211,[3,5,7,11,17,23,29,37,43,47,59,61,67,71,73],[(3,-1),(5,1),(11,-1),(37,-1),(59,-1),(67,-1),(71,-1),(31,-1)]⟩]

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private theorem extra30OK : extra30.all Dove28.pass = true := by
  decide +kernel

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private def extra36 : List Dove28.Witness := [
  ⟨1056,504067897603413,2371985184083365927097148575,2067,114072295,117979917,182285285903,1613,115,32432749,[3,7,11,29,31,41,43,47,59,61,67,71,73],[(3,1),(7,-1),(41,-1),(59,1),(61,1),(19,-1)]⟩,
  ⟨1057,504067897603413,741970298121670175373144564327575,2067,35682455057695,117979917,582743,13,9431,5089765,[3,7,11,17,29,43,47,59,61,83],[(11,-1),(43,-1),(47,-1),(59,1),(83,-1),(31,-1)]⟩,
  ⟨1059,504067897603413,5083481054790362962527845882855,2067,244472163823,117979917,85055495,927,1517,6868541,[3,5,7,11,19,23,29,43,47,61,67,83],[(3,-1),(7,1),(11,1),(23,-1),(61,-1),(37,1)]⟩,
  ⟨1061,504067897603413,8887941252535323666255795320975,2067,427434312535,117979917,48647711,1977,3319,6114067,[3,7,11,29,31,37,43,47,61,73,83],[(11,1),(37,-1),(43,-1),(47,1),(73,1),(83,1),(17,-1)]⟩,
  ⟨1062,504067897603413,127184437859871701643009135215,2067,6116488759,117979917,3399614015,42809,13615,454955593,[3,5,7,11,17,23,29,41,43,47,61,73,83],[(3,1),(7,1),(11,1),(23,-1),(29,-1),(43,-1),(47,-1),(61,1),(73,-1),(19,1),(31,1)]⟩,
  ⟨1063,504067897603413,60530463342274986347735,2067,2911,117979917,7143146996800535,564733,391,22961107381,[3,5,7,11,17,19,23,29,31,37,43,47,59,61,67,73,83],[(5,1),(11,1),(17,-1),(43,-1),(47,1),(59,-1),(73,-1),(41,-1)]⟩]

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private theorem extra36OK : extra36.all Dove28.pass = true := by
  decide +kernel

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private def extra42 : List Dove28.Witness := [
  ⟨1159,2225830568625297837,141934283013555985315874771975,11465133,16302012155,16933,534078239,1869,17,218173,[7,17,19,23,29,37,41,59,67],[(7,1),(17,-1),(29,1),(3,1)]⟩,
  ⟨1160,2225830568625297837,992663542983658961452740643655,11465133,114013420859,16933,76364255,7137,107,76753,[5,7,11,17,23,41,53,59,67],[(5,-1),(7,-1),(11,-1),(17,1),(53,1),(59,1),(67,-1),(13,-1)]⟩,
  ⟨1161,2225830568625297837,151438839106064995626880084775,11465133,17393667995,16933,500558591,7617,187,2874161,[7,13,17,19,23,41,59,71,73],[(13,1),(19,-1),(23,1),(41,1),(59,1),(73,-1),(3,-1)]⟩,
  ⟨1162,2225830568625297837,919925360522423917459655,11465133,105659,16933,82402350428255,1823621,87,532630789,[5,7,11,13,17,23,29,37,41,53,59,71,73],[(5,1),(11,1),(17,1),(29,-1),(53,1),(59,1),(71,-1),(3,-1)]⟩,
  ⟨1165,2225830568625297837,82795770387197371428698033975,11465133,9509595755,16933,915554159,679,3,14717,[7,13,17,19,37,41,59,71,83],[(7,-1),(37,1),(23,-1),(29,-1)]⟩,
  ⟨1168,2225830568625297837,597669087392145182444491175,11465133,68645915,16933,126832746623,18849,11,2159945,[7,11,19,29,41,53,59,67,71,83],[(11,-1),(19,1),(67,-1),(71,1),(5,-1)]⟩]

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private theorem extra42OK : extra42.all Dove28.pass = true := by
  decide +kernel

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private def extra48 : List Dove28.Witness := [
  ⟨1169,2225830568625297837,6637123276779886707798798723335,11465133,762313811963,16933,11421215,911,51,88469,[5,7,13,29,41,59,73,83],[(7,-1),(41,1),(59,1),(37,1)]⟩,
  ⟨1170,2225830568625297837,2348140108022914714030840175,11465133,269698115,16933,32282576183,6041,9,999235,[7,11,13,19,37,41,53,59,73,83],[(11,-1),(13,1),(37,-1),(41,-1),(67,1)]⟩,
  ⟨1171,2225830568625297837,19934985120405371101470445775,11465133,2289653795,16933,3802561751,30801,65,27011,[7,17,19,29,41,59,67,73,83],[(41,1),(59,1),(11,-1)]⟩,
  ⟨1172,2225830568625297837,101842073166226502961478055,11465133,11697179,16933,744329033855,97829,15,1645681,[5,7,11,17,37,41,53,59,67,73,83],[(5,1),(7,1),(17,1),(37,-1),(41,1),(53,-1),(59,1),(67,-1),(73,-1),(3,-1)]⟩,
  ⟨1173,2830402022303513637,111617241430026760969301306975,12928767,14456501345,16933,534078239,1869,17,218173,[7,17,19,23,29,37,41,59,67],[(7,1),(17,-1),(29,1),(3,1)]⟩,
  ⟨1174,2830402022303513637,316802978867352551346910518095,12928767,41031857009,16933,188168495,93,1,4567,[5,7,17,19,37,41,47,59,67],[(5,-1),(7,-1),(17,-1),(41,1),(3,1)]⟩]

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private theorem extra48OK : extra48.all Dove28.pass = true := by
  decide +kernel

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private def extra54 : List Dove28.Witness := [
  ⟨1175,2830402022303513637,1371211159886320089524276836175,12928767,177597257585,16933,43474223,6321,125,36919,[7,13,19,37,41,59,67,71],[(19,-1),(37,1),(67,-1),(71,-1),(3,1)]⟩,
  ⟨1179,2830402022303513637,1492733625991790267797780346135,12928767,193336669097,16933,39935015,1757,45,119573,[5,7,23,41,59,67,71,73],[(23,-1),(41,-1),(59,-1),(53,1)]⟩,
  ⟨1180,2830402022303513637,125945977248023390166357109175,12928767,16312338185,16933,473316743,2389,51,753145,[7,29,41,47,59,67,71,73],[(7,1),(29,-1),(41,1),(47,1),(67,1),(3,-1),(5,-1)]⟩,
  ⟨1182,2830402022303513637,4347452926866440433543747953135,12928767,563075724497,16933,13712015,27,1,827,[5,7,19,37,41,47,59,83],[(7,1),(19,-1),(37,-1),(41,-1),(83,-1),(3,-1)]⟩,
  ⟨1183,2830402022303513637,65110664572915270019933768975,12928767,8433037745,16933,915554159,679,3,14717,[7,13,17,19,37,41,59,71,83],[(7,-1),(37,1),(23,-1),(29,-1)]⟩,
  ⟨1184,2830402022303513637,415392290490384191010455,12928767,53801,16933,143508536652455,89007,1,2163463,[5,7,13,17,19,23,29,37,41,47,59,71,83],[(7,1),(13,1),(19,1),(23,-1),(37,1),(41,1),(47,1),(53,1)]⟩]

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private theorem extra54OK : extra54.all Dove28.pass = true := by
  decide +kernel

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private def extra60 : List Dove28.Witness := [
  ⟨1185,2830402022303513637,5219439415595147645969222634335,12928767,676014135137,16933,11421215,911,51,88469,[5,7,13,29,41,59,73,83],[(7,-1),(41,1),(59,1),(37,1)]⟩,
  ⟨1186,2830402022303513637,700109819853188167128156597575,12928767,90677196665,16933,85147127,3609,55,136051,[7,13,23,41,47,59,73,83],[(13,-1),(41,-1),(47,-1),(3,1)]⟩,
  ⟨1187,2830402022303513637,70881043898972323134267387095,12928767,9180408809,16933,841019495,12837,107,1849117,[5,7,17,23,41,59,71,73,83],[(7,1),(17,-1),(59,1),(71,1),(73,1),(3,1)]⟩,
  ⟨1188,2830402022303513637,5980425567411457931357849975,12928767,774575945,16933,9967909319,10303,159,11184839,[7,17,29,41,47,59,71,73,83],[(7,1),(29,-1),(41,1),(3,1)]⟩,
  ⟨1696,1686647389597677,74838903312156251762519874695,111,224258224091,136892085837,1488095,579,181253,38704163,[3,5,7,13,17,19,23,29,41,47,61,71,83],[(5,-1),(17,1),(19,1),(29,1),(41,1),(61,-1),(83,-1),(53,1)]⟩,
  ⟨1697,1686647389597677,26038685977687447802457335,111,78026123,136892085837,4276997615,409,2513,45334963,[3,5,11,13,17,19,23,29,31,41,47,59,61,71,83],[(11,1),(17,1),(19,-1),(23,1),(31,1),(41,1),(47,1),(83,1),(7,1),(67,1)]⟩]

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private theorem extra60OK : extra60.all Dove28.pass = true := by
  decide +kernel

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private def extra66 : List Dove28.Witness := [
  ⟨3122,2830402022303513637,165279065151357670002590017775,12928767,17591646215,16933,534078239,1869,17,218173,[7,17,19,23,29,37,41,59,67],[(7,1),(17,-1),(29,1),(3,1)]⟩,
  ⟨3123,2830402022303513637,469111218961513046347776773855,12928767,49930332023,16933,188168495,93,1,4567,[5,7,17,19,37,41,47,59,67],[(5,-1),(7,-1),(17,-1),(41,1),(3,1)]⟩,
  ⟨3124,2830402022303513637,2030443466686072177854136740575,12928767,216112325495,16933,43474223,6321,125,36919,[7,13,19,37,41,59,67,71],[(19,-1),(37,1),(67,-1),(71,-1),(3,1)]⟩,
  ⟨3128,2830402022303513637,2210389856110067139179148978215,12928767,235265103359,16933,39935015,1757,45,119573,[5,7,23,41,59,67,71,73],[(23,-1),(41,-1),(59,-1),(53,1)]⟩,
  ⟨3129,2830402022303513637,186496576267540514310786597575,12928767,19849953695,16933,473316743,2389,51,753145,[7,29,41,47,59,67,71,73],[(7,1),(29,-1),(41,1),(47,1),(67,1),(3,-1),(5,-1)]⟩,
  ⟨3130,2830402022303513637,11804953378299583065024289706735,12928767,1256472277511,16933,7477535,73,27,51773,[5,7,13,17,41,59,67,101],[(5,-1),(7,1),(17,1),(41,1),(67,1),(101,-1),(53,-1)]⟩]

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private theorem extra66OK : extra66.all Dove28.pass = true := by
  decide +kernel

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private def extra72 : List Dove28.Witness := [
  ⟨3131,2830402022303513637,1882827742240515337813692575,12928767,200400695,16933,46882648943,5625,107,16374121,[7,13,17,23,29,41,47,59,67,101],[(7,1),(13,1),(17,-1),(23,-1),(41,1),(5,-1)]⟩,
  ⟨3132,2830402022303513637,55089948615921782574284013455,12928767,5863554983,16933,1602324095,23503,99,1781957,[5,7,23,29,41,59,67,71,101],[(7,1),(41,-1),(71,-1),(17,-1)]⟩,
  ⟨3134,2830402022303513637,650087195088752533578612575,12928767,69192695,16933,135784788143,364335,131,6423257,[7,17,19,23,37,41,59,67,73,101],[(17,-1),(19,-1),(23,1),(37,-1),(41,1),(59,1),(73,-1),(3,-1)]⟩,
  ⟨3135,2830402022303513637,2193984664276054038489815,12928767,233519,16933,40233623095415,611061,13,15439811,[5,7,17,19,29,37,41,47,59,67,73,101],[(5,1),(17,-1),(37,1),(41,1),(47,-1),(59,-1),(67,-1),(101,-1),(11,1)]⟩,
  ⟨3428,2360076660828498573,117391855157192945725786775,181263,247703005,71830317,1913266271,2643,1309,37259753,[3,7,13,19,29,31,41,47,53,59,67,73],[(3,-1),(7,-1),(29,-1),(31,1),(47,-1),(59,-1),(43,1)]⟩,
  ⟨3429,2360076660828498573,1549673142873527209413057243215,181263,3269892052933,71830317,144935,253,5695,226819,[3,5,7,13,19,31,41,53,59,101],[(3,1),(19,1),(31,-1),(41,-1),(53,-1),(11,1)]⟩]

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private theorem extra72OK : extra72.all Dove28.pass = true := by
  decide +kernel

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private def extra78 : List Dove28.Witness := [
  ⟨3430,2360076660828498573,1120825068096211899575,181263,2365,71830317,200389769425727,1854739,1229,5271458825,[3,7,13,17,19,29,31,41,47,53,59,61,67,73,101],[(3,-1),(7,-1),(29,1),(47,-1),(61,1),(101,1),(5,1),(11,1)]⟩,
  ⟨3799,2360076660828498573,122087069048393290971950975,181263,252608015,71830317,1913266271,2643,1309,37259753,[3,7,13,19,29,31,41,47,53,59,67,73],[(3,-1),(7,-1),(29,-1),(31,1),(47,-1),(59,-1),(43,1)]⟩,
  ⟨3800,2360076660828498573,21221318734465265391033929255,181263,43908623927,71830317,11007095,511,2741,5654237,[3,5,11,13,19,29,31,53,59,67,103],[(3,-1),(13,1),(19,-1),(29,1),(31,-1),(53,1),(59,-1),(73,-1)]⟩,
  ⟨4666,8183855095317,48009103890757160611294176515420975,33,2169616644712595,7515018453,10199,27,23555,300287,[3,7,17,19,31,41,43,47,53,83],[(3,-1),(19,1),(31,-1),(41,-1),(43,-1),(37,-1)]⟩,
  ⟨4667,8183855095317,196413633685154952822360745533575,33,8876280837515,7515018453,2492927,2265,147061,87637439,[3,17,19,29,31,41,43,47,53,59,83],[(3,-1),(29,-1),(31,1),(41,1),(53,-1),(13,1)]⟩,
  ⟨4669,8183855095317,82853943633992434698779100294815,33,3744316819523,7515018453,5909735,127,4529,70043,[3,5,13,17,19,23,41,43,53,59,67,83],[(13,1),(17,-1),(19,1),(41,-1),(43,-1),(67,-1),(31,-1)]⟩]

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private theorem extra78OK : extra78.all Dove28.pass = true := by
  decide +kernel

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private def extra84 : List Dove28.Witness := [
  ⟨4670,8183855095317,455669573540147064655213064135,33,20592517067,7515018453,1074561215,1,107,2479429,[3,5,7,13,17,19,29,31,37,41,43,53,71,83],[(5,1),(7,1),(13,1),(37,-1),(71,1),(47,-1),(59,-1)]⟩,
  ⟨4672,8183855095317,367639851572182939002407602175,33,16614297635,7515018453,1331860103,5475,27059,612334297,[3,7,17,19,23,37,41,43,47,53,67,71,83],[(3,1),(7,1),(17,1),(19,1),(23,-1),(37,-1),(43,1),(47,1),(53,1),(71,-1),(13,1),(31,1)]⟩,
  ⟨4674,8183855095317,42248294763739018246346371175495,33,1909275451979,7515018453,11589695,261,6905,4508591,[3,5,13,17,19,37,41,43,53,61,79,83],[(5,1),(41,-1),(43,1),(53,1),(79,-1),(83,1),(31,-1)]⟩,
  ⟨4675,8183855095317,3527452180323872275724001935,33,159411827,7515018453,138809777015,7871,1897,130282141,[3,5,7,13,17,19,29,37,41,43,53,59,61,79,83],[(3,1),(5,1),(13,-1),(37,-1),(59,-1),(67,1),(71,1)]⟩,
  ⟨4679,8183855095317,73725547592654621477485919975,33,3331788395,7515018453,6641454239,4419,5135,119107889,[3,7,17,19,41,43,47,53,59,61,71,79,83],[(7,-1),(19,1),(41,-1),(47,-1),(59,1),(29,1),(37,1)]⟩,
  ⟨4782,2225830568625297837,166224781438844605809040054775,11465133,17641903565,16933,534078239,1869,17,218173,[7,17,19,23,29,37,41,59,67],[(7,1),(17,-1),(29,1),(3,1)]⟩]

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private theorem extra84OK : extra84.all Dove28.pass = true := by
  decide +kernel

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private def extra90 : List Dove28.Witness := [
  ⟨4783,2225830568625297837,1162547039174519718226037597495,11465133,123384386957,16933,76364255,7137,107,76753,[5,7,11,17,23,41,53,59,67],[(5,-1),(7,-1),(11,-1),(17,1),(53,1),(59,1),(67,-1),(13,-1)]⟩,
  ⟨4784,2225830568625297837,17288615102048298591069383200524935,11465133,1834889345394941,16933,5135,3,71,3587,[5,7,13,41,59,79],[(5,-1),(7,-1),(3,-1)]⟩,
  ⟨4786,2225830568625297837,51927359254800582617231639389775,11465133,5511196684565,16933,1709639,31,33,30377,[7,17,19,41,59,67,79],[(41,1),(59,1),(11,-1)]⟩,
  ⟨4788,2225830568625297837,96965359914899379824827252775,11465133,10291206365,16933,915554159,679,3,14717,[7,13,17,19,37,41,59,71,83],[(7,-1),(37,1),(23,-1),(29,-1)]⟩,
  ⟨4791,2225830568625297837,699953607508796788072071575,11465133,74288045,16933,126832746623,18849,11,2159945,[7,11,19,29,41,53,59,67,71,83],[(11,-1),(19,1),(67,-1),(71,1),(5,-1)]⟩,
  ⟨4792,2225830568625297837,68087190269130189086189975,11465133,7226285,16933,1303872845951,228713,117,92094941,[7,13,17,19,23,29,41,59,71,79,83],[(7,1),(17,1),(19,-1),(41,-1),(59,1),(71,1),(83,-1),(3,1)]⟩]

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private theorem extra90OK : extra90.all Dove28.pass = true := by
  decide +kernel

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private def extra96 : List Dove28.Witness := [
  ⟨4793,2225830568625297837,347837762164857764466095,11465133,36917,16933,255225418874855,10331961,95,497906371,[5,7,11,13,17,23,37,41,53,59,71,79,83],[(5,1),(7,1),(11,-1),(13,1),(23,1),(37,-1),(41,-1),(53,1),(19,1)]⟩,
  ⟨4794,2225830568625297837,853427199821127355143020015,11465133,90576629,16933,104024149415,91163,75,14906557,[5,7,23,29,41,59,67,71,79,83],[(29,1),(59,-1),(67,1),(79,-1),(3,-1)]⟩,
  ⟨4796,2830402022303513637,130719310145392571816365069775,12928767,15644706935,16933,534078239,1869,17,218173,[7,17,19,23,29,37,41,59,67],[(7,1),(17,-1),(29,1),(3,1)]⟩,
  ⟨4797,2830402022303513637,371020339859475937878789368255,12928767,44404338407,16933,188168495,93,1,4567,[5,7,17,19,37,41,47,59,67],[(5,-1),(7,-1),(17,-1),(41,1),(3,1)]⟩,
  ⟨4798,2830402022303513637,1605878935794806470017078576575,12928767,192194292455,16933,43474223,6321,125,36919,[7,13,19,37,41,59,67,71],[(19,-1),(37,1),(67,-1),(71,-1),(3,1)]⟩,
  ⟨4800,2830402022303513637,40835719684533459238684475404775,12928767,4887287625935,16933,1709639,31,33,30377,[7,17,19,41,59,67,79],[(41,1),(59,1),(11,-1)]⟩]

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private theorem extra96OK : extra96.all Dove28.pass = true := by
  decide +kernel

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private def extra102 : List Dove28.Witness := [
  ⟨4805,2830402022303513637,5091471892770398713782422776415,12928767,609355921031,16933,13712015,27,1,827,[5,7,19,37,41,47,59,83],[(7,1),(19,-1),(37,-1),(41,-1),(83,-1),(3,-1)]⟩,
  ⟨4806,2830402022303513637,76253641883948996095779067775,12928767,9126164135,16933,915554159,679,3,14717,[7,13,17,19,37,41,59,71,83],[(7,-1),(37,1),(23,-1),(29,-1)]⟩,
  ⟨4807,2830402022303513637,486482132661003515874695,12928767,58223,16933,143508536652455,89007,1,2163463,[5,7,13,17,19,23,29,37,41,47,59,71,83],[(7,1),(13,1),(19,1),(23,-1),(37,1),(41,1),(47,1),(53,1)]⟩,
  ⟨4808,2830402022303513637,560384153261248314130862861277575,12928767,67067718143855,16933,124583,341,141,15935,[7,19,41,59,79,83],[(41,-1),(59,1),(11,1)]⟩,
  ⟨4809,2830402022303513637,3575132560918997825326886735,12928767,427877879,16933,19527762335,10113,11,561727,[5,7,19,23,29,41,47,59,79,83],[(5,-1),(7,-1),(29,-1),(79,-1),(17,-1)]⟩,
  ⟨4810,2830402022303513637,53543824601106652791524975,12928767,6408215,16933,1303872845951,228713,117,92094941,[7,13,17,19,23,29,41,59,71,79,83],[(7,1),(17,1),(19,-1),(41,-1),(59,1),(71,1),(83,-1),(3,1)]⟩]

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private theorem extra102OK : extra102.all Dove28.pass = true := by
  decide +kernel

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private def extra108 : List Dove28.Witness := [
  ⟨4811,2830402022303513637,151973323442289946433817695,12928767,18188423,16933,459385485455,136099,33,9659759,[5,7,13,17,19,41,47,59,71,79,83],[(13,-1),(41,1),(47,1),(59,-1),(83,-1),(3,1)]⟩,
  ⟨4835,28995068598341373,10666169619719427174932396735,93651,601777049,3305973,29453522735,153759,1645,27773341,[3,5,7,11,13,17,23,29,37,43,61,71,83],[(5,1),(7,1),(13,-1),(17,1),(23,1),(29,-1),(37,-1),(43,-1),(19,-1)]⟩,
  ⟨4838,28995068598341373,92783564105991692329414655,93651,5234777,3305973,3385904307695,588179,695,495862921,[3,5,7,11,13,17,29,37,41,47,59,61,71,83],[(3,1),(5,1),(11,1),(17,1),(37,1),(41,-1),(59,1),(19,1)]⟩,
  ⟨4839,28995068598341373,24494196506960450760478217076575,93651,1381943642105,3305973,12825743,1047,643,916175,[3,7,11,17,23,29,41,67,71,83],[(3,-1),(11,-1),(17,-1),(23,1),(29,1),(41,-1),(71,-1),(5,1)]⟩,
  ⟨4840,28995068598341373,870577425425329003925496102695,93651,49117305713,3305973,360859655,12469,1253,5126089,[3,5,11,13,17,41,43,47,67,71,83],[(3,1),(11,1),(13,-1),(17,-1),(47,1),(67,-1),(29,1),(53,1)]⟩,
  ⟨4841,28995068598341373,53159112784206475014200834609735,93651,2999196071249,3305973,5909735,1,1,1141,[3,5,11,13,17,23,59,67,71,83],[(3,1),(5,1),(13,1),(17,1),(23,-1),(71,1),(19,-1),(41,-1)]⟩]

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private theorem extra108OK : extra108.all Dove28.pass = true := by
  decide +kernel

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private def extra114 : List Dove28.Witness := [
  ⟨4842,28995068598341373,193712017930909392624317200775,93651,10929082385,3305973,1621769639,2073,161,3730351,[3,7,11,17,29,43,47,59,67,71,83],[(3,1),(7,1),(11,1),(43,1),(59,1),(67,1),(71,-1),(19,1)]⟩,
  ⟨4846,28995068598341373,241070298774062965313015,93651,13601,3305973,1303172854505015,420679,25,338690329,[3,5,11,13,17,23,37,41,43,47,59,61,71,79,83],[(3,1),(5,1),(11,-1),(17,1),(23,-1),(41,-1),(59,1),(71,-1),(7,-1)]⟩,
  ⟨4847,28995068598341373,33666000438916203885979627768775,93651,1899409733585,3305973,9331559,193,871,1864961,[3,11,17,41,43,67,71,79,83],[(11,-1),(41,-1),(43,-1),(71,1),(79,1),(83,-1),(19,-1)]⟩,
  ⟨4848,28995068598341373,101490383090432578924271135,93651,5726009,3305973,3095428944335,304937,325,98852363,[3,5,7,11,13,17,23,29,41,47,67,71,79,83],[(7,1),(13,1),(23,-1),(29,1),(47,1),(83,1),(37,1)]⟩,
  ⟨5122,1956024223887573,518038886638324765452113322865775,8319,66588944915495,28263893,116831,573,10145,1171433,[7,11,13,19,29,37,43,53,71],[(11,-1),(13,1),(43,-1),(71,1),(83,-1)]⟩,
  ⟨5125,1956024223887573,398671743033905018878403023535,8319,51245440103,28263893,151811615,10847,6211,35573217,[5,7,17,19,23,29,37,53,61,67,71],[(5,-1),(7,1),(17,-1),(19,1),(61,-1),(71,1),(11,1)]⟩]

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private theorem extra114OK : extra114.all Dove28.pass = true := by
  decide +kernel

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private def extra120 : List Dove28.Witness := [
  ⟨5127,1956024223887573,934776088559460767527293815,8319,120156527,28263893,64745987735,12417,1865,332297557,[5,7,11,13,19,23,29,37,43,53,61,71,79],[(11,1),(43,-1),(53,-1),(61,1),(41,-1)]⟩,
  ⟨5129,1956024223887573,1250885298404018561929551335,8319,160789343,28263893,48384133415,2483,61,1700337,[5,7,17,29,37,41,43,53,61,67,71,79],[(17,-1),(29,1),(43,1),(53,1),(67,-1),(11,-1),(19,1)]⟩,
  ⟨5132,1956024223887573,351079819508223287019251884516775,8319,45127953451295,28263893,172391,13,5323,1562019,[7,29,31,37,53,67,71,83],[(37,1),(53,-1),(23,-1),(79,-1)]⟩,
  ⟨5134,1956024223887573,2848394663214094977249613775,8319,366133895,28263893,21248109311,23781,2831,277767907,[7,11,13,17,29,31,37,43,53,71,79,83],[(7,1),(13,1),(17,-1),(37,1),(71,1),(79,1),(83,-1),(61,-1)]⟩,
  ⟨5137,1956024223887573,633506535738468718964338415,8319,81431207,28263893,95536506335,167979,3137,267050549,[5,7,23,29,31,37,53,61,67,71,79,83],[(5,1),(7,-1),(29,-1),(31,-1),(53,-1),(67,1),(71,1),(83,1),(19,-1)]⟩,
  ⟨5149,16599953313610173,126257101211823301581735335,4773,240053429,728658437,2190987935,241,139,73713,[5,13,17,23,29,41,47,53,59,61,71,83],[(5,-1),(13,1),(23,-1),(29,1),(47,1),(59,1),(61,1),(67,-1)]⟩]

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private theorem extra120OK : extra120.all Dove28.pass = true := by
  decide +kernel

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private def extra126 : List Dove28.Witness := [
  ⟨6113,2830402022303513637,193564767425337440136266522975,12928767,19037534945,16933,534078239,1869,17,218173,[7,17,19,23,29,37,41,59,67],[(7,1),(17,-1),(29,1),(3,1)]⟩,
  ⟨6114,2830402022303513637,549394467543404564131445833295,12928767,54034194929,16933,188168495,93,1,4567,[5,7,17,19,37,41,47,59,67],[(5,-1),(7,-1),(17,-1),(41,1),(3,1)]⟩,
  ⟨6115,2830402022303513637,2377931633625028422215737924175,12928767,233874982385,16933,43474223,6321,125,36919,[7,13,19,37,41,59,67,71],[(19,-1),(37,1),(67,-1),(71,-1),(3,1)]⟩,
  ⟨6117,2830402022303513637,60468163231517755507885082537975,12928767,5947181327945,16933,1709639,31,33,30377,[7,17,19,41,59,67,79],[(41,1),(59,1),(11,-1)]⟩,
  ⟨6121,2830402022303513637,13825241890404897336989414910815,12928767,1359743971553,16933,7477535,73,27,51773,[5,7,13,17,41,59,67,101],[(5,-1),(7,1),(17,1),(41,1),(67,1),(101,-1),(53,-1)]⟩,
  ⟨6122,2830402022303513637,2205053094262161047719132175,12928767,216871985,16933,46882648943,5625,107,16374121,[7,13,17,23,29,41,47,59,67,101],[(7,1),(13,1),(17,-1),(23,-1),(41,1),(5,-1)]⟩]

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private theorem extra126OK : extra126.all Dove28.pass = true := by
  decide +kernel

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private def extra132 : List Dove28.Witness := [
  ⟨6123,2830402022303513637,64517990112960751556784861695,12928767,6345491009,16933,1602324095,23503,99,1781957,[5,7,23,29,41,59,67,71,101],[(7,1),(41,-1),(71,-1),(17,-1)]⟩,
  ⟨6126,2830402022303513637,503171540839158884306760575,12928767,49488065,16933,205454247167,19131,17,5156495,[7,13,17,37,41,47,59,67,79,101],[(17,1),(41,-1),(47,-1),(79,-1),(101,-1),(53,-1)]⟩,
  ⟨6128,2830402022303513637,2348140940630827827602975,12928767,230945,16933,44025777299039,457103,51,235555739,[7,23,29,37,41,47,59,67,71,79,101],[(7,-1),(23,-1),(71,-1),(101,1),(19,1)]⟩,
  ⟨6398,461226539831149053,24696639617000250320891855,108147,51110653,39435317,9453987095,13553,887,9860901,[5,7,19,23,29,31,41,43,53,61,67,71],[(7,1),(23,-1),(29,-1),(31,1),(41,1),(67,-1),(17,1)]⟩,
  ⟨6400,461226539831149053,688513513525268138691004175,108147,1424905405,39435317,339109847,3317,4523,57023955,[19,23,29,31,37,41,53,67,71,89],[(19,-1),(37,1),(41,-1),(67,1),(71,-1),(89,1),(59,1)]⟩,
  ⟨6516,35524037265407397,1619603527116815752203581183772335,99897,279481031260919,3559733,20735,1,19,1401,[5,11,13,23,29,37,47,89],[(11,1),(47,-1),(53,1)]⟩]

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private theorem extra132OK : extra132.all Dove28.pass = true := by
  decide +kernel

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private def extra138 : List Dove28.Witness := [
  ⟨6517,35524037265407397,22661525337416066475707759855,99897,3910504247,3559733,1481916095,13499,2033,52326981,[5,11,17,23,29,31,37,41,43,47,89],[(5,1),(31,1),(37,1),(41,-1),(43,1),(53,1)]⟩,
  ⟨6520,35524037265407397,172356640077068702315240641175,99897,29742100895,3559733,194842967,7,1,3195,[11,17,19,23,29,31,37,47,61,89],[(19,-1),(23,-1),(37,-1),(47,-1),(43,-1),(53,1)]⟩,
  ⟨6521,35524037265407397,3963172447341297880367023775,99897,683890535,3559733,8473635599,11601,293,11143897,[11,13,19,23,29,37,41,43,47,61,89],[(13,-1),(29,1),(37,-1),(61,-1),(89,-1),(17,-1)]⟩,
  ⟨6522,35524037265407397,7851881660393952457684794815,99897,1354931591,3559733,4276997615,23517,2153,94490543,[5,11,17,23,31,37,41,47,59,61,89],[(11,1),(17,1),(23,-1),(31,1),(37,-1),(41,1),(47,1),(59,-1),(19,1)]⟩,
  ⟨6523,35524037265407397,303498402569109357340242149495,99897,52372105343,3559733,110651255,9479,1991,7706601,[5,11,13,23,37,43,47,59,61,89],[(13,-1),(23,-1),(43,-1),(59,1),(67,1)]⟩,
  ⟨6524,35524037265407397,167705878349388010093539935,99897,28939559,3559733,200246285135,648963,2761,116853577,[5,13,19,23,29,31,37,41,47,53,83,89],[(19,1),(23,-1),(29,1),(31,1),(37,-1),(41,1),(89,-1),(11,1)]⟩]

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private theorem extra138OK : extra138.all Dove28.pass = true := by
  decide +kernel

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private def extra144 : List Dove28.Witness := [
  ⟨6525,35524037265407397,3790703458231105459337291855,99897,654129047,3559733,8859168095,10807,325,16124577,[5,17,19,23,29,37,43,47,53,83,89],[(5,-1),(17,1),(23,1),(29,-1),(53,1),(11,-1)]⟩,
  ⟨6527,35524037265407397,4317233578927943588455658975,99897,744987815,3559733,7778703311,12153,2483,154000321,[17,23,37,41,43,47,53,59,83,89],[(17,-1),(47,1),(59,-1),(89,-1),(29,1)]⟩,
  ⟨6530,35524037265407397,1313422398559096556763990815,99897,226645991,3559733,25568681615,2697,83,8667463,[5,17,19,23,37,47,53,59,61,83,89],[(17,1),(23,-1),(59,1),(61,1),(83,-1),(67,-1)]⟩,
  ⟨6531,35524037265407397,31426497490467328086695,99897,5423,3559733,1068603943056455,486591,41,690464479,[5,13,19,23,31,37,41,43,47,53,59,61,83,89],[(5,1),(23,-1),(37,-1),(41,1),(43,-1),(53,1),(89,-1),(17,-1)]⟩,
  ⟨6677,37951597826309277,25197062421231024549957797975,2697,57352391005,5217568653,7660319,77,3629,5913911,[3,11,17,23,37,47,59,61,67,83,89],[(3,-1),(23,1),(47,1),(67,1),(83,1),(19,1)]⟩,
  ⟨6678,37951597826309277,5802246151185131417198975,2697,13206805,5217568653,33266002679,13459,62833,8074297937,[3,7,11,13,17,23,37,41,47,59,67,71,83,89],[(7,-1),(11,-1),(17,-1),(23,1),(59,-1),(67,-1),(43,1)]⟩]

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private theorem extra144OK : extra144.all Dove28.pass = true := by
  decide +kernel

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private def extra150 : List Dove28.Witness := [
  ⟨6758,8183855095317,50751937043016248541477220125109775,33,2230732606535485,7515018453,10199,27,23555,300287,[3,7,17,19,31,41,43,47,53,83],[(3,-1),(19,1),(31,-1),(41,-1),(43,-1),(37,-1)]⟩,
  ⟨6759,8183855095317,207635043425548649789795757379175,33,9126316917445,7515018453,2492927,2265,147061,87637439,[3,17,19,29,31,41,43,47,53,59,83],[(3,-1),(29,-1),(31,1),(41,1),(53,-1),(13,1)]⟩,
  ⟨6761,8183855095317,87587515498025329202498279204735,33,3849790532749,7515018453,5909735,127,4529,70043,[3,5,13,17,19,23,41,43,53,59,67,83],[(13,1),(17,-1),(19,1),(41,-1),(43,-1),(67,-1),(31,-1)]⟩,
  ⟨6766,8183855095317,44662004125365052218762113071655,33,1963057859077,7515018453,11589695,261,6905,4508591,[3,5,13,17,19,37,41,43,53,61,79,83],[(5,1),(41,-1),(43,1),(53,1),(79,-1),(83,1),(31,-1)]⟩,
  ⟨6770,8183855095317,868165914640339572028412987255,33,38159056117,7515018453,596221295,921,3371,14154469,[3,5,17,19,23,29,31,41,43,53,73,79,83],[(31,-1),(41,1),(53,1),(67,1)]⟩,
  ⟨6773,8183855095317,183061155962309922409050575,33,8046205,7515018453,2827574223383,94285,56203,66576538831,[3,7,13,17,19,29,41,43,47,53,59,67,73,79,83],[(3,1),(29,1),(41,-1),(53,1),(67,-1),(73,1),(83,-1),(5,-1),(31,-1)]⟩]

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private theorem extra150OK : extra150.all Dove28.pass = true := by
  decide +kernel

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private def extra156 : List Dove28.Witness := [
  ⟨6903,2830402022303513637,138187503226502085937196876975,12928767,16085402905,16933,534078239,1869,17,218173,[7,17,19,23,29,37,41,59,67],[(7,1),(17,-1),(29,1),(3,1)]⟩,
  ⟨6904,2830402022303513637,392217296391816558808980072095,12928767,45655164841,16933,188168495,93,1,4567,[5,7,17,19,37,41,47,59,67],[(5,-1),(7,-1),(17,-1),(41,1),(3,1)]⟩,
  ⟨6907,2830402022303513637,43168726482618290871444072491975,12928767,5024957699905,16933,1709639,31,33,30377,[7,17,19,41,59,67,79],[(41,1),(59,1),(11,-1)]⟩,
  ⟨6909,2830402022303513637,203122045264976189063492495,12928767,23643961,16933,363342828095,13631,3,248861,[5,7,13,17,23,37,41,59,67,73,79],[(5,1),(7,1),(17,1),(37,1),(67,1),(53,-1)]⟩,
  ⟨6912,2830402022303513637,5382355428798542897390702435135,12928767,626520876553,16933,13712015,27,1,827,[5,7,19,37,41,47,59,83],[(7,1),(19,-1),(37,-1),(41,-1),(83,-1),(3,-1)]⟩,
  ⟨6913,2830402022303513637,6461916562731465276432040956335,12928767,752184741913,16933,11421215,911,51,88469,[5,7,13,29,41,59,73,83],[(7,-1),(41,1),(59,1),(37,1)]⟩]

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private theorem extra156OK : extra156.all Dove28.pass = true := by
  decide +kernel

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private def extra162 : List Dove28.Witness := [
  ⟨6914,2830402022303513637,866769566693859819687924087575,12928767,100894345585,16933,85147127,3609,55,136051,[7,13,23,41,47,59,73,83],[(13,-1),(41,-1),(47,-1),(3,1)]⟩,
  ⟨6915,2830402022303513637,592399752574725702440660223715175,12928767,68956949640865,16933,124583,341,141,15935,[7,19,41,59,79,83],[(41,-1),(59,1),(11,1)]⟩,
  ⟨6916,2830402022303513637,3779385323772533110725447215,12928767,439930777,16933,19527762335,10113,11,561727,[5,7,19,23,29,41,47,59,79,83],[(5,-1),(7,-1),(29,-1),(79,-1),(17,-1)]⟩,
  ⟨6917,2830402022303513637,2787421801889251558353228335,12928767,324463513,16933,26477133215,57197,153,16798913,[5,7,13,23,37,41,59,73,79,83],[(5,-1),(23,1),(41,-1),(79,-1),(19,1),(47,1)]⟩,
  ⟨6918,2830402022303513637,235182323710391730895540175,12928767,27375865,16933,313811587583,115823,27,898055,[7,13,29,37,41,47,59,73,79,83],[(13,-1),(29,-1),(37,1),(41,1),(5,1),(17,-1)]⟩,
  ⟨7079,1278910785575594853,194423491863758498055041655958175,4990227,8831197324495,51357,2492927,117,43,44195,[3,17,19,29,31,47,53,59],[(17,-1),(29,1),(31,1),(47,-1),(5,-1)]⟩]

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private theorem extra162OK : extra162.all Dove28.pass = true := by
  decide +kernel

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private def extra168 : List Dove28.Witness := [
  ⟨7080,1278910785575594853,1334996237084747888876095918775,4990227,60638840935,51357,363059879,5297,115,1296241,[3,7,13,17,19,31,41,43,53,73],[(7,1),(17,1),(19,1),(31,1),(11,-1)]⟩,
  ⟨7081,1278910785575594853,87553977364234132391613639575,4990227,3976918855,51357,5535825863,1641,5,6977,[3,17,19,23,29,41,47,53,59,73],[(3,-1),(17,-1),(19,1),(23,1),(41,-1),(73,-1),(79,-1)]⟩,
  ⟨7082,1278910785575594853,146817345483377294354960997575,4990227,6668808055,51357,3301269143,165,1,30847,[3,17,19,23,29,31,43,47,53,79],[(3,1),(17,1),(29,1),(31,1),(43,1),(79,-1),(5,1)]⟩,
  ⟨7084,1278910785575594853,34975197904994323713694350575,4990227,1588660255,51357,13857922223,3231,7,267305,[3,17,19,29,41,43,47,53,73,79],[(17,-1),(29,-1),(43,1),(53,-1),(73,-1),(11,-1)]⟩,
  ⟨7085,1278910785575594853,535477908217532711040475775,4990227,24322735,51357,905142051359,77621,29,15029929,[3,7,13,17,19,23,31,41,53,59,73,79],[(13,-1),(17,1),(23,1),(53,-1),(79,1),(11,-1),(67,1)]⟩,
  ⟨7086,1278910785575594853,4576909481380125888417532295,4990227,207894583,51357,105897565655,12559,11,1535113,[3,5,7,17,19,23,29,31,41,43,53,83],[(3,1),(5,-1),(17,1),(23,1),(29,-1),(31,-1),(41,1),(43,1),(83,1),(11,1)]⟩]

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private theorem extra168OK : extra168.all Dove28.pass = true := by
  decide +kernel

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private def extra174 : List Dove28.Witness := [
  ⟨7088,1278910785575594853,1832832806427194795837119473695,4990227,83251812943,51357,264445055,47,1,8689,[3,5,7,17,19,29,43,53,73,83],[(3,1),(29,-1),(43,-1),(53,-1),(23,-1),(31,-1)]⟩,
  ⟨7089,1278910785575594853,622450172418155301585270815,4990227,28273231,51357,778670476415,42293,11,1085581,[3,5,13,17,19,23,31,47,53,59,73,83],[(3,1),(5,1),(13,1),(19,1),(23,1),(31,-1),(59,-1),(67,-1)]⟩,
  ⟨7091,1278910785575594853,971157150200588822923179455,4990227,44112367,51357,499078416095,389503,137,28068661,[3,5,7,17,19,29,31,41,53,59,79,83],[(5,1),(19,-1),(29,1),(31,-1),(59,1),(23,-1)]⟩,
  ⟨7092,1278910785575594853,248650245502336398072185015,4990227,11294311,51357,1949258370215,1252799,205,25617353,[3,5,13,17,19,31,43,47,53,73,79,83],[(3,-1),(31,1),(43,1),(73,-1),(23,-1)]⟩,
  ⟨7920,1278910785575594853,265543712432298404441847429367175,4990227,10320796873205,51357,2492927,117,43,44195,[3,17,19,29,31,47,53,59],[(17,-1),(29,1),(31,1),(47,-1),(5,-1)]⟩,
  ⟨7921,1278910785575594853,1823338596999621554134879735775,4990227,70867079165,51357,363059879,5297,115,1296241,[3,7,13,17,19,31,41,43,53,73],[(7,1),(17,1),(19,1),(31,1),(11,-1)]⟩]

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private theorem extra174OK : extra174.all Dove28.pass = true := by
  decide +kernel

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private def extra180 : List Dove28.Witness := [
  ⟨7922,1278910785575594853,119581270579195667248177200575,4990227,4647724445,51357,5535825863,1641,5,6977,[3,17,19,23,29,41,47,53,59,73],[(3,-1),(17,-1),(19,1),(23,1),(41,-1),(73,-1),(79,-1)]⟩,
  ⟨7923,1278910785575594853,200523211446232684364323998575,4990227,7793667245,51357,3301269143,165,1,30847,[3,17,19,23,29,31,43,47,53,79],[(3,1),(17,1),(29,1),(31,1),(43,1),(79,-1),(5,1)]⟩,
  ⟨7925,1278910785575594853,47769144591100535901023391575,4990227,1856627045,51357,13857922223,3231,7,267305,[3,17,19,29,41,43,47,53,73,79],[(17,-1),(29,-1),(43,1),(53,-1),(73,-1),(11,-1)]⟩,
  ⟨7926,1278910785575594853,731356022415265681257052775,4990227,28425365,51357,905142051359,77621,29,15029929,[3,7,13,17,19,23,31,41,53,59,73,79],[(13,-1),(17,1),(23,1),(53,-1),(79,1),(11,-1),(67,1)]⟩,
  ⟨7927,1278910785575594853,31742080575531640589307187079838095,4990227,1233708616002317,51357,20855,1,29,2957,[3,5,17,19,43,53,97],[(3,-1),(5,-1),(17,1),(53,1),(97,1),(67,-1)]⟩,
  ⟨7928,1278910785575594853,261592359836961106921793735,4990227,10167221,51357,2530582662335,6339,5,5531767,[3,5,7,13,17,19,23,29,31,47,53,59,97],[(5,-1),(13,-1),(19,-1),(31,-1),(59,1),(97,-1),(79,1)]⟩]

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private theorem extra180OK : extra180.all Dove28.pass = true := by
  decide +kernel

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private def extra186 : List Dove28.Witness := [
  ⟨7929,1278910785575594853,14874389271803277581916096455,4990227,578117813,51357,44504757695,7491,43,6301087,[3,5,17,19,23,31,41,43,53,73,97],[(3,1),(5,-1),(17,-1),(19,-1),(41,1),(43,-1),(53,-1),(73,1),(11,1)]⟩,
  ⟨7933,1278910785575594853,47058328538526099173015,4990227,1829,51357,14067246138178415,10173297,97,7970052581,[3,5,7,13,17,19,23,29,41,43,47,53,73,79,97],[(5,1),(7,1),(13,1),(19,-1),(23,1),(41,-1),(43,1),(47,-1),(73,1),(31,1)]⟩,
  ⟨7934,1278910785575594853,3156140525598249630661879295,4990227,122668637,51357,209743858055,12023,13,3743189,[3,5,17,19,31,41,53,59,73,79,97],[(3,-1),(17,-1),(41,-1),(59,-1),(73,1),(79,1),(7,-1)]⟩,
  ⟨8574,190885054729846293,638924881056125995608110248415,30039,679052906311,211544133,1385615,31,541,318001,[3,5,7,11,23,37,41,43,47,59,61],[(5,1),(7,-1),(11,-1),(43,1),(47,-1),(61,-1),(17,-1)]⟩,
  ⟨8575,190885054729846293,7080850576727532744466902575,30039,7525567255,211544133,125027903,3725,8591,56091053,[3,7,11,13,23,29,37,41,43,47,59,73],[(11,-1),(13,-1),(29,1),(59,1),(73,-1),(17,1)]⟩,
  ⟨8576,190885054729846293,116327860352610884604802175,30039,123633895,211544133,7610420207,39717,13385,717555287,[3,13,23,29,37,41,43,47,59,61,71,79],[(3,-1),(23,-1),(37,-1),(59,1),(71,-1),(5,-1)]⟩]

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private theorem extra186OK : extra186.all Dove28.pass = true := by
  decide +kernel

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private def extra192 : List Dove28.Witness := [
  ⟨8578,190885054729846293,5426204283651396500255,30039,5767,211544133,163153440745295,215529,1091,9601344539,[3,5,7,11,13,23,29,37,41,43,47,53,59,61,71,83],[(5,1),(11,-1),(23,1),(37,-1),(41,1),(47,1),(61,1),(17,1),(73,1),(79,-1)]⟩,
  ⟨8579,190885054729846293,8547015062406244199750975,30039,9083815,211544133,103580477231,239947,13025,1642091917,[3,7,11,23,37,41,43,47,53,59,71,73,83],[(11,1),(23,-1),(41,-1),(43,-1),(53,-1),(59,-1),(71,1),(79,1)]⟩]

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private theorem extra192OK : extra192.all Dove28.pass = true := by
  decide +kernel

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private def extra : List Dove28.Witness :=
  ((((((extra0 ++ extra6) ++ (extra12 ++ extra18)) ++ ((extra24 ++ extra30) ++ (extra36 ++ extra42))) ++ (((extra48 ++ extra54) ++ (extra60 ++ extra66)) ++ ((extra72 ++ extra78) ++ (extra84 ++ extra90)))) ++ ((((extra96 ++ extra102) ++ (extra108 ++ extra114)) ++ ((extra120 ++ extra126) ++ (extra132 ++ extra138))) ++ (((extra144 ++ extra150) ++ (extra156 ++ extra162)) ++ ((extra168 ++ extra174) ++ (extra180 ++ extra186))))) ++ extra192)

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private theorem extraOK : extra.all Dove28.pass = true :=
  (joinAll (joinAll (joinAll (joinAll (joinAll (joinAll extra0OK extra6OK) (joinAll extra12OK extra18OK)) (joinAll (joinAll extra24OK extra30OK) (joinAll extra36OK extra42OK))) (joinAll (joinAll (joinAll extra48OK extra54OK) (joinAll extra60OK extra66OK)) (joinAll (joinAll extra72OK extra78OK) (joinAll extra84OK extra90OK)))) (joinAll (joinAll (joinAll (joinAll extra96OK extra102OK) (joinAll extra108OK extra114OK)) (joinAll (joinAll extra120OK extra126OK) (joinAll extra132OK extra138OK))) (joinAll (joinAll (joinAll extra144OK extra150OK) (joinAll extra156OK extra162OK)) (joinAll (joinAll extra168OK extra174OK) (joinAll extra180OK extra186OK))))) extra192OK)

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
def rows : List (ℕ × ℕ × ℕ) :=
  ram.flatMap (fun g => g.rows.map (fun m => (m.id,m.a,m.b))) ++
  extra.map (fun w => (w.id,w.a,w.b))

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem size : rows.length = 295 := by decide +kernel

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
private theorem impossible (i a b : ℕ) (mem : (i,a,b) ∈ rows) (u v : ℤ) :
    (b:ℤ)*v^2-(a:ℤ)*u^2 ≠ 2 := by
  rw [rows,List.mem_append] at mem
  rcases mem with fromGroup|fromExtra
  · obtain ⟨g,member,row⟩ := List.mem_flatMap.mp fromGroup
    obtain ⟨m,hm,eq⟩ := List.mem_map.mp row
    have ids : m.id=i ∧ m.a=a ∧ m.b=b := by simpa only [Prod.mk.injEq] using eq
    rw [← ids.2.1,← ids.2.2]
    exact Dove28.transfer g (List.all_eq_true.mp ramOK g member) m hm u v
  · obtain ⟨m,hm,eq⟩ := List.mem_map.mp fromExtra
    have ids : m.id=i ∧ m.a=a ∧ m.b=b := by simpa only [Prod.mk.injEq] using eq
    rw [← ids.2.1,← ids.2.2]
    exact Dove28.transferExtra m (List.all_eq_true.mp extraOK m hm) u v

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem cover : ∀ i a b : ℕ, (i,a,b) ∈ rows → ∀ u v : ℕ,
    0 < u → 0 < v → a*u^2+2 ≠ b*v^2 := by
  intro i a b mem u v _ _ hit
  apply impossible i a b mem (u:ℤ) (v:ℤ)
  apply sub_eq_iff_eq_add.mpr
  rw [add_comm]
  exact_mod_cast hit.symm

end KiteDove

namespace KiteBounds

namespace Larch

structure State where
  a : Int
  p : Int
  c : Int
  r : Int
  t : Int
  e : Int

def start (D : Int) : State := ⟨2,-1,(D-1)/2,0,1,1⟩

def digit (n : Int) (z : State) := (n+z.p)/z.a

def advance (n : Int) (z : State) : State :=
  let d := digit n z
  ⟨z.c+2*z.p*d-z.a*d^2, z.a*d-z.p,z.a,z.r*d+z.t,z.r,-z.e⟩

def valid (D n m s : Int) (z : State) : Prop :=
  let d := digit n z
  0 < z.a ∧ z.p ≤ n ∧ z.p^2 + z.a*z.c = D ∧ 0 < d ∧
  z.a*d ≤ n+z.p ∧ n+z.p < z.a*(d+1) ∧ (z.e*z.a = s*m → z.p%m ≠ 0)

instance (D n m s : Int) (z : State) : Decidable (valid D n m s z) := by
  unfold valid
  infer_instance

def scan (D n m s W : Int) (z : State) : Nat → Bool
  | 0 => decide (W < z.r)
  | j+1 => decide (valid D n m s z) && scan D n m s W (advance n z) j

end Larch

namespace Larch
-- Trace lemmas from the Juniper reduction by @AvPrince26.
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
lemma traceCutBelow (n A t z d q : ℤ)
    (pa : 0 < A) (small : A ≤ n) (nt : n ≤ t) (dt : t^2 < d)
    (norm : A*q = z^2-d) (bound : -n ≤ q)
    (left : A-t ≤ z) (right : z ≤ t-A) : False := by
  have ab := mul_le_mul_of_nonneg_left bound pa.le
  have sq := mul_nonneg (show 0 ≤ t-A-z by omega) (show 0 ≤ t-A+z by omega)
  have size := mul_nonneg pa.le (show 0 ≤ 2*t-A-n by omega)
  nlinarith only [ab,sq,size,dt,norm]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
lemma traceCutAbove (n A t z d q : ℤ)
    (pa : 0 < A) (pn : 0 < n) (nt : n ≤ t) (dt : d < t^2)
    (norm : A*q = z^2-d) (bound : q ≤ n)
    (right : t+A ≤ z) : False := by
  have ab := mul_le_mul_of_nonneg_left bound pa.le
  have sq := mul_nonneg (show 0 ≤ z-t-A by omega) (show 0 ≤ z+t+A by omega)
  have size := mul_nonneg pa.le (show 0 ≤ 2*t+A-n by omega)
  nlinarith only [ab,sq,size,dt,norm]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
lemma traceBracket (D n A p C b u v : ℤ)
    (pn : 0 < n) (lower : n^2 < D) (upper : D < (n+1)^2)
    (pa : 0 < A) (pp : p ≤ n) (dis : p^2+A*C = D)
    (lo : A*b ≤ n+p) (hi : n+p < A*(b+1))
    (vp : 0 < v) (uv : v ≤ u)
    (sm : -n ≤ (A*u^2-2*p*u*v-C*v^2)) (bg : (A*u^2-2*p*u*v-C*v^2) ≤ n) :
    0 ≤ u-b*v ∧ u-b*v ≤ v := by
  have id : A*(A*u^2-2*p*u*v-C*v^2) = (A*u-p*v)^2-D*v^2 := by
    rw [← dis]
    ring
  have nn := mul_le_mul_of_nonneg_left (show 1 ≤ v by omega) pn.le
  rw [mul_one] at nn
  have vv : 0 < v^2 := pow_pos vp _
  constructor
  · by_contra! h
    have big : 2 ≤ b := by
      by_contra! e
      have := mul_le_mul_of_nonneg_right (show b ≤ 1 by omega) vp.le
      linarith only [this,h,uv]
    have an : A ≤ n := by
      have := mul_le_mul_of_nonneg_left big pa.le
      linarith only [this,lo,pp]
    have dt : (n*v)^2 < D*v^2 := by rw [mul_pow]; exact mul_lt_mul_of_pos_right lower vv
    apply traceCutBelow n A (n*v) (A*u-p*v) (D*v^2) _ pa an nn dt id sm
    · linarith only [mul_le_mul_of_nonneg_right pp vp.le,
        mul_le_mul_of_nonneg_left (show 1 ≤ u by omega) pa.le]
    · linarith only [mul_le_mul_of_nonneg_right lo vp.le,
        mul_le_mul_of_nonneg_left (show u+1 ≤ b*v by omega) pa.le]
  · by_contra! h
    have dt : D*v^2 < ((n+1)*v)^2 := by rw [mul_pow]; exact mul_lt_mul_of_pos_right upper vv
    apply traceCutAbove n A ((n+1)*v) (A*u-p*v) (D*v^2) _ pa pn (by linarith only [nn,vp]) dt id bg
    linarith only [mul_le_mul_of_nonneg_right (show n+p+1 ≤ A*(b+1) by omega) vp.le,
      mul_le_mul_of_nonneg_left (show b*v+v+1 ≤ u by omega) pa.le]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
lemma shiftedCover (D n : ℤ) (m : ℕ) (A p C r t e b h k : ℕ → ℤ)
    (pn : 2 ≤ n) (lo : n^2 < D) (hi : D < (n+1)^2)
    (init : A 0 = 2 ∧ p 0 = -1 ∧ C 0 = (D-1)/2 ∧ r 0 = 0 ∧ t 0 = 1 ∧ e 0 = 1 ∧ h 0 = 2 ∧ k 0 = 1)
    (run : ∀ i < m, 0 < A i ∧ p i ≤ n ∧ (p i)^2 + A i*C i = D ∧ 0 < b i ∧
      A i*b i ≤ n+p i ∧ n+p i < A i*(b i+1) ∧
      A (i+1) = C i+2*p i*b i-A i*(b i)^2 ∧ p (i+1) = A i*b i-p i ∧
      C (i+1) = A i ∧ r (i+1) = r i*b i+t i ∧ t (i+1) = r i ∧ e (i+1) = -e i ∧
      h (i+1) = h i*b i+k i ∧ k (i+1) = h i)
    (x y : ℤ) (yn : 0 < y) (yx : y ≤ x) (yw : y < r m)
    (bez : ∃ a b : ℤ, a*x+b*y=1) (sm : -n ≤ 2*x^2+2*x*y-((D-1)/2)*y^2) (bg : 2*x^2+2*x*y-((D-1)/2)*y^2 ≤ n) :
    ∃ j < m, 2*x^2+2*x*y-((D-1)/2)*y^2 = e j*A j ∧ y = r j ∧ 2*x+y = h j := by
  have descend : ∀ (z i : ℕ), i+z = m → 0 ≤ r i → 0 ≤ t i →
      ∀ u v : ℤ, 0 < u → 0 ≤ v → v ≤ u → (∃ c d : ℤ, c*u+d*v = 1) →
      r i*u+t i*v = y → h i*u+k i*v = 2*x+y →
      -n ≤ A i*u^2-2*p i*u*v-C i*v^2 → A i*u^2-2*p i*u*v-C i*v^2 ≤ n →
      ∃ j < m, e i*(A i*u^2-2*p i*u*v-C i*v^2) = e j*A j ∧ y = r j ∧ 2*x+y = h j := by
    intro z
    induction z with
    | zero =>
      intro i rem rn tn u v up vp _ _ lim _ _ _
      have low := mul_le_mul_of_nonneg_left (show 1 ≤ u by omega) rn
      rw [mul_one] at low
      have pos := mul_nonneg tn vp
      rw [show i = m by omega] at low lim pos
      omega
    | succ z ih =>
      intro i rem rn tn u v up vp uv prim lim top small large
      have im : i < m := by omega
      obtain ⟨pa,pp,dis,bp,bl,bh,anext,pnext,cnext,rnext,tnext,enext,hnext,knext⟩ := run i im
      obtain ⟨c,d,cd⟩ := prim
      by_cases zero : v = 0
      · subst v
        rw [mul_zero,add_zero] at cd
        have cp : 0 < c := by
          by_contra! h
          have := mul_nonpos_of_nonpos_of_nonneg h up.le
          omega
        have ue : u = 1 := by
          have := mul_le_mul_of_nonneg_right (show 1 ≤ c by omega) up.le
          rw [one_mul] at this
          omega
        simp only [ue, mul_one, mul_zero, add_zero] at lim top
        exact ⟨i,im,by simp [ue],lim.symm,top.symm⟩
      have step := traceBracket D n (A i) (p i) (C i) (b i) u v
        (by omega) lo hi pa pp dis bl bh (by omega) uv small large
      have nd : ∃ c' d' : ℤ, c'*v+d'*(u-b i*v) = 1 :=
        ⟨d+c*b i,c,by linarith only [cd]⟩
      have flip :
          A (i+1)*v^2-2*p (i+1)*v*(u-b i*v)-C (i+1)*(u-b i*v)^2 =
            -(A i*u^2-2*p i*u*v-C i*v^2) := by
        rw [anext,pnext,cnext]
        ring
      obtain ⟨j,hj,he,yr,hh⟩ := ih (i+1) (by omega)
        (by rw [rnext]; exact add_nonneg (mul_nonneg rn bp.le) tn)
        (by rw [tnext]; exact rn) v (u-b i*v) (by omega) step.1 step.2 nd
        (by rw [rnext,tnext]; linarith only [lim])
        (by rw [hnext,knext]; linarith only [top])
        (by rw [flip]; omega) (by rw [flip]; omega)
      rw [enext,flip,neg_mul_neg] at he
      exact ⟨j,hj,he,yr,hh⟩
  obtain ⟨a0,p0,c0,r0,t0,e0,h0,k0⟩ := init
  have val : A 0*x^2-2*p 0*x*y-C 0*y^2 = 2*x^2+2*x*y-((D-1)/2)*y^2 := by
    rw [a0,p0,c0]
    ring
  obtain ⟨j,hj,he,yr,hh⟩ := descend m 0 (by omega) (by simp [r0]) (by simp [t0])
    x y (by omega) yn.le yx bez (by simp [r0,t0]) (by simp [h0,k0])
    (by rwa [val]) (by rwa [val])
  rw [e0,one_mul,val] at he
  exact ⟨j,hj,he,yr,hh⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
lemma openShift (m M t q s : ℤ) (lo : 3 ≤ m) (gap : m < M)
    (odd : m%2=1) (odd' : M%2=1) (sign : s=1 ∨ s= -1)
    (tp : 0 < t) (qp : 0 < q) (hit : m*t^2-M*q^2=2*s) :
    ∃ x : ℤ, q ≤ x ∧ m ∣ 2*x+q ∧ (∃ h k : ℤ, h*x+k*q=1) ∧
      2*x^2+2*x*q-((m*M-1)/2)*q^2=s*m := by
  have tq : q ≤ t := by
    by_contra bad
    have lt : t^2 < q^2 := by
      have h := mul_pos (show 0 < q-t by omega) (show 0 < q+t by omega)
      rw [show (q-t)*(q+t) = q^2-t^2 by ring] at h
      omega
    have a := mul_le_mul_of_nonneg_left (show t^2+1 ≤ q^2 by omega)
      (show 0 ≤ m by omega)
    rw [mul_add, mul_one] at a
    have b := mul_le_mul_of_nonneg_right gap.le (sq_nonneg q)
    omega
  have rem (a z : ℤ) (ha : a%2=1) : (a*z)%2=z%2 := by
    rw [Int.mul_emod, ha, one_mul]
    omega
  have sqrem (z : ℤ) : (z^2)%2=z%2 := by
    rw [pow_two, Int.mul_emod]
    rcases (show z%2=0 ∨ z%2=1 by omega) with h | h <;> rw [h] <;> decide
  have ht := rem m (t^2) odd
  have hq := rem M (q^2) odd'
  rw [sqrem] at ht hq
  have mt := rem m t odd
  have Mq := rem M q odd'
  have mM := rem m M odd
  obtain ⟨x,hx⟩ : ∃ x : ℤ, 2*x+q=m*t := ⟨(m*t-q)/2, by omega⟩
  obtain ⟨y,hy⟩ : ∃ y : ℤ, 2*y+M*q=t := ⟨(t-M*q)/2, by omega⟩
  have hd : 2*((m*M-1)/2)+1=m*M := by omega
  refine ⟨x, ?_, ⟨t,hx⟩, ⟨s*t,s*y,?_⟩, ?_⟩
  · have := mul_le_mul_of_nonneg_right lo tp.le
    omega
  · have e : 2*(t*x+y*q)=2*s := by
      calc
        _ = (2*x+q)*t+(2*y+M*q)*q-t*q-M*q^2 := by ring
        _ = 2*s := by rw [hx, hy, ← hit]; ring
    have bez : t*x+y*q=s := by omega
    calc
      _ = s*(t*x+y*q) := by ring
      _ = 1 := by rw [bez]; rcases sign with h | h <;> rw [h] <;> decide
  · have e : 2*(2*x^2+2*x*q-((m*M-1)/2)*q^2)=2*(s*m) := by
      calc
        _ = (2*x+q)^2-(2*((m*M-1)/2)+1)*q^2 := by ring
        _ = m*(m*t^2-M*q^2) := by rw [hx, hd]; ring
        _ = 2*(s*m) := by rw [hit]; ring
    omega

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
lemma divAtMatch (m F p r t h k e s : ℤ)
    (odd : m%2=1) (sg : s=1 ∨ s= -1) (even : e=1 ∨ e= -1)
    (matchF : e*F=s*m) (hx : h=F*t+p*r) (det : h*t-k*r=2*e) :
    m ∣ h ↔ m ∣ p := by
  have ee : e*e = 1 := by
    rcases even with rfl | rfl <;> ring
  have mf : m ∣ F := by
    have eq : F = e*(s*m) := by
      rw [← matchF, ← mul_assoc, ee, one_mul]
    rw [eq]
    rcases sg with rfl | rfl
    · exact ⟨e, by ring⟩
    · exact ⟨-e, by ring⟩
  obtain ⟨u, hu⟩ := mf
  constructor
  · rintro ⟨v, hv⟩
    let w := (v*(p*t-k)+k*u*t)*e
    have two : p*2 = m*w := by
      calc
        p*2 = p*2*(e*e) := by rw [ee, mul_one]
        _ = p*(h*t-k*r)*e := by rw [det]; ring
        _ = (h*(p*t-k)+k*F*t)*e := by rw [hx]; ring
        _ = m*w := by unfold w; rw [hv, hu]; ring
    refine ⟨p-(m/2)*w, ?_⟩
    calc
      p = p*(m-2*(m/2)) := by rw [show m-2*(m/2) = 1 by omega, mul_one]
      _ = m*p-(m/2)*(p*2) := by ring
      _ = m*(p-(m/2)*w) := by rw [two]; ring
  · rintro ⟨v, hv⟩
    exact ⟨u*t+v*r, by rw [hx, hu, hv]; ring⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
lemma traceLink (F p C r t h k e : ℕ → ℤ) (d : ℕ → ℤ) (N : ℕ)
    (init : F 0 = 2 ∧ p 0 = -1 ∧ r 0 = 0 ∧ t 0 = 1 ∧
      h 0 = 2 ∧ k 0 = 1 ∧ e 0 = 1)
    (run : ∀ i < N, F (i+1) = C i+2*p i*d i-F i*(d i)^2 ∧
      p (i+1) = F i*d i-p i ∧ C (i+1) = F i ∧
      r (i+1) = r i*d i+t i ∧ t (i+1) = r i ∧ e (i+1) = -e i ∧
      h (i+1) = h i*d i+k i ∧ k (i+1) = h i) :
    ∀ i ≤ N, h i = F i*t i+p i*r i ∧ k i = C i*r i-p i*t i ∧
      h i*t i-k i*r i = 2*e i ∧ (e i = 1 ∨ e i = -1) := by
  intro i
  induction i with
  | zero =>
    intro _
    obtain ⟨f0,p0,r0,t0,h0,k0,e0⟩ := init
    simp [f0,p0,r0,t0,h0,k0,e0]
  | succ i ih =>
    intro hi
    have lt : i < N := hi
    obtain ⟨hh,kk,det,sign⟩ := ih lt.le
    obtain ⟨ff,pp,cc,rr,tt,ee,hu,ku⟩ := run i lt
    refine ⟨?_,?_,?_,?_⟩
    · rw [hu,ff,tt,pp,rr,hh,kk]
      ring
    · rw [ku,cc,rr,pp,tt,hh]
      ring
    · rw [hu,tt,ku,rr,ee]
      calc
        _ = -(h i*t i-k i*r i) := by ring
        _ = 2*(-e i) := by rw [det]; ring
    · rw [ee]
      rcases sign with q | q <;> simp [q]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
lemma continuants (d : ℕ → ℤ) (x y : ℤ) :
    ∃ f g : ℕ → ℤ, f 0=x ∧ g 0=y ∧ (∀ i, f (i+1)=f i*d i+g i ∧ g (i+1)=f i) := by
  let h : ℕ → ℤ × ℤ := Nat.rec (motive := fun _ => ℤ × ℤ) (x,y)
    (fun i z => (z.1*d i+z.2,z.1))
  exact ⟨fun i => (h i).1, fun i => (h i).2, rfl, rfl, fun _ => ⟨rfl,rfl⟩⟩

def path (D n : ℤ) : ℕ → State :=
  Nat.rec (motive := fun _ => State) (start D) (fun _ z => advance n z)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
lemma pathFacts (D n m s W : ℤ) (N : ℕ)
    (test : scan D n m s W (start D) N = true) :
    W < (path D n N).r ∧ ∀ i<N, valid D n m s (path D n i) := by
  have aux (k i : ℕ) (size : i+k=N)
      (check : scan D n m s W (path D n i) k = true) :
      W < (path D n N).r ∧ ∀ j, i ≤ j → j < N → valid D n m s (path D n j) := by
    induction k generalizing i with
    | zero =>
      rw [scan] at check
      rw [show i=N by omega] at check
      exact ⟨of_decide_eq_true check, fun j l h => by omega⟩
    | succ k ih =>
      rw [scan, Bool.and_eq_true] at check
      obtain ⟨last,all⟩ := ih (i+1) (by omega) check.2
      refine ⟨last, ?_⟩
      intro j lo hi
      by_cases same : j=i
      · subst j
        exact of_decide_eq_true check.1
      · exact all j (by omega) hi
  obtain ⟨last,all⟩ := aux N 0 (by omega) test
  exact ⟨last,fun i hi => all i (Nat.zero_le _) hi⟩

-- The executable test retains only the reduced coefficients, the sign
-- and the two consecutive denominators. Reconstruct the numerator in proof.
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem exclude (m M s n W Z : ℤ) (N : ℕ)
    (low : 3 ≤ m) (gap : m < M) (odd : m%2=1) (odd' : M%2=1)
    (sign : s=1 ∨ s= -1) (mn : m ≤ n) (lo : n^2 < m*M) (hi : m*M < (n+1)^2)
    (wn : 0 ≤ W) (cut : Z < M*(W+1)^2+(2+s))
    (test : scan (m*M) n m s W (start (m*M)) N = true)
    (t q : ℤ) (tp : 0<t) (qp : 0<q) (height : M*q^2+(2+s) ≤ Z) :
    m*t^2-M*q^2 ≠ 2*s := by
  intro hit
  let D := m*M
  let z := path D n
  let F := fun i => (z i).a
  let p := fun i => (z i).p
  let C := fun i => (z i).c
  let r := fun i => (z i).r
  let v := fun i => (z i).t
  let e := fun i => (z i).e
  let d := fun i => digit n (z i)
  obtain ⟨last,all⟩ := pathFacts D n m s W N test
  obtain ⟨h,k,h0,k0,both⟩ := continuants d 2 1
  have move (i : ℕ) :
      F (i+1)=C i+2*p i*d i-F i*(d i)^2 ∧ p (i+1)=F i*d i-p i ∧
      C (i+1)=F i ∧ r (i+1)=r i*d i+v i ∧ v (i+1)=r i ∧ e (i+1)= -e i ∧
      h (i+1)=h i*d i+k i ∧ k (i+1)=h i :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,both i⟩
  have link := traceLink F p C r v h k e d N ⟨rfl,rfl,rfl,rfl,h0,k0,rfl⟩ (fun i _ => move i)
  have below : q < r N := by
    have le : q < W+1 := by
      by_contra! hle
      have small : (W+1)^2 ≤ q^2 := by
        rw [sq,sq]
        exact mul_le_mul hle hle (by omega) qp.le
      have comp := mul_le_mul_of_nonneg_left small (show 0 ≤ M by omega)
      omega
    exact lt_of_le_of_lt (by omega : q ≤ W) last
  obtain ⟨x,xy,dv,bez,val⟩ := openShift m M t q s low gap odd odd' sign tp qp hit
  have range : -n ≤ s*m ∧ s*m ≤ n := by
    rcases sign with i | i <;> rw [i] <;> omega
  have rule (i : ℕ) (lt : i < N) :
      0 < F i ∧ p i ≤ n ∧ (p i)^2+F i*C i=D ∧ 0 < d i ∧
      F i*d i ≤ n+p i ∧ n+p i < F i*(d i+1) ∧
      F (i+1)=C i+2*p i*d i-F i*(d i)^2 ∧ p (i+1)=F i*d i-p i ∧
      C (i+1)=F i ∧ r (i+1)=r i*d i+v i ∧ v (i+1)=r i ∧ e (i+1)= -e i ∧
      h (i+1)=h i*d i+k i ∧ k (i+1)=h i := by
    obtain ⟨a,b,c,u,l,w,_⟩ := all i lt
    exact ⟨a,b,c,u,l,w,move i⟩
  obtain ⟨i,lt,eq,_,num⟩ := shiftedCover D n N F p C r v e d h k
    (by omega) lo hi ⟨rfl,rfl,rfl,rfl,rfl,rfl,h0,k0⟩ rule x q qp xy below bez
    (by rw [val]; exact range.1) (by rw [val]; exact range.2)
  have matchF := eq.symm.trans val
  obtain ⟨hx,_,det,esign⟩ := link i lt.le
  have dvd := (divAtMatch m (F i) (p i) (r i) (v i) (h i) (k i) (e i) s
    odd sign esign matchF hx det).mp (num ▸ dv)
  obtain ⟨_,_,_,_,_,_,skip⟩ := all i lt
  exact skip matchF (Int.emod_eq_zero_of_dvd dvd)

end Larch

namespace Myrtle

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
lemma reducedStep (D n F p C d : ℤ)
    (nn : 3 ≤ n) (lo : n^2 < D) (hi : D < (n+1)^2)
    (fp : 0 < F) (bound : F ≤ n+p) (pp : p ≤ n)
    (disc : p^2+F*C=D) (dp : 0<d) (floor : F*d ≤ n+p)
    (next : n+p < F*(d+1)) :
    0 < F*d-p ∧ F*d-p ≤ n ∧ 0 < C+2*p*d-F*d^2 ∧
    C+2*p*d-F*d^2 ≤ n+(F*d-p) ∧ (F*d-p)^2+(C+2*p*d-F*d^2)*F = D := by
  rw [mul_add, mul_one] at next
  have gap : n-(F*d-p) < F := by omega
  have pos : 0 < F*d-p := by
    have first := mul_le_mul_of_nonneg_left (show 1 ≤ d by omega) fp.le
    rw [mul_one] at first
    omega
  have up : F*d-p ≤ n := by omega
  have eq : (F*d-p)^2+(C+2*p*d-F*d^2)*F = D := by
    rw [← disc]
    ring
  have positive : 0 < C+2*p*d-F*d^2 := by
    have sq := mul_nonneg (sub_nonneg.mpr up)
      (show 0 ≤ n+(F*d-p) by linarith only [fp, bound, pp, pos])
    by_contra! h
    have nonpos := mul_nonpos_of_nonpos_of_nonneg h fp.le
    linarith only [eq, lo, sq, nonpos]
  have cap : C+2*p*d-F*d^2 ≤ n+(F*d-p) := by
    by_contra! h
    have left := mul_le_mul_of_nonneg_left (show n+1-(F*d-p) ≤ F by omega)
      (show 0 ≤ n+1+(F*d-p) by linarith only [nn, pos])
    have right := mul_le_mul_of_nonneg_right
      (show n+1+(F*d-p) ≤ C+2*p*d-F*d^2 by omega) fp.le
    linarith only [left, right, eq, hi]
  exact ⟨pos, up, positive, cap, eq⟩

end Myrtle

namespace Oak

-- The full reduction inequality is automatic after the first digit.
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
lemma lower (D n F p C : ℤ)
    (lo : n^2 < D) (fp : 0 < F) (bound : F ≤ n+p) (other : C ≤ n+p)
    (disc : p^2+F*C=D) : n-F < p := by
  by_contra! h
  have a := mul_le_mul_of_nonneg_left other fp.le
  have b := mul_le_mul_of_nonneg_right (show F ≤ n-p by omega)
    (show 0 ≤ n+p by omega)
  linarith only [lo,disc,a,b]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
lemma afterStep (D n F p C d : ℤ)
    (nn : 3 ≤ n) (lo : n^2 < D) (hi : D < (n+1)^2)
    (fp : 0 < F) (bound : F ≤ n+p) (pp : p ≤ n)
    (disc : p^2+F*C=D) (dp : 0<d) (floor : F*d ≤ n+p)
    (next : n+p < F*(d+1)) :
    n-(C+2*p*d-F*d^2) < F*d-p := by
  obtain ⟨_,_,pos,cap,eq⟩ :=
    Myrtle.reducedStep D n F p C d nn lo hi fp bound pp disc dp floor next
  refine lower _ _ _ _ _ lo pos cap ?_ eq
  have h := mul_le_mul_of_nonneg_left (show 1 ≤ d by omega) fp.le
  rw [mul_one] at h
  omega

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
lemma target (n F p m : ℤ) (mp : 0 < m) (gap : n-F < p) (top : p ≤ n) :
    (F=m ∧ m ∣ p) ↔ (F=m ∧ p=m*(n/m)) := by
  constructor
  · rintro ⟨me,k,ke⟩
    subst m
    subst p
    have r := Int.emod_nonneg n (ne_of_gt mp)
    have h := Int.emod_lt_of_pos n mp
    have e := Int.emod_add_mul_ediv n F
    have hk : k = n/F := by
      by_contra ne
      rcases lt_or_gt_of_ne ne with a | b
      · have d := mul_le_mul_of_nonneg_left (show k+1 ≤ n/F by omega) mp.le
        rw [mul_add,mul_one] at d
        omega
      · have d := mul_le_mul_of_nonneg_left (show n/F+1 ≤ k by omega) mp.le
        rw [mul_add,mul_one] at d
        omega
    exact ⟨rfl,congrArg (F*·) hk⟩
  · rintro ⟨e,h⟩
    exact ⟨e,n/m,h⟩

variable {α : Type} (step : α → α) (digit : α → ℕ)

-- First column of the product of digit matrices, front digit on the left.
def col : ℕ → α → ℕ × ℕ
  | 0, _ => (1,0)
  | j+1, z =>
    let w := col j (step z)
    (digit z * w.1 + w.2, w.1)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
lemma more (pos : ∀ z, 1 ≤ digit z) (n : ℕ) (z : α) :
    (col step digit n (step z)).1 ≤ (col step digit (n+1) z).1 := by
  rw [col]
  dsimp only
  exact le_trans (Nat.le_mul_of_pos_left _ (pos z)) (Nat.le_add_right _ _)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
lemma suffix (pos : ∀ z, 1 ≤ digit z) (i j : ℕ) (z : α) :
    (col step digit j (step^[i] z)).1 ≤ (col step digit (i+j) z).1 := by
  induction i generalizing z with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply, Nat.succ_add]
    exact (ih (step z)).trans (more step digit pos (i+j) z)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
lemma growth (pos : ∀ z, 1 ≤ digit z) (k : ℕ) (z : α) :
    2^k ≤ (col step digit (2*k) z).1 := by
  induction k generalizing z with
  | zero => simp [col]
  | succ k ih =>
    rw [pow_succ, Nat.mul_succ 2 k]
    have h := ih (step (step z))
    have p := more step digit pos (2*k) (step z)
    have b := Nat.le_mul_of_pos_left (col step digit (2*k+1) (step z)).1 (pos z)
    rw [col]
    dsimp only
    have e : (col step digit (2*k+1) (step z)).2 =
        (col step digit (2*k) (step (step z))).1 := by rw [col]
    omega

-- A bounded table at the target, independent of how many digits preceded the hit.
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem clear (pos : ∀ z, 1 ≤ digit z) (z goal : α) (N bits : ℕ)
    (cut : (col step digit N z).1 < 2^bits)
    (tab : ∀ j, j < 2*bits → (col step digit j goal).1 ≤ (col step digit N z).1 →
      step^[j] goal ≠ step^[N] z) :
    ∀ i, i ≤ N → step^[i] z ≠ goal := by
  intro i hi he
  let j := N-i
  have ij : i+j=N := by unfold j; omega
  have small := suffix step digit pos i j z
  rw [he,ij] at small
  have short : j < 2*bits := by
    by_contra! h
    have h₁ := growth step digit pos bits (step^[j-2*bits] goal)
    have h₂ := suffix step digit pos (j-2*bits) (2*bits) goal
    rw [Nat.sub_add_cancel h] at h₂
    exact (not_le_of_gt cut) (h₁.trans (h₂.trans small))
  apply tab j short small
  rw [← he, ← Function.iterate_add_apply, Nat.add_comm j i, ij]

end Oak

namespace Pine

structure Form where
  F : ℤ
  p : ℤ
  C : ℤ

structure Mat where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def det (U : Mat) : ℤ := U.a*U.d-U.b*U.c
def one : Mat := ⟨1,0,0,1⟩
def front (k : ℤ) (V : Mat) : Mat := ⟨k*V.a+V.c,k*V.b+V.d,V.a,V.b⟩
def peel (k : ℤ) (U : Mat) : Mat := ⟨U.c,U.d,U.a-k*U.c,U.b-k*U.d⟩
def weight (U : Mat) : ℕ := (U.a+U.b+U.c+U.d).toNat
def digit (n : ℤ) (z : Form) := (n+z.p)/z.F
def move (z : Form) (k : ℤ) : Form := ⟨z.C+2*z.p*k-z.F*k^2,z.F*k-z.p,z.F⟩
def step (n : ℤ) (z : Form) : Form := move z (digit n z)
def form (z : Form) (x y : ℤ) := z.F*x^2-2*z.p*x*y-z.C*y^2
def cross (z : Form) (U : Mat) := z.F*U.a*U.b-z.p*(U.a*U.d+U.b*U.c)-z.C*U.c*U.d

structure Base (D n : ℤ) : Prop where
  nn : 3 ≤ n
  lo : n^2 < D
  hi : D < (n+1)^2

structure Red (D n : ℤ) (z : Form) : Prop where
  fp : 0 < z.F
  cp : 0 < z.C
  gap : n-z.F < z.p
  cap : z.F ≤ n+z.p
  top : z.p ≤ n
  disc : z.p^2+z.F*z.C=D

structure Jump (z y : Form) (U : Mat) : Prop where
  aa : 0 ≤ U.a
  bb : 0 ≤ U.b
  cc : 0 ≤ U.c
  dd : 0 ≤ U.d
  unit : det U = 1 ∨ det U = -1
  left : form z U.a U.c = det U*y.F
  right : form z U.b U.d = -(det U)*y.C
  mid : cross z U = -(det U)*y.p

def path (n : ℤ) : ℕ → Form → Mat
  | 0, _ => one
  | i+1, z => front (digit n z) (path n i (step n z))

variable {D n : ℤ} {z y : Form} {U : Mat}

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
lemma digitFacts (rz : Red D n z) :
    0 < digit n z ∧ z.F*digit n z ≤ n+z.p ∧ n+z.p < z.F*(digit n z+1) := by
  have lo := Int.emod_nonneg (n+z.p) (ne_of_gt rz.fp)
  have hi := Int.emod_lt_of_pos (n+z.p) rz.fp
  rw [Int.emod_def] at lo hi
  unfold digit
  refine ⟨?_, by linarith only [lo], by linarith only [hi]⟩
  by_contra! h
  have nonpos := mul_nonpos_of_nonneg_of_nonpos rz.fp.le h
  linarith only [nonpos, hi, rz.cap]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
lemma redStep (base : Base D n) (rz : Red D n z) : Red D n (step n z) := by
  obtain ⟨dp, floor, next⟩ := digitFacts rz
  obtain ⟨_, top, fp, cap, disc⟩ :=
    Myrtle.reducedStep D n z.F z.p z.C (digit n z) base.nn base.lo base.hi
      rz.fp rz.cap rz.top rz.disc dp floor next
  have gap := Oak.afterStep D n z.F z.p z.C (digit n z) base.nn base.lo base.hi
    rz.fp rz.cap rz.top rz.disc dp floor next
  exact ⟨fp, rz.fp, gap, cap, top, disc⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
lemma columnGT (base : Base D n) (rz : Red D n z) (x v k : ℤ)
    (hx : 0 ≤ x) (hv : 0 < v) (floor : z.F*k ≤ n+z.p)
    (h : 0 < form z x v) : k*v < x := by
  apply lt_of_not_ge
  intro le
  have up : 0 ≤ n*v - (z.F*x-z.p*v) := by
    linarith only [mul_le_mul_of_nonneg_left le rz.fp.le,
      mul_le_mul_of_nonneg_right floor hv.le]
  have lo : 0 ≤ n*v + (z.F*x-z.p*v) := by
    linarith only [mul_le_mul_of_nonneg_right rz.top hv.le, mul_nonneg rz.fp.le hx]
  have norm : z.F * form z x v = (z.F*x-z.p*v)^2-D*v^2 := by
    rw [← rz.disc]
    unfold form
    ring
  have pos := mul_pos rz.fp h
  rw [norm] at pos
  linarith only [mul_nonneg up lo, mul_lt_mul_of_pos_right base.lo (pow_pos hv 2), pos]

-- Strictly opposite remainders would give a determinant of magnitude at least two.
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
lemma noSplit (k : ℤ) (j : Jump z y U) (hc : 0 < U.c) (hd : 0 < U.d)
    (h : k*U.c < U.a ∨ k*U.d < U.b) : k*U.c ≤ U.a ∧ k*U.d ≤ U.b := by
  have large (a b c d : ℤ) (cp : 0 < c) (dp : 0 < d)
      (left : k*c < a) (right : b < k*d) : 1 < a*d-b*c := by
    have l := mul_le_mul_of_nonneg_right (show 1 ≤ a-k*c by omega) dp.le
    have r := mul_le_mul_of_nonneg_right (show 1 ≤ k*d-b by omega) cp.le
    rw [one_mul] at l r
    rw [show a*d-b*c = (a-k*c)*d + (k*d-b)*c by ring]
    omega
  have unit := j.unit
  unfold det at unit
  rcases h with ha | hb
  · refine ⟨ha.le, ?_⟩
    apply le_of_not_gt
    intro hbad
    have := large U.a U.b U.c U.d hc hd ha hbad
    omega
  · refine ⟨?_, hb.le⟩
    apply le_of_not_gt
    intro hbad
    have := large U.b U.a U.d U.c hd hc hb hbad
    omega

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
lemma zeroC (rz : Red D n z) (ry : Red D n y) (j : Jump z y U)
    (c0 : U.c = 0) : U = one ∧ y = z := by
  have da : det U = U.a*U.d := by rw [det, c0, mul_zero, sub_zero]
  have du : det U = 1 := by
    have nn := mul_nonneg j.aa j.dd
    have unit := j.unit
    omega
  have ad : U.a*U.d = 1 := da.symm.trans du
  have dp : 1 ≤ U.d := by
    have dn := j.dd
    by_contra bad
    rw [show U.d = 0 by omega, mul_zero] at ad
    omega
  have ha : U.a = 1 := by
    have ub := mul_le_mul_of_nonneg_left dp j.aa
    rw [mul_one, ad] at ub
    have an := j.aa
    by_contra bad
    rw [show U.a = 0 by omega, zero_mul] at ad
    omega
  have hd : U.d = 1 := by
    rw [ha, one_mul] at ad
    exact ad
  have hf : z.F = y.F := by
    simpa [form, ha, c0, du] using j.left
  have mid : z.F*U.b-z.p = -y.p := by
    simpa [cross, ha, c0, hd, du] using j.mid
  have hb : U.b = 0 := by
    have bn := j.bb
    by_contra bad
    have lower := mul_le_mul_of_nonneg_left (show 1 ≤ U.b by omega) rz.fp.le
    rw [mul_one] at lower
    have gap := ry.gap
    have top := rz.top
    omega
  have hp : y.p = z.p := by
    rw [hb, mul_zero] at mid
    omega
  have hc : y.C = z.C := by
    have eq : -z.C = -y.C := by
      simpa [form, hb, hd, du] using j.right
    omega
  constructor
  · calc
      U = (⟨U.a,U.b,U.c,U.d⟩ : Mat) := rfl
      _ = one := by rw [ha, hb, c0, hd]; rfl
  · calc
      y = (⟨y.F,y.p,y.C⟩ : Form) := rfl
      _ = z := by rw [← hf, hp, hc]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
lemma zeroD (base : Base D n) (rz : Red D n z) (ry : Red D n y)
    (j : Jump z y U) (d0 : U.d = 0) :
    U = front (digit n z) one ∧ y = step n z := by
  have bc : U.b * U.c = 1 := by
    have unit := j.unit
    unfold det at unit
    rw [d0, mul_zero] at unit
    have := mul_nonneg j.bb j.cc
    omega
  have bp : 1 ≤ U.b := by
    have := j.bb
    by_contra h
    rw [show U.b = 0 by omega, zero_mul] at bc
    omega
  have cp : 1 ≤ U.c := by
    have := j.cc
    by_contra h
    rw [show U.c = 0 by omega, mul_zero] at bc
    omega
  have b1 : U.b = 1 := by
    linarith only [bp, bc, mul_le_mul_of_nonneg_left cp j.bb]
  have c1 : U.c = 1 := by simpa [b1] using bc
  have dt : det U = -1 := by simp [det, b1, c1, d0]
  have right : z.F = y.C := by simpa [form, dt, b1, d0] using j.right
  have mid : z.F*U.a-z.p = y.p := by simpa [cross, dt, b1, c1, d0] using j.mid
  have left : z.F*U.a^2-2*z.p*U.a-z.C = -y.F := by
    simpa [form, dt, c1] using j.left
  have gap : n-y.p < y.C := by
    have bound := mul_le_mul_of_nonneg_left ry.cap (sub_nonneg.mpr ry.top)
    by_contra! h
    have low := mul_le_mul_of_nonneg_right h ry.fp.le
    linarith only [low, bound, ry.disc, base.lo]
  have digitEq : digit n z = U.a := by
    obtain ⟨_,lower,upper⟩ := digitFacts rz
    by_contra bad
    rcases lt_or_gt_of_ne bad with l | g
    · have h := mul_le_mul_of_nonneg_left (show digit n z + 1 ≤ U.a by omega) rz.fp.le
      linarith only [h,upper,mid,ry.top]
    · have h := mul_le_mul_of_nonneg_left (show U.a + 1 ≤ digit n z by omega) rz.fp.le
      linarith only [h,lower,mid,gap,right]
  constructor
  · rw [digitEq]
    calc
      U = (⟨U.a, 1, 1, 0⟩ : Mat) := by
        change Mat.mk U.a U.b U.c U.d = _
        rw [b1, c1, d0]
      _ = front U.a one := by simp [front, one]
  · have yf : y.F = z.C+2*z.p*U.a-z.F*U.a^2 := by linarith only [left]
    unfold step move
    rw [digitEq]
    change Form.mk y.F y.p y.C = _
    rw [yf, ← mid, ← right]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
lemma peelJump (k : ℤ) (j : Jump z y U) (l : k*U.c ≤ U.a) (r : k*U.d ≤ U.b) :
    Jump (move z k) y (peel k U) := by
  have flip : det (peel k U) = -(det U) := by
    simp only [det, peel]
    ring
  refine ⟨j.cc, j.dd, sub_nonneg.mpr l, sub_nonneg.mpr r, ?_, ?_, ?_, ?_⟩
  · rw [flip]
    rcases j.unit with e | e <;> rw [e] <;> decide
  · calc
      _ = -(form z U.a U.c) := by
        simp only [form, move, peel]
        ring
      _ = _ := by rw [j.left, flip]; ring
  · calc
      _ = -(form z U.b U.d) := by
        simp only [form, move, peel]
        ring
      _ = _ := by rw [j.right, flip]; ring
  · calc
      _ = -(cross z U) := by
        simp only [cross, move, peel]
        ring
      _ = _ := by rw [j.mid, flip]; ring

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
lemma peelWeight (k : ℤ) (j : Jump z y U) (pos : 0 < k)
    (hc : 0 < U.c) (hd : 0 < U.d) : weight (peel k U) < weight U := by
  have ha := j.aa
  have hb := j.bb
  have pc := mul_pos pos hc
  have pd := mul_pos pos hd
  simp only [weight, peel]
  omega

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
lemma detPath (n : ℤ) (i : ℕ) (z : Form) :
    det (path n i z) = (-1 : ℤ)^i := by
  induction i generalizing z with
  | zero => simp [path, one, det]
  | succ i ih =>
    rw [path, pow_succ, ← ih (step n z)]
    simp only [det, front]
    ring

def advance (n : ℤ) : ℕ → Form → ℤ → ℤ → ℤ × ℤ
  | 0, _, r, t => (r, t)
  | i+1, z, r, t => advance n i (step n z) (r * digit n z + t) r

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
lemma denomPath (n : ℤ) (i : ℕ) (z : Form) (r t : ℤ) :
    advance n i z r t =
      (r*(path n i z).a+t*(path n i z).c,
       r*(path n i z).b+t*(path n i z).d) := by
  induction i generalizing z r t with
  | zero => simp [advance, path, one]
  | succ i ih =>
    rw [advance, path, ih]
    apply Prod.ext <;> simp only [front] <;> ring

-- A nonempty block has a positive lower-left entry.
def pass (D n : ℤ) (z y : Form) (U : Mat) : Bool :=
  decide (
    (0 < z.F ∧ 0 < z.C ∧ n - z.F < z.p ∧ z.F ≤ n + z.p ∧
      z.p ≤ n ∧ z.p ^ 2 + z.F * z.C = D) ∧
    (0 < y.F ∧ 0 < y.C ∧ n - y.F < y.p ∧ y.F ≤ n + y.p ∧
      y.p ≤ n ∧ y.p ^ 2 + y.F * y.C = D) ∧
    0 ≤ U.a ∧ 0 ≤ U.b ∧ 0 < U.c ∧ 0 ≤ U.d ∧
    (det U = 1 ∨ det U = -1) ∧
    form z U.a U.c = det U * y.F ∧
    form z U.b U.d = -(det U) * y.C ∧
    cross z U = -(det U) * y.p)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
lemma passSound (h : pass D n z y U = true) :
    Red D n z ∧ Red D n y ∧ Jump z y U := by
  unfold pass at h
  obtain ⟨⟨zf, zc, zg, zh, zt, zd⟩, ⟨yf, yc, yg, yh, yt, yd⟩,
    ha, hb, hc, hd, hu, hl, hr, hm⟩ := of_decide_eq_true h
  exact ⟨⟨zf, zc, zg, zh, zt, zd⟩, ⟨yf, yc, yg, yh, yt, yd⟩,
    ⟨ha, hb, le_of_lt hc, hd, hu, hl, hr, hm⟩⟩

end Pine

namespace Pine
variable {D n : ℤ} {z y : Form} {U : Mat}

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
lemma attach (k : ℤ) (U : Mat) : front k (peel k U) = U := by
  simp [front, peel]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
lemma cutColumns (base : Base D n) (rz : Red D n z) (ry : Red D n y)
    (j : Jump z y U) (hc : 0 < U.c) (hd : 0 < U.d) :
    digit n z*U.c ≤ U.a ∧ digit n z*U.d ≤ U.b := by
  apply noSplit _ j hc hd
  have floor := (digitFacts rz).2.1
  rcases j.unit with eq | eq
  · left
    apply columnGT base rz _ _ _ j.aa hc floor
    rw [j.left, eq, one_mul]
    exact ry.fp
  · right
    apply columnGT base rz _ _ _ j.bb hd floor
    rw [j.right, eq, neg_neg, one_mul]
    exact ry.cp

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem decompose (base : Base D n) (rz : Red D n z) (ry : Red D n y)
    (j : Jump z y U) :
    ∃ i : ℕ, y = (step n)^[i] z ∧ U = path n i z := by
  suffices aux : ∀ N : ℕ, ∀ (x : Form) (V : Mat), weight V < N → Red D n x →
      Jump x y V → ∃ i : ℕ, y = (step n)^[i] x ∧ V = path n i x from
    aux (weight U+1) z U (Nat.lt_succ_self _) rz j
  intro N
  induction N with
  | zero =>
    intro x V bound
    omega
  | succ N ih =>
    intro x V bound rx h
    by_cases c0 : V.c = 0
    · obtain ⟨eq,target⟩ := zeroC rx ry h c0
      exact ⟨0,target,eq⟩
    by_cases d0 : V.d = 0
    · obtain ⟨eq,target⟩ := zeroD base rx ry h d0
      exact ⟨1,target,eq⟩
    have hc : 0 < V.c := lt_of_le_of_ne h.cc (Ne.symm c0)
    have hd : 0 < V.d := lt_of_le_of_ne h.dd (Ne.symm d0)
    obtain ⟨l,r⟩ := cutColumns base rx ry h hc hd
    have small := peelWeight _ h (digitFacts rx).1 hc hd
    obtain ⟨i,fin,vu⟩ := ih (step n x) (peel (digit n x) V) (by omega)
      (redStep base rx) (peelJump _ h l r)
    refine ⟨i+1, ?_, ?_⟩
    · rw [Function.iterate_succ_apply, ← fin]
    · rw [path, ← vu, attach]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem jumpFacts (base : Base D n) (rz : Red D n z) (ry : Red D n y)
    (j : Jump z y U) :
    ∃ i : ℕ, y = (step n)^[i] z ∧ U = path n i z ∧ det U = (-1:ℤ)^i ∧
      ∀ r t : ℤ, advance n i z r t = (r*U.a+t*U.c,r*U.b+t*U.d) := by
  obtain ⟨i,eq,rfl⟩ := decompose base rz ry j
  exact ⟨i,eq,rfl,detPath n i z,denomPath n i z⟩

end Pine

namespace Pine
variable {D n : ℤ} {z y : Form} {U : Mat}

def natDigit (n : ℤ) (z : Form) := max 1 (digit n z).toNat

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
lemma asInt (rz : Red D n z) : (natDigit n z : ℤ) = digit n z := by
  have pos := (digitFacts rz).1
  unfold natDigit
  rw [max_eq_right (by omega : 1 ≤ (digit n z).toNat)]
  omega

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
lemma firstCol (base : Base D n) (i : ℕ) (rz : Red D n z) :
    ((Oak.col (step n) (natDigit n) i z).1 : ℤ) = (path n i z).a ∧
    ((Oak.col (step n) (natDigit n) i z).2 : ℤ) = (path n i z).c := by
  induction i generalizing z with
  | zero => simp [Oak.col,path,one]
  | succ i ih =>
    obtain ⟨a,c⟩ := ih (redStep base rz)
    rw [Oak.col, path]
    simp only [front, Nat.cast_add, Nat.cast_mul, asInt rz, a, c, and_self]

def book (n : ℤ) : ℕ → Form → List ℤ
  | 0, _ => []
  | i+1, z => z.F :: book n i (step n z)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
lemma inBook (n : ℤ) (z : Form) (i j : ℕ) (le : j < i) :
    ((step n)^[j] z).F ∈ book n i z := by
  induction i generalizing j z with
  | zero => omega
  | succ i ih =>
    rw [book]
    cases j with
    | zero => exact List.mem_cons_self ..
    | succ j =>
      rw [Function.iterate_succ_apply]
      exact List.mem_cons.mpr (Or.inr (ih (step n z) j (by omega)))

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem clearForm (base : Base D n) (rz : Red D n z) (tgt : Form)
    (i bits : ℕ) (cut : (path n i z).a < (2:ℤ)^bits)
    (off : ((step n)^[i] z).F ∉ book n (2*bits) tgt) :
    ∀ j, j ≤ i → (step n)^[j] z ≠ tgt := by
  have natCut : (Oak.col (step n) (natDigit n) i z).1 < 2^bits := by
    rw [← (firstCol base i rz).1] at cut
    exact_mod_cast cut
  refine Oak.clear (step n) (natDigit n) (fun _ => le_max_left _ _) z tgt i bits natCut ?_
  intro j hj _ eq
  apply off
  rw [← eq]
  exact inBook n tgt _ j hj

def goal (D n m : ℤ) : Form :=
  let p := m*(n/m)
  ⟨m,p,(D-p^2)/m⟩

def lift (z : Form) (r t e : ℤ) : Larch.State :=
  ⟨z.F,z.p,z.C,r,t,e⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
lemma validOfAway (m s r t e : ℤ) (mp : 0 < m)
    (sg : s = 1 ∨ s = -1) (es : e = 1 ∨ e = -1)
    (rz : Red D n z) (away : z ≠ goal D n m) :
    Larch.valid D n m s (lift z r t e) := by
  obtain ⟨pos,lo,hi⟩ := digitFacts rz
  refine ⟨rz.fp,rz.top,rz.disc,pos,lo,hi,?_⟩
  change e*z.F = s*m → z.p % m ≠ 0
  intro hit rem
  have eqF : z.F = m := by
    have fp := rz.fp
    rcases es with rfl | rfl <;> rcases sg with rfl | rfl <;>
      simp only [neg_mul,one_mul] at hit <;> omega
  have div : m ∣ z.p := by
    refine ⟨z.p/m,?_⟩
    simpa [rem] using (Int.emod_add_mul_ediv z.p m).symm
  have eqp := ((Oak.target n z.F z.p m mp rz.gap rz.top).mp ⟨eqF,div⟩).2
  have eqC : z.C = (D-(m*(n/m))^2)/m := by
    rw [← eqp,← rz.disc,add_sub_cancel_left,eqF,Int.mul_ediv_cancel_left _ mp.ne']
  apply away
  calc
    z = ⟨z.F,z.p,z.C⟩ := rfl
    _ = goal D n m := by
      change (⟨z.F,z.p,z.C⟩ : Form) = ⟨m,m*(n/m),(D-(m*(n/m))^2)/m⟩
      rw [eqF,eqp,eqC]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
lemma extendScan (base : Base D n) (m s W : ℤ) (mp : 0 < m) (sg : s=1 ∨ s= -1)
    (i : ℕ) (rz : Red D n z)
    (away : ∀ j, j ≤ i → (step n)^[j] z ≠ goal D n m) (r t : ℤ)
    (tail : ∃ K : ℕ, ∀ e : ℤ, e=1 ∨ e= -1 →
      Larch.scan D n m s W
        (lift ((step n)^[i] z) (advance n i z r t).1 (advance n i z r t).2 e) K = true) :
    ∃ K : ℕ, ∀ e : ℤ, e=1 ∨ e= -1 →
      Larch.scan D n m s W (lift z r t e) K = true := by
  induction i generalizing z r t with
  | zero => exact tail
  | succ i ih =>
    have nextAway : ∀ j, j ≤ i → (step n)^[j] (step n z) ≠ goal D n m := by
      intro j hj
      simpa only [Function.iterate_succ_apply] using away (j+1) (Nat.succ_le_succ hj)
    rw [Function.iterate_succ_apply, advance] at tail
    obtain ⟨K, rest⟩ := ih (z := step n z) (r := r*digit n z+t) (t := r)
      (redStep base rz) nextAway tail
    refine ⟨K+1, ?_⟩
    intro e es
    have val := validOfAway m s r t e mp sg es rz (away 0 (Nat.zero_le _))
    rw [Larch.scan, Bool.and_eq_true]
    exact ⟨decide_eq_true val, rest (-e) (by omega)⟩

end Pine

namespace Pine
variable {D n : ℤ} {z : Form}

def run (D n W : ℤ) (bits : ℕ) (xs : List ℤ) :
    List (Form × Mat) → Form → ℤ → ℤ → Bool
  | [], _, r, _ => decide (W < r)
  | (y,U) :: tail, z, r, t =>
    pass D n z y U && (decide (U.a < (2:ℤ)^bits) &&
    (decide (y.F ∉ xs) && run D n W bits xs tail y (r*U.a+t*U.c) (r*U.b+t*U.d)))

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem runSound (base : Base D n) (m s W : ℤ) (mp : 0 < m) (sg : s=1 ∨ s= -1)
    (bits : ℕ) (jumps : List (Form × Mat)) (r t : ℤ)
    (ok : run D n W bits (book n (2*bits) (goal D n m)) jumps z r t = true) :
    ∃ K : ℕ, ∀ e : ℤ, e=1 ∨ e= -1 →
      Larch.scan D n m s W (lift z r t e) K = true := by
  induction jumps generalizing z r t with
  | nil => exact ⟨0,fun _ _ => ok⟩
  | cons pair tail ih =>
    obtain ⟨y,U⟩ := pair
    rw [run, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at ok
    obtain ⟨check,small,miss,next⟩ := ok
    obtain ⟨rz,ry,h⟩ := passSound check
    obtain ⟨i,eq,mat,_,growth⟩ := jumpFacts base rz ry h
    have cap := of_decide_eq_true small
    have off := of_decide_eq_true miss
    rw [mat] at cap
    rw [eq] at off
    have safe := clearForm base rz (goal D n m) i bits cap off
    apply extendScan base m s W mp sg i rz safe r t
    rw [← eq, growth]
    exact ih (z:=y) _ _ next

def initial (D n : ℤ) : Form :=
  let v := Larch.advance n (Larch.start D)
  ⟨v.a,v.p,v.c⟩

def good (D n m s W : ℤ) (bits : ℕ) (jumps : List (Form × Mat)) :=
  decide (Larch.valid D n m s (Larch.start D)) &&
  run D n W bits (book n (2*bits) (goal D n m)) jumps (initial D n) 1 0

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem goodSound (base : Base D n) (m s W : ℤ) (mp : 0 < m) (sg : s=1 ∨ s= -1)
    (bits : ℕ) (jumps : List (Form × Mat))
    (ok : good D n m s W bits jumps = true) :
    ∃ K : ℕ, Larch.scan D n m s W (Larch.start D) K = true := by
  rw [good, Bool.and_eq_true] at ok
  obtain ⟨K,h⟩ := runSound base m s W mp sg bits jumps 1 0 ok.2
  have eq : Larch.advance n (Larch.start D) = lift (initial D n) 1 0 (-1) := by
    simp [initial,lift,Larch.advance,Larch.start]
  refine ⟨K+1, ?_⟩
  rw [Larch.scan,Bool.and_eq_true,eq]
  exact ⟨ok.1,h (-1) (Or.inr rfl)⟩

end Pine

namespace Pine

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem smallLeft (a b n W Z bits : ℕ) (js : List (Form × Mat))
    (low : 3 ≤ a) (gap : a < b)
    (odd : a%2=1) (odd' : b%2=1) (mn : a ≤ n)
    (lo : n^2 < a*b) (hi : a*b < (n+1)^2)
    (cut : Z < b*(W+1)^2+1)
    (test : good ↑(a*b:ℕ) n a (-1) W bits js = true)
    (u v : ℕ) (up : 0 < u) (vp : 0 < v) (height : b*v^2+1 ≤ Z) :
    a*u^2+2 ≠ b*v^2 := by
  intro hit
  have eq : (a:ℤ)*(u:ℤ)^2+2=(b:ℤ)*(v:ℤ)^2 := by exact_mod_cast hit
  have hc : b*v^2+1 ≤ Z := by exact height
  have hw : (b:ℤ)*(v:ℤ)^2+1 ≤ (Z:ℤ) := by exact_mod_cast hc
  have lower : (n:ℤ)^2 < ((a*b:ℕ):ℤ) := by exact_mod_cast lo
  have upper : ((a*b:ℕ):ℤ) < (n+1:ℤ)^2 := by exact_mod_cast hi
  have wc : (Z:ℤ)<(b:ℤ)*(W+1:ℤ)^2+1 := by exact_mod_cast cut
  have base : Base ((a*b:ℕ):ℤ) n := ⟨by omega,lower,upper⟩
  obtain ⟨N,ax⟩ := goodSound base a (-1) W (by omega) (by decide) bits js test
  rw [Nat.cast_mul] at ax lower upper
  exact Larch.exclude a b (-1) n W Z N (by omega) (by omega) (by omega)
    (by omega) (by decide) (by omega) lower upper (by omega) (by rw [show (2:ℤ)+(-1)=1 by decide]; exact wc) ax
    u v (by omega) (by omega) (by rw [show (2:ℤ)+(-1)=1 by decide]; exact hw) (by linarith only [eq])

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem smallRight (a b n W Z bits : ℕ) (js : List (Form × Mat))
    (low : 3 ≤ b) (gap : b < a)
    (odd : b%2=1) (odd' : a%2=1) (mn : b ≤ n)
    (lo : n^2 < b*a) (hi : b*a < (n+1)^2)
    (cut : Z < a*(W+1)^2+3)
    (test : good ↑(b*a:ℕ) n b (1) W bits js = true)
    (u v : ℕ) (up : 0 < u) (vp : 0 < v) (height : b*v^2+1 ≤ Z) :
    a*u^2+2 ≠ b*v^2 := by
  intro hit
  have eq : (a:ℤ)*(u:ℤ)^2+2=(b:ℤ)*(v:ℤ)^2 := by exact_mod_cast hit
  have hc : a*u^2+3 ≤ Z := by rw [← hit, Nat.add_assoc] at height; exact height
  have hw : (a:ℤ)*(u:ℤ)^2+3 ≤ (Z:ℤ) := by exact_mod_cast hc
  have lower : (n:ℤ)^2 < ((b*a:ℕ):ℤ) := by exact_mod_cast lo
  have upper : ((b*a:ℕ):ℤ) < (n+1:ℤ)^2 := by exact_mod_cast hi
  have wc : (Z:ℤ)<(a:ℤ)*(W+1:ℤ)^2+3 := by exact_mod_cast cut
  have base : Base ((b*a:ℕ):ℤ) n := ⟨by omega,lower,upper⟩
  obtain ⟨N,ax⟩ := goodSound base b (1) W (by omega) (by decide) bits js test
  rw [Nat.cast_mul] at ax lower upper
  exact Larch.exclude b a (1) n W Z N (by omega) (by omega) (by omega)
    (by omega) (by decide) (by omega) lower upper (by omega) (by rw [show (2:ℤ)+(1)=3 by decide]; exact wc) ax
    v u (by omega) (by omega) (by rw [show (2:ℤ)+(1)=3 by decide]; exact hw) (by linarith only [eq])

end Pine

namespace HazelLite

structure Form where
  F : Int
  p : Int
  C : Int

structure Mat where
  a : Int
  b : Int
  c : Int
  d : Int

def det (U : Mat) : Int := U.a*U.d-U.b*U.c
def one : Mat := ⟨1,0,0,1⟩
def front (k : Int) (V : Mat) : Mat := ⟨k*V.a+V.c,k*V.b+V.d,V.a,V.b⟩
def peel (k : Int) (U : Mat) : Mat := ⟨U.c,U.d,U.a-k*U.c,U.b-k*U.d⟩
def weight (U : Mat) : Nat := (U.a+U.b+U.c+U.d).toNat
def digit (n : Int) (z : Form) := (n+z.p)/z.F
def move (z : Form) (k : Int) : Form := ⟨z.C+2*z.p*k-z.F*k^2,z.F*k-z.p,z.F⟩
def step (n : Int) (z : Form) : Form := move z (digit n z)
def form (z : Form) (x y : Int) := z.F*x^2-2*z.p*x*y-z.C*y^2
def cross (z : Form) (U : Mat) := z.F*U.a*U.b-z.p*(U.a*U.d+U.b*U.c)-z.C*U.c*U.d


def pass (D n : Int) (z y : Form) (U : Mat) : Bool :=
  decide (
    (0 < z.F ∧ 0 < z.C ∧ n - z.F < z.p ∧ z.F ≤ n + z.p ∧
      z.p ≤ n ∧ z.p ^ 2 + z.F * z.C = D) ∧
    (0 < y.F ∧ 0 < y.C ∧ n - y.F < y.p ∧ y.F ≤ n + y.p ∧
      y.p ≤ n ∧ y.p ^ 2 + y.F * y.C = D) ∧
    0 ≤ U.a ∧ 0 ≤ U.b ∧ 0 < U.c ∧ 0 ≤ U.d ∧
    (det U = 1 ∨ det U = -1) ∧
    form z U.a U.c = det U * y.F ∧
    form z U.b U.d = -(det U) * y.C ∧
    cross z U = -(det U) * y.p)



structure Mask where
  p : Nat
  q : Nat
  u : Nat
  v : Nat

def mark (h : Mask) (x : Int) : Bool :=
  h.u.testBit (x.toNat % h.p) != h.v.testBit (x.toNat % h.q)

def watch (n : Int) (h : Mask) : Nat → Form → Bool
  | 0, _ => true
  | i+1, z => mark h z.F && watch n h i (step n z)

def goal (D n m : Int) : Form :=
  let p := m*(n/m)
  ⟨m,p,(D-p^2)/m⟩

def initial (D n : Int) : Form :=
  let v := Larch.advance n (Larch.start D)
  ⟨v.a,v.p,v.c⟩

structure Block where
  y : Form
  U : Mat
  gain : Nat

def scan (D n : Int) (bits : Nat) (h : Mask) : Form → List Block → Bool
  | _, [] => true
  | z, b::bs =>
    pass D n z b.y b.U && (decide (b.U.a < (2:Int)^bits) &&
    ((!mark h b.y.F) && (decide ((2:Int)^b.gain ≤ b.U.a) && scan D n bits h b.y bs)))

def total : List Block → Nat
  | [] => 0
  | b::bs => b.gain + total bs

def checked (a b n L bits : Nat) (h : Mask) (bs : List Block) : Bool :=
  let D : Int := ↑(a*b : Nat)
  let m : Int := ↑(min a b)
  let s : Int := if a<b then -1 else 1
  decide (a%8=5 ∧ b%8=7 ∧ L%2=0 ∧ min a b ≤ n ∧ n^2 < a*b ∧ a*b < (n+1)^2) &&
   (decide (Larch.valid D n m s (Larch.start D)) &&
   (watch n h (2*bits) (goal D n m) &&
   (scan D n bits h (initial D n) bs && decide (L/2 < total bs))))

end HazelLite

namespace HazelLite
def watchTo (n : Int) (h : Mask) (stop : Form) : Nat → Form → Bool
  | 0, z => (z.F == stop.F) && ((z.p == stop.p) && (z.C == stop.C))
  | i+1, z => mark h z.F && watchTo n h stop i (step n z)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem watchAppend (n : Int) (h : Mask) (a b : Nat) (z stop : Form)
    (front : watchTo n h stop a z = true)
    (back : watch n h b stop = true) :
    watch n h (a+b) z = true := by
  induction a generalizing z with
  | zero =>
    rw [watchTo, Bool.and_eq_true] at front
    rw [Bool.and_eq_true] at front
    have tail := front.2
    have hf : z.F = stop.F := beq_iff_eq.mp front.1
    have hp : z.p = stop.p := beq_iff_eq.mp tail.1
    have hc : z.C = stop.C := beq_iff_eq.mp tail.2
    have same : z = stop := by
      calc
        z = (⟨z.F,z.p,z.C⟩ : Form) := rfl
        _ = stop := by rw [hf,hp,hc] <;> rfl
    rw [Nat.zero_add,same]
    exact back
  | succ a ih =>
    rw [watchTo, Bool.and_eq_true] at front
    rw [Nat.succ_add, watch, Bool.and_eq_true]
    exact ⟨front.1, ih (step n z) front.2⟩

def endpoint : Form → List Block → Form
  | z, [] => z
  | _, b::bs => endpoint b.y bs

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem scanAppend (D n : Int) (bits : Nat) (h : Mask) (z m : Form) (bs cs : List Block)
    (front : scan D n bits h z bs = true) (next : endpoint z bs = m)
    (back : scan D n bits h m cs = true) :
    scan D n bits h z (bs ++ cs) = true := by
  induction bs generalizing z with
  | nil =>
    change z = m at next
    subst z
    exact back
  | cons b tail ih =>
    rw [scan, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at front
    rw [List.cons_append, scan, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨front.1,front.2.1,front.2.2.1,front.2.2.2.1,ih b.y front.2.2.2.2 next⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem assemble (a b n L bits : Nat) (h : Mask) (bs : List Block)
    (head : decide (a%8=5 ∧ b%8=7 ∧ L%2=0 ∧ min a b ≤ n ∧ n^2 < a*b ∧ a*b < (n+1)^2) = true)
    (base : decide (Larch.valid ↑(a*b:Nat) n ↑(min a b) (if a<b then (-1:Int) else 1)
      (Larch.start ↑(a*b:Nat))) = true)
    (book : watch n h (2*bits) (goal ↑(a*b:Nat) n ↑(min a b)) = true)
    (go : scan ↑(a*b:Nat) n bits h (initial ↑(a*b:Nat) n) bs = true)
    (finish : decide (L/2 < total bs) = true) :
    checked a b n L bits h bs = true := by
  unfold checked
  simp only [Bool.and_eq_true]
  exact ⟨head,base,book,go,finish⟩

end HazelLite

namespace Hazel

structure Block where
  y : Pine.Form
  U : Pine.Mat
  gain : ℕ

def view (z : HazelLite.Form) : Pine.Form := ⟨z.F,z.p,z.C⟩
def liftMat (u : HazelLite.Mat) : Pine.Mat := ⟨u.a,u.b,u.c,u.d⟩
def convertBlock (b : HazelLite.Block) : Block := ⟨view b.y,liftMat b.U,b.gain⟩

def safeBlocks (D n : ℤ) (bits : ℕ) (xs : List ℤ) (z : Pine.Form)
    (bs : List Block) : Prop :=
  match bs with
  | [] => True
  | b :: tail =>
    Pine.pass D n z b.y b.U = true ∧ b.U.a < (2:ℤ)^bits ∧ b.y.F ∉ xs ∧
      (2:ℤ)^b.gain ≤ b.U.a ∧ safeBlocks D n bits xs b.y tail

def totalGain : List Block → ℕ
  | [] => 0
  | b :: tail => b.gain + totalGain tail

-- A suffix multiplies the first coordinate by at least its certified power.
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
lemma runWithGain (D n W : ℤ) (bits : ℕ) (xs : List ℤ) (z : Pine.Form)
    (bs : List Block) (r t : ℤ) (ok : safeBlocks D n bits xs z bs)
    (rn : 0 ≤ r) (tn : 0 ≤ t) (large : W < r * (2:ℤ)^totalGain bs) :
    Pine.run D n W bits xs (bs.map (fun b => (b.y,b.U))) z r t = true := by
  induction bs generalizing z r t with
  | nil =>
    rw [totalGain, pow_zero, mul_one] at large
    exact decide_eq_true large
  | cons b tail ih =>
    rw [safeBlocks] at ok
    obtain ⟨check,small,miss,gain,rest⟩ := ok
    have jump := (Pine.passSound check).2.2
    rw [List.map_cons, Pine.run, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨check, decide_eq_true small, decide_eq_true miss, ?_⟩
    refine ih (z := b.y) (r := r*b.U.a+t*b.U.c) (t := r*b.U.b+t*b.U.d) rest ?_ ?_ ?_
    · exact add_nonneg (mul_nonneg rn jump.aa) (mul_nonneg tn jump.cc)
    · exact add_nonneg (mul_nonneg rn jump.bb) (mul_nonneg tn jump.dd)
    · rw [totalGain, pow_add, ← mul_assoc] at large
      have step : r*(2:ℤ)^b.gain ≤ r*b.U.a+t*b.U.c :=
        (mul_le_mul_of_nonneg_left gain rn).trans (le_add_of_nonneg_right (mul_nonneg tn jump.cc))
      exact lt_of_lt_of_le large
        (mul_le_mul_of_nonneg_right step (pow_nonneg (by decide : (0:ℤ) ≤ 2) _))

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem runFrom (D n : ℤ) (bits : ℕ) (xs : List ℤ) (z : Pine.Form) (bs : List Block)
    (Wexp : ℕ) (ok : safeBlocks D n bits xs z bs) (large : Wexp < totalGain bs) :
    Pine.run D n ((2:ℤ)^Wexp) bits xs (bs.map (fun b => (b.y,b.U))) z 1 0 = true := by
  refine runWithGain D n _ bits xs z bs 1 0 ok (by decide) (by decide) ?_
  rw [one_mul]
  exact pow_lt_pow_right₀ (by decide : (1:ℤ) < 2) large


set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem ban (a b n L bits : ℕ) (js : List (Pine.Form × Pine.Mat))
    (am : a%8=5) (bm : b%8=7) (even : L%2=0) (mn : min a b ≤ n)
    (lo : n^2 < a*b) (hi : a*b < (n+1)^2)
    (test : Pine.good ↑(a*b:ℕ) n (min a b) (if a<b then (-1:ℤ) else 1)
      ↑(2^(L/2):ℕ) bits js = true)
    (u v : ℕ) (up : 0<u) (vp : 0<v) (height : b*v^2+1 ≤ 2^L) :
    a*u^2+2 ≠ b*v^2 := by
  let W : ℕ := 2^(L/2)
  have cut (m : ℕ) (pos : 0 < m) : 2^L ≤ m*(W+1)^2 := by
    calc
      2^L = W^2 := by
        unfold W
        rw [← pow_mul, show L/2*2 = L by omega]
      _ ≤ (W+1)^2 := Nat.pow_le_pow_left (Nat.le_succ W) 2
      _ ≤ m*(W+1)^2 := by
        simpa only [one_mul] using Nat.mul_le_mul_right ((W+1)^2) (show 1 ≤ m by omega)
  by_cases lt : a < b
  · rw [min_eq_left lt.le] at mn
    rw [if_pos lt] at test
    first
    | rw [min_eq_left lt.le] at test
    | rw [min_eq_left (show (a:ℤ) ≤ b by omega)] at test
    exact Pine.smallLeft a b n W (2^L) bits js (by omega) lt (by omega) (by omega)
      mn lo hi (Nat.lt_succ_of_le (cut b (by omega))) test u v up vp height
  · have gt : b < a := by omega
    rw [min_eq_right gt.le] at mn
    rw [if_neg lt] at test
    first
    | rw [min_eq_right gt.le] at test
    | rw [min_eq_right (show (b:ℤ) ≤ a by omega)] at test
    rw [Nat.mul_comm a b] at lo hi test
    have hc := cut a (by omega)
    exact Pine.smallRight a b n W (2^L) bits js (by omega) gt (by omega) (by omega)
      mn lo hi (by omega) test u v up vp height


set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem watchSound (n : ℤ) (h : HazelLite.Mask) (count : ℕ) (z : HazelLite.Form)
    (ok : HazelLite.watch n h count z = true) :
    (Pine.book n count (view z)).all (HazelLite.mark h) = true := by
  induction count generalizing z with
  | zero => rfl
  | succ i ih =>
    rw [HazelLite.watch, Bool.and_eq_true] at ok
    change (HazelLite.mark h z.F &&
      (Pine.book n i (view (HazelLite.step n z))).all (HazelLite.mark h)) = true
    rw [Bool.and_eq_true]
    exact ⟨ok.1, ih (HazelLite.step n z) ok.2⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem totalEq (bs : List HazelLite.Block) :
    totalGain (bs.map convertBlock) = HazelLite.total bs := by
  induction bs with
  | nil => rfl
  | cons b tail ih =>
    rw [List.map_cons, totalGain, HazelLite.total, ih]
    rfl

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem scanSound (D n : ℤ) (bits : ℕ) (h : HazelLite.Mask)
    (xs : List ℤ) (marked : xs.all (HazelLite.mark h) = true)
    (z : HazelLite.Form) (bs : List HazelLite.Block)
    (ok : HazelLite.scan D n bits h z bs = true) :
    safeBlocks D n bits xs (view z) (bs.map convertBlock) := by
  induction bs generalizing z with
  | nil => exact True.intro
  | cons b tail ih =>
    rw [HazelLite.scan, Bool.and_eq_true, Bool.and_eq_true,
      Bool.and_eq_true, Bool.and_eq_true] at ok
    obtain ⟨valid,small,miss,gain,next⟩ := ok
    rw [List.map_cons,safeBlocks]
    refine ⟨valid,of_decide_eq_true small,?_,of_decide_eq_true gain,ih b.y next⟩
    intro mem
    have present := List.all_eq_true.mp marked b.y.F mem
    simp [present] at miss

def Excluded (a b L : ℕ) : Prop :=
  ∀ u v : ℕ, 0 < u → 0 < v → b*v^2+1 ≤ 2^L → a*u^2+2 ≠ b*v^2

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem sound (a b n L bits : ℕ) (h : HazelLite.Mask) (bs : List HazelLite.Block)
    (ok : HazelLite.checked a b n L bits h bs = true) : Excluded a b L := by
  unfold HazelLite.checked at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨arith,start,book,steps,high⟩ := ok
  obtain ⟨am,bm,even,mn,lo,hi⟩ := of_decide_eq_true arith
  let D : ℤ := ↑(a*b : ℕ)
  let m : ℤ := ↑(min a b)
  have memo := watchSound n h (2*bits) (HazelLite.goal D n m) book
  have certified := scanSound D n bits h _ memo (HazelLite.initial D n) bs steps
  have lower : L/2 < totalGain (bs.map convertBlock) := by
    rw [totalEq]
    exact of_decide_eq_true high
  have proof := runFrom D n bits _ _ _ (L/2) certified lower
  refine ban a b n L bits ((bs.map convertBlock).map (fun b => (b.y,b.U))) am bm even mn lo hi ?_
  have cm : min (a:ℤ) b = ↑(min a b : ℕ) := by omega
  rw [Pine.good, Bool.and_eq_true, Nat.cast_pow, Nat.cast_ofNat, cm]
  exact ⟨start,proof⟩

end Hazel

namespace HazelLite.Frame

structure Basis where
  D : Int
  p : Int
  q : Int
  u : Int
  v : Int
  base : Nat
  large : Nat

def expand (b : Basis) : Form → Nat → Nat → List Block
  | _, 0, _ => []
  | z, k+1, w =>
    let x := Int.ofNat (w % b.base) - Int.ofNat (b.base / 2)
    let w := w / b.base
    let y := Int.ofNat (w % b.base) - Int.ofNat (b.base / 2)
    let w := w / b.base
    let f := Int.ofNat (w % b.large)
    let w := w / b.large
    let r := Int.ofNat (w % b.large)
    let w := w / b.large
    let g := w % 4096
    let a := x*b.q + y*b.v
    let t := x*b.p + y*b.u
    let e := (t-z.p*a) / z.C
    let h := (z.F*a-(z.p+r)*e) / f
    let nextForm : Form := ⟨f,r,(b.D-r*r)/f⟩
    ⟨nextForm,⟨a,(t-r*a)/f,e,h⟩,g⟩ :: expand b nextForm k (w / 4096)

def base103 : Basis := ⟨1913166484978172215176327924165214145115,0xa6064f6c8223cd3fbaa6d298a25765af878ad9166fc5442a35de2489fe595636ce05985079122d32f595cee64b53e26bdc98a59b9859d91d6c86e3536f45c7af1ab34db50b67998f7f1ab29a06cdfa50a6fd763af2b30ac5a325947e84ebb4343c3c0c4685ff8d5103b9bd041df25252a9d0092554946ebd2b355a8f4f36b84af6de5922d,0x4604dd4567bdfa5ef2464a7e551e893f5df9083ef1765ba8700031baa4ccfd85899dc77f2c9f8e7d4497a2927b7be66e6293470279c406782767178dcf4a604c7f594abaf51f132e488e53f145b2fc46dbad4cbcbd23f5e21e00da81dc2240be782687d9b875b44e3487f8891e7c82cece61b931b5ff3b35202e35128,0x815736e9c96ec7dea20b6e26fd8410ad9da4ab341d85aabb3c2c03ce4dff2843f1c434cf04271606359bdf168c4c5efef95c265e1fc43f5d927ebcca5e2587a49151d38c7c049d8eb03eaa9a9e94896d1b7f7192e6e478d472804715b44325d0ecc33bc2e4aa9aa9de1c52f36d9d898b7690ef0db39859e0397bfce1e485f8dc29071ce,0x368c46e143d9db6d00a1f23561cd56067c2a0cc57c16abdafa7e311748230c2bc0c78a11d1d52f808a249489f148e47b1b6bae6c9dd8b283207e91d7dac25d1a3abdaa0d4e61aac765bf0ead15b3b7005996ac60e19d26463d548b3412838f054e5c4d3e63c8f48c727991e9be40498345a49408aa1e95c5f86aa95,137438953472,147573952589676412928⟩
def code103 : Mask := ⟨4101,4123,0x5e479a24c49106451a43c73d92416cd121ea023b4c4055250b60a88046648381e204924fc285aff18ac01f5080be422950c8102cd92aca279438096838a2d4d0b295581d691e444543881847d04c8016cddc0840840689400ef0c3e9a5230ab791934e8240a10400c414142c5c5d3425c80166344f8a590a17888c24813080ba22a031d080057c473369640627a674ce000f8122d141009e30140a01a4488400da8894125d250599bc94dc823f157218853630303d591f1c160a46580c1fbb4782890602046886c9045cc793034000911939b2164003292de0045b0c6ba37079412634c602c3f4800588db0902f80251201e500a6826d60112a6930102824c14050023d47582a18d48d844ecc81bb41914a74418110b4d248228221222898e671228440300e267c9a4f0724080428ca6cb518080ac26d4148061d2608082da8848b780200e45a4a28020108ccee44a5c100a9580002531e1202480a4f0a261c5301912ce01a2c3827213740cd80ed6c285800a61002570430e3022f508050b022455cf8e1004a0215c905821aa580450108740adac006044889320e4097f009613b15984d6892c160a8c11c02d32acc9100908917c61446f04c4388c12ce678aea46694538b2a9c82148088d722191a0c11961ac00412847e5043ac903b88029d98b3ea8b20630c0210801067454f4e400489f207055e320881a096444f11278b,0x100000000080000000000000000000008000000004000000000000100000000000000080000000000000000002000000000000001000800000000000000000000010000000000000000000000000000000000000000000800000000000000800000000020000000000000000000000000008000000000000000000000000000000000000000000000000000000000008000000800000001008008000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000010000002000800000000000000000000080000000000000000000000000010010000000000000000000000000000000008040000000020000000000000040100010000000000000400800000001000080002000000000000000000000000000000000008010000000000000000004000000300000400000000000000000000000000400000000000000040000000000000000000000002000000000080000000800000024000000000000000000004000000002000010000000000088000000000000000000000000000000000c0040000000000000000000000020000100000000002000000000000000000000020000000204000000000000000000000800000000000000000000002000000000000100⟩
def part103_0 : List Block := expand base103 ⟨20036207022009819745,43739758629628630075,2⟩ 21 0x3fe47683a3794a8f69505757d87f0340053b71b3914107012b8df233fe400f3b87727a99c6a21d8c406e5ac092a647801b6ad0125a271d3ff2335a2b67004c5974b805235c49845ce954201319fb03da3a8943ff3baa2b83ec46fc0983d608b4d5c5dc177e1d533236f023813f5a3fe47e14f7c1e13c9be04074177bcec42695cc0341f53101ab59e393fe3a279c920a41b684c2a7523d7500e0fee6770e45469017a6cc4d3ff3bf0008f32c23e67432042c9f8fbed86c5c4ff00d0f03a36584c3fb485c30d1adc4509a80c1e6b5103d645c2f43afe779cffba308513ff47bbd3b8c6349fcde0afde10f0dcd7c5e9fa08dfd9d02aef3b183fd475aaebc987c6f2721dd6b002a99b5a4467ea3cfaf30084908703fe4357fdd3a690ed4dc2b0fca37632581225456fb76710132d788f3f94b7113c1b1d6302c201bcf3ca8534ac569f70fa68b100120ddce3fd4bcadbe21f5bce74e048bedaebdc5534e62fe1aeebb00629e0953fd4003421edb5223cba24c224e3f3c466a96e50b7e4ed006e9c2f93ff10240d596dfd9737677b7c56f6a07458fb2691c87ed021277aa43fd41b13b45c5bcdbc1218ce6385e0a9efa04ee351b23b01040de023fc4282e3a43ac004aee1531620e750649c0933c263a1900a535b663fe43f0a65a1be9c7f32253c99e4319d932a67701735e70189e4fda3ff391bacce401504a6030db98c069392c565fb01c64cd02f31d4e73f74bdc9b4f454e264c8006dd123a01cf5e1e26990064afff40256f3fe4aac6b51bb29bd7a611dae63684891218e014f3b0af00f186d65
def data103 : List Block := part103_0
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done103 : checked 504067897603413 3795453934032117047279855 43739758629628630075 41984 1024 code103 data103 = true := by
  decide +kernel

def base105 : Basis := ⟨3214519894342749042822248915291803875600675,0xb91216aa83e68542709dce4229690fa343e0a48010e8496bff8270411c7b47a490781ca244d14526b6158fac426da0ae9c1e283cf712438d110a11128d34c0c7a47307f704bc17d4a5ed2aae235efcd1a4031197ec892a51eb7b3a04bce306d515d5de9640dd084634d55fca874902f353103999b3f6b02ab8f81153aafea85c4422b63697,0x1e775d25858418f66c8f2e1912aa76eca2160b60f3b9ab6a7c2146e64f6afc1d3f9412b21a10ccc0daac89e0c42da784e8d4e1a0fdbd80ceb3d86b2a5e619554cc4c6c5e1884edf8b59683ced447cd7f12959959374617bd0b57d5e1696e714bf807c9673c7de79983506cfa0b907498f33feedde0787ed8d67716deb,0x95a7d460828c1ab500b1efe7a80382dc6daa68cce38a51b54541da98495fc2e93433c3165eeb5592f3bc10afdb3824e87b2117facbb6f3e07b08497ca3e886517f439c6132aebf9d0e45203838441e4f94fd3c5345ef071f0f74a6ea47f59855709329274106903387d9c501bdbdea4502b00ebb73b5213e117355a5a0b41a7607f7102bf,0x18a2e12bdc7b13598e12ded754b751c4c03ed2ef19b5ac44f9d4b945ecc05469dd7cc303f7cd27be661e8a87da86028dd7a6fb5f59c245a6ea8eaecc1a44adff0535f1a9fc9ddf1fa6bbe52681f2ab5dd753bee2c03d711b0d834de3cc5831f5c371f85089477809970b83e07707eac0f42b6ed2677046c2459abb1a,2199023255552,4722366482869645213696⟩
def code105 : Mask := ⟨4101,4123,0x191c859909a4c7f1b65547563f4f9bcc91cda079001c9424488740402281821888e760b10b388e010e64f58d8445f32589c058cef1233aae30322130013c8aac00537803c3300aac4ac8d0d04228b22d9e42490462ca9492996e30419c9107820a89a90ea1a2a56ee08827224c7062b1cd42c15820caa2450401ed982010863db7808a06594c34f920968b991103a087036b8c1fc972827010ab4112d1779e0d2c6a7bf296d064b40865a2089030a7700c50a29220ec0205a2ea51602a1310a08350d0a0164df644900a004352061a9564209903793d05341813052e56027181bf7a3d10932422536835b807e42222092a004d1ab4a828258010acc4169778e69d418998016307210f0be083e8d9b016be5404d512c280c42d4409840024080080b7720c4d1a3f0ab1839c8b0349906bcd625a899d1646d42a00155229c2442e0bb08504de1d06d34144532640c4ca03994083c12e3723e9262450ca1078934ab4a3ce2533cb2c20d24d00198be7288cac143b2a8728b30008e0412da0520094c0c8b8abe838dd58008346829b21a811022d0a25c4e92020ca0c4428843859942eb6a4faf6b621a5cc024a1014004d8fa91e00800e884e08815cc93048692cd30092205295d05c071838189026bf4c682d525364000d74460421c0591c7fa8264b38d24810083994080595651ac9aa708a128308e26f4d935ce05c00346dc22104,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000100000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000800000000000000000⟩
def part105_0 : List Block := expand base105 ⟨2104380892502527202037,1792908222509660153301,2⟩ 21 0xff95922dc1302afd43a4c6d456853a7c283dc65a481cbf4a9027ec43c6b3ff46a0c46db450f0c61b4ab8d4bd74014f586baf3d54cdc93eef4203514ff8a70d0d4897225d8d3cf46bb97ee18640ca3fe271df56c6f40566fe3c3ff4e08d2dbf8b17213b11497bf7be071c4b0da6eb4824eb34087faeac64ff53644e10d66547d14e86f5ec9a44f10e44296af051a16eafbb232a6be3ff4370e65455522f8b9f437b03c6c4c821b646b4866d1ee33ec85aeec40ff17e093878d67474240c09c3f43d5a441450760047cee97b000becc23e3fc612f3cc0dc1c7a5ff003397ed849c065a68181808ba969bffa41585fcff979b57dbd65bb89aedcbd5b864aa672d6dff8563fedc3fd0ae562e63a3ff5c67cf946857de4f8f078fd9c7244c0ea4b3771745da44c04bc4d8958ffcb9af0ce161ef53a888e00ed54d2786b220f6dc80cb2de4fab2c271453ff38fbc9634b727ee4e13bf3cb07d7601cf32939b6d97a9441e182fe90cffd7b55abbd163726468c097bebfc3d1e7dbd1e025f3b8c87006cef4f213fc5e7cf44ddb9b09c1640be698fc96f2aa05b755f07f83ed41128136d54ffd4832afe04902be4084d1d87421f1817817b656e5320c96fe2653b8f53fd5e596f46734ef46dc809cee29d9ce1749bf592ee4dc1c43f8c9076c9cffd75dfd44192e3e37adc227bfe10f4938399e622c85e84baff8cbae3b93fe5569ff74b282c4a7c40cdb001cb40902d4cd8620cf17fbbfe2acf7018ffd17e9f113b39b53a966628298229c2d361c1bc07be8ad64f5289baab33fd43f2c5cee81eaeed5e2265f05ca492fea86dc0216ecc01be69655e038ffd0433f6bd26a59e3894dee8af342341669dfa001e29eaed004fa0a26c
def data105 : List Block := part105_0
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done105 : checked 504067897603413 6377156549000957063766221975 1792908222509660153302 41984 1024 code105 data105 = true := by
  decide +kernel

def base92 : Basis := ⟨672477884739793380242069745884359802626644675,0xb572b260f4e6daa05f46e23b347b32c9b534d43185b88b694499244c90bc30d29ef1f58993165eebf7ef8710717683f59d68ae12a051ecf4f6e827e67fb15b6d4358ba00ce35dabda980ecc032fcb28a4d94948083c85ca166a7b533f182c45bc40dbad47ab790e0d7b53e95caf4dada62f8fa52be8f00bed95d7915577e5c762d45f0548b,0x210ae18c1d8b3d8662080554189f24ae0eee5a55db5233c43597792b985896104adec35d343e12d23ed52477ab6013452680e5c0c5ebde402a3fbc55c2f289ad4286a3e244f41b81db7322af79b3f05d444fd5a57c9f0063d78c81ebd3c1585146b8f155b4cde73df5896944b3f3d71f3b398c3575334d25e0aee8a1,0x21af057077d7ef35cfa43af3ad79d72d872ce87c2015151df17aa9568d38d7af2d4f7111a624ab0cc132753cb6fce36e6d32971e4e221fde48f59c90a190a70149fe7efe022de872be482bacde216ba33f10d5963594b0c94e89a82e59254d46f5ed6436a9ae82e4819da8c43bd41a3c56f804735d13d638aa5fd5a10dba7db59204473cd1,0x6224a7ec65bbb63626cae522ccdca8fe10e8afc65f1b47d5d11a334fd786fd368cfa716ffa558f87146f02d34ea1102377ea92663cf4fd8c054b6bc7424f4973d515130c4cb759b6f0883e9ab8072e03b9760ba099583f12d4e5a3e70e52404a51fab67635f90b23cc103648e2e0afd39fce02cf7e17518acd31a96,2199023255552,75557863725914323419136⟩
def code92 : Mask := ⟨4101,4123,0xd4c291489d8d2c11b269a72d5085a6a09ed02280d34108a802010d209d6ba03304419738df811740185250101c2ca09405629064f40840b2402d2e00a824c0619ad590a0482322a42405984f7e154ca79ac53e182520d60169da606004482007329d481142033808371597800e18512144dff2a50c41b3696a630340a242ab16ca94fa41a8f4650c922d9573902590bd0182902894988f000c36c484450e52657dd26da6881889023d24b85c1ade0773054320214dea31d99dd508e380439002080b448d45a861928333d8fdc335884a44e8ad2120ce52c834284f04b5b8d1868ca01da0d82c270935f5012346941230a252ea009eb225469649e868a96fca65170244264a69fc5a0d13cc5e1c0b989788b0c200c0808d638813ccd303edd7dcc0c25a0d54a103d388d212b02502428015a4643a204630ab6e800e2eb98d0a55993cbd854c26db25605218981240e40b45013625000269442b5702da1747c4882119091051a83750e98502a486044559fb05aa44c8b7898796b30c50f4aa22418562f1649c58615651198fb0046e08629182ae680423b638291eeb204a013f4440940974214530a1b4cba043c53121034d160101ec0294a41814822034a56b20285015be1e6349b07ba00a303e022044163aa28e842b469887032731bd0a23044118996d241026218361b650a9afc400b183d08dc1d14092022d94898350009a,0x4000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000081040000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000800000000000000000000000000⟩
def part92_0 : List Block := expand base92 ⟨34440899747320914862237,25932178557533367798851,2⟩ 21 0xff950e26a956c9cc8ae9981e3623a004fe48c5eadff23c14e7b038d83388d3ff4de68eefd1925a6dbca7807dd94680ab3709111cf655c0a0cafdd13be08fe95e8234c3ea9ca4e3288013b8a6ba1238cb757e0b6ecb817eff2e2b2ad53fe43a7bfde6d451a5824641b14204a37cd197d5fcc54ef4f2bb9c76a8dc78ffcda36196113776605e1cda60554cf537d387448ebd70fafad1e6eafed4c3fa56e49deb9331d6b5643013dbd1d228fd3a92ddacf97919d7bbdc1e46610ff8b0ad81c232ceda57c54d3576b4ffd50c564a5ad86e05041cef210c5edf3ff1712eac0add28fc63096548411df10963a49d6ec810f55fb375bed7bfc4ffce00e96a82e99ff96f648a8c12e2d8238541f39e6800003d506ce5330d63ff56ce3cd367d7edcc297085b3fd650330f315bf7af866e677c2278581b64fed58baabc6fcf68bf10700913cf4105c89a75c1625d6cfe02afcc970f92a3ff5487d2701105a3f22011531177c7b4b8386ec6737ec3e7334248539ab04ffc9c6cea38e4912317ce17c9fd278771af2569edc6683519630bb3efb72d3fc559ed7c6f1b96810913100f4f1bf26513dffe64b29370faf451d08d5f00fed59e5ac729fd759bed8c0fef058c7488307ad2d6b55929acf0e0c915cb93ff265a2c0c98d96fc6b4179a71988d392b4059664132380cad47ade4f032cffc84dee9246c9a8d1cd052f96fe0a862ec4ed8ca9369783c1cf93d68d33b3fe41148858d0bc0442506324fd67cb3b46262c4f41d973c67c465c8a19814ff53818334438d080b4cdc6435ce3e03ad385f056a3db59e7d4f22115bf373ff31c08414816b0dac0ab6e4c5be5c36be158275f804ce81a036854ec784cffd4220ef5dcd2ceb7caf41fac2bf2c31f7e0df1606d7fec051048bad6e7d
def data92 : List Block := part92_0
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done92 : checked 504067897603413 1334101790526800829997950209975 25932178557533367798852 41984 1024 code92 data92 = true := by
  decide +kernel

def base1058 : Basis := ⟨1175653568189273988168445346003876203591515,0x9b59d90b4c5c925b5a6246616b655e1252565b7d60e49e18e48d77f633d8c02f846593b6fc11e1d79bd98c152e863640bd116aac2f3400f0282d92ba958ae94987aa31be02bcfd18fb6ccf4841b114a7cfd603f0bdb08a6fb0fbbf6edadffd539b048a799fc7b8d157cca0811017ce6f9e9e880c126339ac050b9c9773c14e0c6bec68233,0x2a49a63434adcfd70b438a61f67207389b239394a514e5c0ae79c834a0907f95a9fe78828b9b70469cf29a88433befb6005c2f67c953ea5fd1768965f0e2b60231d11534be57c41a44a34e9f82e1c560b3349f6b73170c2f12328ecf58772a7bcf02051961e15571af90c48f9c2598b1ca56a7fa24955e6b75bf83c0,0x561e3ddda3f66beb916c2d95df193e169b30a36b8d7b45823eb8d62b642fed34d003d64711d15f98f442159442ec8f042d5e74e6f139bf0fa3c8c7c76761a2f369c5145711dfc6167fc43c916205da4c5f0e8d3381258ec441d3aaaa8a5fae0f548f2095014ea9df0eb02c02d5c60cfe5d085519ffd67cc3c0dd0e8e675d1a15703200795,0x177126c4215512d50b0d4c8a0f350d9fe8e3e24e2a6e739e9745c568397c126d4b85851f851ae76a1db731369cfad63e47d2a41380ab5f23a11a5ef623dd4daee0bbd4cbb0220da5bbe0861e88a11838536bef7eae8e6761351b5dcd190dc806ede67a4697367d1c9b66031d7a49b443ab7dd33d8ac1e67bb57acd45,137438953472,2361183241434822606848⟩
def code1058 : Mask := ⟨4101,4123,0x303f3faf01204e7d8f82f624745d074406046124919244088580447c4a8566e44824e3e070b60a28ab7aa2b328a05165200c3814146400a18db54c51e81a2234e890c631a5b4946cb020c75a1d88c67c011c8c08be16c412e87b125b03b3c824ce004905770022024f64fd143d1c55970761b4103285990c9b28c0600021a1cc0120a81e220284b3c68708ca0ebad6004a2c6ebedb79bcbca08a86d35202d574ab9b031936854b62110054448d54015a4ed04220c4626c381a2c1a0ac614470412362598d82ee6022020491887d22a60008dbc00098e230a985c2cb24a81081aa98cd4c83c1d55c601009208900658816e19c0f47a6f10495cc3ac58694c4c71cb9512d43faae61510b707c2d39aca0615005808a4467907a0904488040bd544ba069924cb1a00403c28830a13618822e2e0171f059ca965a01b6401444841a7b4e4528474bd4e8b8599b946e5a2dbcc9fee1c00f4fd580377c1d97e72e28cc94f41a69977868c07025b6d13412f84916673cba0844973a002596051183f8e27839870148a0a75248d86005192d1853291a936290b54a13183d8004a4849df7e0b26022800824dc482ce8c6cd5aa1160820894ba80140208268dbb1490501001a270b5d80da610552a884a22182c82169011426dc8e80e800570026f8495933e22af071e08641b685813860746892621408d125763903a400082cc384003a9935,0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000008200000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def part1058_0 : List Block := expand base1058 ⟨906690027344075393593,1084275596049857606573,2⟩ 21 0x3ff740240c28c622f34b812826d43dc025746167226da1f535034b5693fc70c859f80d29c2101c15c3a88aa7d053bebefdd091c8ac10bde5fc3fe5f8ba3859054ae6b7a3d5db71296a42014260c75e1843234bd59793fe6ca326a8d2b633e7cc65796fd0140b4f7716e22d6ace6e4e28f8d43fe5ec22df287aea7d7f65208bae934b51831aeb889c8850ed7f6806b3fe5a1532a69f8a3d3b0e6b87839f40d5e8cfbadf4eede86e948b805a3ff0ecb9a2dd83c9b24b0e6dfec7437918a8d6e4e1411e794577afedb3ff6f738469874624801279364944ef1153aa09dd4ebe7194913e48e23fd635c7e03462f6d136249c8f5e73047f2d9df94b15fe82a479f961c3fe65ebc2e9506672fc3e232986c4197940abb69bc120b36f44692fe93fd72755bf0e3e2ce680c076e0d655f96791e8e09ff4d9f30e0caac233fe710645a058bd24bed630d54e38df8b1237ea41aadbcff0635ff8ae3fe70a4d509da63ea5f6444059adc8394fc12c65fa5d25e10836b54f33fe6ad1ac4e1a3f344a605f98fa23430bb8006ce4654d42b6c5fd9f683fe42c7a45453c56272c6667075f5ecac24929c581c999378dc660b173ff51793b93b296e5a9a248c97d0d43cfc40b8a5b65195b546f4618323ff6a8d3b875a78efa9de51fd2fc22a53b1c01e165c331ab33b95e52d3ff4694dcd9c4aa4d5de51eafa7cfed2ebb920f02015c89b167dd34db3ff2d4ad39ed49b7868c50e3ed8e02bfd0bacf57e5e20ce76342441623ff2c2dc9e9b3126b4fcf0ba6beb77bc38725c5e6376186b5550937c73fa751887c65b37c6c7ea035cd9ffe36438d0ba01fdc84010119487c2
def data1058 : List Block := part1058_0
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done1058 : checked 504067897603413 2332331762802015305054812655 1084275596049857606573 41984 1024 code1058 data1058 = true := by
  decide +kernel

def base1049 : Basis := ⟨742300937024905719674350020733432892211978075,0xb23ae4a3d39cf9f2cd05aa22949dfedb018e5d96064184daa97cffa90a2130ed7b480a1accba8563e6bbbbe34818783713ba1e039c53d329e0a6b648b643a1c2b18155ac289c7a7a9eff15ded2e8dcfaf6da926dbdb1ae5bb02f828a8a24c81c675444bff70786d095fbdaf1cb485fc356b0a0aa4a43fc8b6135e01a1e6867939c59d6dca9,0x1ee46f817cece82a945d6f53aec5059ff5c43de41b3b87d2c7d5df61ae3f59b0d6dffafb91d89b6342a162239146c72c5a6afea53f0db148f3574da1b7691ade2ab28f46ce89b151df31f4d2504c4f45aa7a591487d0fdeed9d6346d8231e3c283dab94c60dcaec200cafcfed96ee62b2cca9b4124add4d63233c745,0x66226118fbbdd66cc7e2729cf2e02cefbb972c4b1c7b53f80a1dd97d124ac2ee2bf7b60ce67d28c28b0e64b950ccb8bf721f75e5a173c1b1c261d078223b8164b03396be6e47b5f7cfe1b79f6d03fbfc5abe40e1700a202163e2f709ca132d58d9bf258a8db20bd6b34508d1ef97d134390ded634961d750eaf39a00d55e2fa7202d0d8ca,0x11b3e8dcfc381d55b9c4efcf597e574ffe67a0474506ff5b372a07fa1b151c3721db7b297d720a5fb2118593d4671195dfb67500fb272d0d705d528c45c6360e7445b67f32baba6995c7867dd57f061d2b69e1ff9615ef6c5b285c19022bd9b7f2ea57e621fb0bc3fdb5299e78a80b154096094b710345106163dbb,2199023255552,75557863725914323419136⟩
def code1049 : Mask := ⟨4101,4123,0x959f2c581421dcaec49e901ed12a654300747c6ce4a0db44898f3ce51979863a45c31a044b19773d14c924128415994d00e8201135a72499298a41120af8e51a1b6a35602a067782248301b39461068c0c2215e006af0c948314385b9309c0fe138afca4b008578a8d1f780892093d20b16c66a830224f099086496a40410343005e90a542802ccd4400958610294c980080042e5850b8daada7cb42a049f106a12ccc8ee4c209d248ca500b5545d8029806013380c62330480ad14b4ab2b2200e584080102d4288fec4042f100a0b1c012052cc0280510a60f239033da04e42e899116efe4d733491e6258fc3908b28e05a6027b6a53a5168469360260703017b8957c228c733cd5430b89d9501042b6100615ef71ca113e6ec8ca0d642f08e90494db207323b0c703b04ccac194e245a2334f0140ec6058c422a0b9a84f28808b09ae48e34651a3c74a7413ff706e0240021012b149c9d05158a3c632040d0a6edd3bf972084d9388df362a09860785452f16437686a048b370b405229b25494835844de67e70fe683914e4a04868c6c9f92a2c6902b0624c95352c30305b005d0d7006f2285815266a4a0e820588936846154922280536f01b2410f0580908b049441e834112812621b78b8452422133250c5149d807d43a0005084285840000b401853605185067fb460c68d484d021391c4c1129ba00e22a05c882b0cb8a,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000⟩
def part1049_0 : List Block := expand base1049 ⟨24221843542426374201853,27245200256648981358287,2⟩ 21 0xff554b3fb21f915cca3fe4456d80f681c47cd019885d9baa43d07d871abac3ff2b19303774f201f8d253140d087b4f6cff180f8d3cf26e51c120d962f5cff96cf06d2720cdbff53a419a4368185de0a239ea1b93f6d90502a7affadb3fe3ee17c2aa6279e5da7540fa6acd26bcf67919ad11604da3f3f7ad983570ff8afc11d667b071a19104f813ec67c684218e64e08dc6adc670383e6ad8c3ff5bb84c27857186bd89e388dac905fd8c64cdfbb010a2e645c06467828b0ffd07c477c8be81342f3acadcc18950c710f1f8a943fcc9b89507ae3e1d3b3fe44c0b2a5c53db2c9cd522888a4ebea040942e6338f6416fb423366dc864ff552dc7dcfc327edb5a941f565ac8cb9ba7843a95332d69a410431d524473fa5b836c4be54195f02a9010a623691287fee51e7182f9a655404e3dc117cfed66981336e52a24fe404208d49b76f73164382b8b209306bcf9515791d83fb5c33670817349496c69002ef89069057e1674f8004eac832c0200294c4cff96c0cfbc1f5c08a7ae5ca522266f9d91f1b6e3b2bd1b3de50fd773616073fe51a09105df130863b120fc6a901b01a4f73b2192ad8af9bdc05cbd96048ffd46b88a3586547a44f886475b7ff85a51809735cba2e4b37f07270110bf3fe3792c093f7adb873b7c41ca1d506b4eb4e4f77b994b987d9bfcee62f564ff965a42ca41c9ca16ab441f7d5ae3198a1f2bb8a1c337281b5036e2aef463fd56d17c65a00cd63b8890dcaee49b2afbd9f5875e712ea2a840ef93e2dc4ff96650ea7d8a729bf126c1a3058c9688dcc61c05dda1770c5504725230773ff53f5ada621068ffdcad0b8d08ec23f7ea23e1f8511950083c142283582cffd5ceda3f20ec1e1a25f45732cffbbde5afa434a04f26b6fad05859870d0
def data1049 : List Block := part1049_0
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done1049 : checked 504067897603413 1472620931731954962002223841775 27245200256648981358287 41984 1024 code1049 data1049 = true := by
  decide +kernel

def base912 : Basis := ⟨42009341283419059204137281823436687275,0x1024d283675feec15823936337dc6d2fb1c771f61b2efe35a26a1f03fe90aa6384592ad0f2c77f8839526c7cc43f70d011b8a6eece51837f2feeb20edf3dae48d23d73ca289938f22b89b848c45786882845fcfe0e83f1043856493db8428d1f4accba193eef4f5c1de9513946a95d9bd8435de836d083b2f1d5b766d0db613be6253514c9,0x2df25598b01780349477b14209a421d2feb02f6d363405d15a296956bd7eef3e5480e4df571918b70495c6edc0924d51dabbfc2aa40aeab0b58510c8e962d64d537866f865ebe588b3de1d39e21555866774eda22d336366f1335c3e409e23dde8a126af29c8d52dd71f49d7ee333a458ff68b5683f7e69ce6cf2f6455,0x3639a95a4bc5b7137836939b472197b16977eeca1e12e43b42c68c159e0363bdf1a063b5f3d52ced4f30068c52be6990e9e9e5639411d83cfe2b4b0f52f395d9d1c4a670a9d8d7bc125f9abba5684beca8147b285e754d5809b6bbe47ac41858fcd091c317a894be358d93df6610dc7cad81ebed98d17114bcec912281a03198106fe1ac,0x9a544a5a2529219206dd1772ecf1b6f79aa4277394d2da9505a678459d8a5e8e2540239ebf72fee4a04424c677be24f7ecf505354a2d904fd41dd2a03e089e97803f626ab15f49bcb31bb7217f72c28854553b5bb0bb83b2421425baa83942c96ba39e69c2beed76a4e7e20b380332c9444c5e9d0eeaa0bb86b181c3,274877906944,18446744073709551616⟩
def code912 : Mask := ⟨4101,4123,0x1201863282c1002d500401a01c80c4a02a943028b4046420b5316ef2077012a283b2808860918391188099482004baba080d090d002450048f1004e8b2e380c12092ca03a41212821760191b000a001032647146c0545b61590452148ac1d0a11ac22081e0b00808724050a3990a8382284043b001c0d44eac8ea2815046125080c1248f912c84770a215f45aa8043b1c000420a4f34400394167930d537888827ea4e8c38b08093b21de321482a9da40048078600905508235a44d0141d4130c81f003a1594d300ee8c653979e332c5201038825430801313829d1210169e30040522c1844ce21d700c166046a741420b2619437443e80038d321846e54900a017618203c20c40302b0055c030046d0db492a61c2650081018d0123ef2b15903dd6ab880812989559022514fa103030e313a0f1ba4a1868c4b80fc42052aa04d2a13176007391162085150591191785063340d60afe0a19874802052080b60c137c2054130805004443836d201c40a8a8368102281800199445510a9a4800804d08a1400a32138a8e8a0a2252070d00040154340ad270280c4318bc8931044864414163a200220801b3a3e034b708368c21620210c4542083208144aa15901a6d0f46324084485217c84752091a024901162dcc625532a2e02787b28746ecc8f88c014829803904110c3c109a47902350868c6c08001006400022c9a912e20020,0x20001000000200000000000000000000000000000188000080000000008080000000008000000000000000001000000000000000000000000000000000000000020010001000000100004200010001000020000000000010000000000000000000000000000000044000000080000000100000000000000000000000000000001000000000408000000800080000000000000000000100002040000040200000000000000010000400100000000004120000000000440000000000000010000000000000000004000050000000000000000000000000000000004001000000080000080000000000000000000040000000000004000800000008000008000000000000000802008100000000000000080000000000000150000000000000000000000000400000000000000000000000001000000000000040000000808100000200000000000400020000020000000000800000000101000000000000045000008000200800100100000100001000001200000000400100040000000002001010000100000000000000000000005000a400000000000300000000080000008000000000000000000000800000000010100000008c000000000000002084000040000000100000000100800000000000000000000001000000000100000800000008002000000400000000002040000000000000000040000000000100⟩
def part912_0 : List Block := expand base912 ⟨11183772308062047237,6481461354001816401,2⟩ 40 0x3fd596ad8155406f89200ef6617f9527ad381948ceab5fffde6de93fe5553ae5f82962e990902d1c9d8b8963e8397d4d221fff1e7f493ff5025d4e436985e082be3b7da6f77178380d85d311600249254f3fe59af8936b5b8306e132ac624914d899987b611b68dffbe1d89e3ff51d7be492ad017ce20c9ff79017ef5a766564aeea6018bc18a93fe445bf3ce638f010a1e6e0f6937d2d1b75a43a3b05a0217a2e8f3ff411d5bed51c90263268d2b0e81a0d2d7789f1897ce00aab4d163ff4895a07e0529da7748a8d31b840b72da98126bc6c9feee361313fb5953ab6a161af2f6026a4ea9537fd13d8f84d94445ff3327c5e3ff2b4828b8605805755e101843496fe49a908489c729ff77d1f003fe53af0b8980ad936719d23d1d9f72c5255c46d401060209d3f333fe57ef0c5b94198ab80232e06bbcb205d57f0ac4b4be002bfa5f33fb58ae3ae69e6069b005c684507b6acda9b6a1bb03b9fd25757993ff44d7a39e2abcaaed2460033c8039d90b96527af751ff0b796733fd59e695322194b5350017019f5dc49fb1801e360196000c1e6f33fe4dc1984d2bf322332d2556b9f1e3197a67a5043f2a016bab5653ff3f89f3107f7f9af84940e9057c48ccaf83a4bb3b2a002016ab13ff596a7486dca2f6a7089a3794b0dca33d79c337a7fe0083cecf53fe390616db1c22ba42311e342057c703a15036e3d10202ae679513fc53ef50e8cc73061f089bd07a4cb8aa95958afeb66dfee4f512a3fe44fc31314fdab55d4a0c8a0341efe98a9452d02b21ff187c2213ff400407fc555619337cd021d823157d46d5ed346b31fbc8ccfaf3fe57e0fa38e4cfb292028752f2609f85777cb00bcc06004670f2c3fd51596fa2d9f6ed2b0f508c0a1eef27fa855aaba209ffc3447bb3ff53747ecc5580a83e667568b095ff0271a3f6e63d0dfe736ae803fe3d58fc1167018daa32bdf29a715dc71bbefe6d2545fcd5358773fe50a25a4f5ef1a7e20ccf086b283273d18a08398ad5ff8f9bc2f3ff4996d06d81e55701365eef3e77112c12a30d3aca69fe6c6cc833f958cf17faecebafd001abe144d2860941645226767e0174f60d13ff41a85309985a375d4b556a8d2ac9e0f6a2497a4621fe7eae3473fe2b4528595ad6d6ff40a3e70b1d31cb022dae5de1b20477e0c113fe2e0ba458567a3c052c033e507321d8aa92dd4090f1ff2ec2b593fd59529af40eb09057021c375c4cbd3c0683d37cef89ffdde66f73ff4e214f2e18ec1acf169d001b8804061a709a11a09a0122394ba3f9588066d816e790bb019c52214ea1520f89aa07c741ff7f767033fe57d4c47191ca95ab111702ca22e96d915f7611ee3e01cdea6043ff52bb415f275eed7e0967de3e7849ee0586dbe73c1dffe5dc23a3fb58f32cc89bc82c330154e1fb0b77f57a6ba04ce28a01156a1473ff512fcc09c0a3b46e0978116d4f58bcdf83b79a305dfffb96f163ff5821ac258eae16850682eb4a935adc2e800fcc8dfa0043a4d0e
def part912_40 : List Block := expand base912 ⟨67384772587059923,6443199803022571666,7338714115418954653⟩ 40 0x3ff55deadd31dfc9f2f31b0479f1b3546ad64c64daf6e01aa2a0793fe55d45dc73c86c23a07c52fbfe811df797f6676eb5e002847c903fb59a736fe8e1b58e8073b905daf832eb1bdf9a8b005fcc49079c3fe4b9322f193dfd9eb12df7c337d1ef9ca77e1a2e3ea008c8ab703ff4cb547cc8fa3fafb39cbfc1e7fae9a97786b70594e009f393273ff5052a5d9798c80244cf4a73a1706788b9f7ac39555fe90c60043ff2556e359a278da8a68b13e6eaacea5713ec3fada9603c15f9903fe58583799e9e6d29801eb9a9d3916cc617fe8f85a8e002a0ed213ff5989c518980fc22b09b64b3337dac0e68560506809ffee3d43b3fe578fbd5cfa0ff2d4050b7fd7dbffd6d3762957484e009b47bcf3ff55cb003bad0d3dbc05c196f0296260c77d631b1b32006c31da13fe4939b273a989af971c8a866f721551bf5a06c78c0e02247be883ff52c42a5280addec508a795a7a9abb06a84f2c07faa00138a98f3fd57f195597da05078029edbe759cdd76d8593f1685dffc41e68b3ff490f523fa2c066f81ea03028ff6b016f8b23c8286dffafb29493fc556abddd36f1f98e0b448ba7bc26030d9bfef1ba15fe9291e213f9591c22a605eb9c8902020b20a68a66c259a7416b7a02048b2823fe3d84f34cdf47ca2b3c0a60bde85b2a53b653a8f8f5fd4de4a7b3fd4ac59161474d3bfc18b5f5fde5f9a09db7a3a51479fd26f30833fb5651c071c8a7ac2b0577a09549540d23b0d5a7545dfd738bd9f3ff1df162bef6f277d74e31abb7f3bfe27e933f33a1e9ff371728e3fe4ce01dcb67ad22cd36cb2f09b12de07bc40547ba35fc93a99e13fd568beafcc612a472049576166e1730b58c5c74b91dff66649513fd526d15c2da6ba71a0dba7a8e34027e4f774f8fb1860082016533ff58fae43d8c0e1fe20755582319893b6b8347ef66a6002b618e63ff43f427d0666d922d205a072afa856ce6884991af79ffd31588a3ff55a66b3aba3d027d0fe4ebc5c9220ab7788f133ad600a37d2753fe4b4ca48720eab9051cbdc199d8122fc2a04ff1aea1fe6df2a253ff2dc32becb4c220963b33f2a798332939a71d6fc945fe1fadf903ff2e17f8ff616466a64721bb5f49cb640b6040dd0e0601fb3ad8c3ff31bd861ca4f38c41375a78903cbb0cea6d1106d642014d760f33ff177454e206b6e7d462ce143a6e6738cf6a2d0585ee0171266e23fd51da988ce4411e061d67e78466a14d07abf2c96f0dfdc5478703ff2cae7e68204ed862497c128ba6d730cdcdadb70095fc23bdac73fe537e076f8bfe491406cebad89b46c37b81a69a27ee00078dce93fc590791e7605c29e2083f66d521d2a1b1a634049aedfe078971e3fe4c89cd6e6285b82a1373c5a657c7a9df9c849ba655fe9d0a4d83fe35f39177fa575e682c9f5abfa74a114150e4e22e66029e4ab493ff2be65e15421481303780024203559bad71fa59cf8601123012f3ff4a944a72c6255add29463956d7f611be96479c1111ff17f73ab
def part912_80 : List Block := expand base912 ⟨3580440452441392813,6187574060306439983,1039891203637572722⟩ 3 0x3ff58f3c317a78688411bc25f07acee4fd286e0e76929ffe58c0f23fe4c2065d27fea9a3b32658bcc3572a0d9aad229520dfde0c1e0a3ff52f70488b209aa830fc5761fc1468132817f881a8a0023ccd9a
def data912 : List Block := part912_0 ++ part912_40 ++ part912_80
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done912 : checked 8183855095317 5133197105048673362640575 6481461354001816402 167936 1024 code912 data912 = true := by
  decide +kernel

def base905 : Basis := ⟨10510420251142595237192968876545898674675,0x1fd42a202b69dc3ae534ff424fa45e48576f09173384e408137350fcf4c3cc509ea60f7ff4eec7df95ec5af9e6f2f5091a813becda6d7e702de1eed2f31ba24edd31e1543d461b53e1d2dbad068087dae17ea868d09f937c0a1dfb381e416561dfc5e99730d026d4198ac825fb05942a5202c9c07c3b6cafa68472dee89e6e4db4135d6c1e,0x5ba1eae4c6ad0f6f4e239c0ed047640f2c9063d361a193cf3a6c11714e5a7bb5c57010d756efe70fc557e5452408b1a9dc0cc47616bd4a8d4ecd570fc66e0284821ddc16007f2f2d7d20684730a603098bac25e47f9d3d04880ea38c0bb72f2956beab25b7f54642f0788cdafb2b493afa332d4e228cf07e036302d01,0x1c33d34c2d4b90eaafd84d9ad8f0312c790e76c1544ebbdf01125c5f71307c075ada93f2bd3830cf9e9e0bb418175062473b3e44c59a4b6acf01ee3402e7b5524e9073114de7703068144f9ab71359b9450407881cda5fbf1fd3546e6693a5e9abc464fbfd880fcc4b62453dbc72887dc9a7bbad3698b0c534d4d9c0a4473b87dd1f69b71,0x51314d8c9da653df70391ac78b32b620e344681a8aa091984baf86d21e8655ca336d78f9a399811c7e29d150521c552f87d72aab78c3b7f0c9ceaffedb4912419b2bd16ca913dc2ec3305f47bb4cbdad122a257316b2ea750486977f0faf116e168d6221e9461896a343e6a14065b86990db6ffc23f0e39e2d95f848,549755813888,295147905179352825856⟩
def code905 : Mask := ⟨4107,4133,0x24873980002013542409001ec164480cd50a0068452059434315c0409a0de6064480ab2082a08320059130289c2481005e2044000ef301220051b85151000942009a1c861444c0a650222284138585203b14042821d6e1250c0cb60a28282320590343a0c2ca9a1dc60450908d70822400418190343b442c08a0cec1004d0af203206854304911438942c89818e80654c0e35032a2037b85913431d024898152e140410a7503224046a81910019d4080901402121400cf40b20002738010240bd808088114a164450e7509024056a84912409d82808810e40400d02e20b2228419018104194424a820de4005090634022a40633859030290c20808088e0454d0cd5020a687698091342bd02480a000e1410c02f102000817805952423c40c89a1cee024490c730b206803b80011009482401209a41244d00b60a2a6077184952429d82c8801dc60644506f709222071101103419040881a04ee104040691022a086320181340b480481219640614c0ee70b2a2830881803432c028a9a1c2a044450867092248253851014218400892118e025040ac7012a207110511303bdc0001219a0104400a630b2a2827b000534395c0ca080cec1604c0663092020743058104221428a82144e0440804f303004841084010432d82c89219ce0614c026308004816881953431542889a04640440d001503222865384901029d02881a0926020,0x200000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000012000080000000002000000001000000000000000000000000008000000000008000800000000000400000000000020000000000000000000000000000000002000000000000000040000000000000000200000000000000000000000000200000000020020000000040020000000800000000000000000000000180040000000000000002000100000000000000080020000020000000000400008001000000000000000000004001400000200000800800000000000000000000000000000000000000000004000000000000000001800000000000000000000000000010000800800000000000000000001000000000a00000020000020000800100010000000000000000100000000400020200000000000020000000000020400000000000008000001000000000000000080000000000000040020000000000000000000000020300000000006002800040000000004000100001000000000000000800000000000000000000000000000000000000000000000002000010000000000000000000000000000400000000000000001000000100000000000000800000⟩
def part905_0 : List Block := expand base905 ⟨47589063758185982233,102520340670242582047,2⟩ 40 0x3ff3bb04e208d867359b49f9794372723815f5f09bd66ab0400aee43cff948ed4bcf8e22289ac51c49323935c076edf4295dd7ec02948f13d3ff511ea2eae946684154dad2c71edacb2977c40de6a812f8fb36e5c8ff12f03e987288fd970435d0e5162fc2f0dd9f24f097ec401c9adbf63ff58dd48eedaf7eae9d01a91e3f90ffd39018102128e83007730fe68ff55cff7776c5b8a79880c7c34f780d2df86e12ca9ef0fbfe6f3aa923ff36e084e55e234ee9b47c04b7313a66e636a125f2df0efcd678883cff15818b84d18a4b4170186518d821a663a5e530ff006ebf71bd16eb3fd4a82a4d1fe117e1f91941697764e91966d876c4839acff54fbdac4ffd5ff8739b8983ddcdc293081a3841145b0a2d47f9638bfc643176d3fe56a78a7f1fd28f46602ef278329af265ed7fcb6aea4b0045b9c5fcff95ed170d966db38d845b62083b9990697363789f3c143fad5add093ff572e9f63f6fc4a17605cb39460a10dd0837ee832e69700b7bf9614ff94e65eb7b1be2d8c344a82a0c426136214da56fbdbe440b54f18d33fb557b9f1179dfbff40043d58379251bc90f50b147a3b70544a61a4cff91b91ad899f3b8670c660919e63563ccaed7b12032e3c0fd77768d3ff432175b1492c0ee0b1a264d24e0f41264783882581b7004e50df78ff1590df0535d498e7003cb49e2c38aa11bc65e322d0c4bf5d3e32763ff3d97f1c55f0555584727dd0e0407983b4f3a2a2d6ef5085ec5fa3cffd59b1a5d90fe4ddea00caa480f878e9267df9bae46e2c027db48c63fd4f92ecb89dc94724511c2c8e92af704dd2a6adf6de52fbe32276f4ff55d4f90a1f7a200c88087c7259553ed9935ef8b7239ec02432837b3fe50999ec1129c30bc11265923940184982994cd9212c6fde430610cffd0e4db4e1b1edb20f4aaa415c53d38e972de3d3eb50640584de1793ff48919a77188438953486280fc7e2729a52aabdaa8582fbf5525c34ffd4ec4a8e941d50d8181902fada8ebd7a295e8958fc14c0438ce6c73fa57bc5179c51ea8fc301808810b627fb7ed6d286f7d91021ad3c9d4ffcd9864e213a81ef1f8f81e100275b8d4bd59ef8f1d52c0d6bf231c3fe4ab62471fade2977918b5b2eec88da49c673fcc2286f01a662ac74ffd557d0bd5b5c0386102c4f1646df7f65fc608cb3e05ec0105441e33ff4b317cea0e520589346cf82a13ea0b26df908a9ba958feba8cc714ff15b40c2f61f86151c02047320f5b6af08161faeab409bfccc4d3b03ff5716870b6c16ab6c10c17c1704df09a66a7c475b10fb00e70de294ffd1367c0a65fbb68420df8219f3c559e41fe92cab8323bf1d9aabd23ff38e45a6fd3fc7e3bb26283aa7f8e5e519e749d7a583f01a71b547cffd4256db7eb2c69bfc08600ea63d32b49ff5e0f05b1ab405377b8433fe4f9eae775ca0444a629ce777468c49daf94a46a0ced30621b4bbecffcc6620d57dea0c5925069df244ad564202579a4dbb22c119c2bf2a3ff2c29f74fb222088f32f9225d909d458f8ea46bed64c2fc5576464cff95d3ab68f34374fc240b69bb35cd3a1b44a0051fcc3c400b87df16
def part905_40 : List Block := expand base905 ⟨85286799432952807775,68816376733746279835,67709499978615457318⟩ 40 0x3ff53340a784c7aefceb286cc0c0a6811dfed900edf4a92fe9688ce14ffd133c837567b77933cf762bf05b9f09eabce677cf23fc20afa38233fe40669c6f77c15e90f18a56931a8331dbaba6ac0dde22fbe4d7502cffc54851da7b7cbd69bd2e6448ef61bad9b9715d7943cdbe30ed7f3f3fd4254dbdaf91b233b3178184de20f341db3b91755d402f9cd9380dcffd04605864ce7137f04869a21fe89367d84615a10bcb83ff5dcbf8d3fe51374dd53f3448d1235eff202e23fdf757c3a1d7db4af8c980c4ecff8a7c0f2da22a314af4c6ba2eb799717dbe69a0e4b9b4bf03ec9c493ff3e6ec827f08f869d32c9e40e8bbec922138e6957b3aefed0e8498cffcb1833886c13aacbadfba48a2fd1be76d35da9899786c066d126e13ff5394df1619a63c8933c0845b229a2dc20d68a5db4f6b02f3ac012cff92e3be97021fba2b04acc3cf3572775a3050f405dd7e41b9d1dd5f3fa5847bbb1e9ffdd12900f74ed5e9dd8793e7df20f1b1f003efaedecffd5daba7dc24709ebf04bae8acf0999083c62d6ce9ba5bfd7d696c13ff43c212ea055efe139193c8ff7b701725378b85910904ff41b7e9bcffd2f1543878f84d75486620a1b4577a766b5dd275c1bb4069324be53ff4aa57c0ebde01217f1b704ccc0c4649cde77c564b315017ccc62a0fe162d56d85c95925ddc02669c6017f778ca695015c273bef84338983fe279782c87f6a048823968a27d06be31f77645a5523930350aa069cff935647b6d900b0f4bcb0faafa8bdfbd3fae2bc0ae66fbfc1f872c63fe56c44dae05472cc1e11f1608b2bcdf6709a62bd3fb12fbf6d3347cff9149eae051374d4dac563da8cad656890be1374b508dbff2ea27fa3ff58168f6e4647811bb05ab6065b5f2b0ece7dab81cef100d0731f28ffc49e63027b333f017d520be17d27596e7a591cce6a2740e39b27af3ff4bd0d72ae6808f61724979c1408a0fb68689fa7d389eff64ebba44ff54f860f8bb35a42a7c497e38b6362dd3e4ab78bdba2d3ec47d85003fe48533d21f45c33f5113c8e3d0cae86aae966f94a45770307996950ff154362459dc6a55db0171cbb6ee993ab4b66cb456822bf43c525db3ff1ce5126174252314d3d6e00346429ade935c559c9323048a756a5cff5457fc522fca6e31ac29dc4be45532705ee51a0adb27bf75c7d5703fa57c403b39eaa320b702ef9937a6a508fd68328b5ef1cffaa4b8030ff95e8756180ba34b31c9def041323a9db15ea2f01cd5dbef41fef323ff4232db200a6b70bbf1d8d967081c13302679bfb85d9501531d00a0ffd1fe3ba238cb3efe7cdbe35a59afd59673616ae3c01dc0026085763fe57940a873f391ff630a3a7a3db725ce2da7afcbd75d500d119f570ff54c266a80d4f8cd59c56d83e0a229b4335e2f1e0cfcb3fb41b3a7f3fd5577f51105ed926941a60d873493812999b642baf1a4fa1ae120d4ffc5b50f551c6d99fcc15ff98f5da143324fdc24dcceb6c092c349913fc582301ee6a41639a903c100f3efe6b2c9394fc68158efdbd7dd5d0ff94b8bcb05f9c2198482058ab2c79d10eb3614983e675bfec786ddb
def part905_80 : List Block := expand base905 ⟨46606639882585628653,95926856251719220459,28074508355482032098⟩ 3 0xffd4d41ebb701eb46da420b3e680a7dc8fc4e09734c8f9401b95af833ff229ceca0ae19288a66b974699a9932e6995aba9725fb0499beccc4fe95fbf26794393ef35c0be98ad004431bdd5d630fdab3c04b56846b
def data905 : List Block := part905_0 ++ part905_40 ++ part905_80
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done905 : checked 8183855095317 1284287188461696021568012775 102520340670242582047 167936 1024 code905 data905 = true := by
  decide +kernel

def base907 : Basis := ⟨25046969284421469376850207041512832487475,0x3509882a76ecab79578fe579f11151a71a2fa9363208c60a0c1d9e9466a968ef64b7d381403d434b6923284721e45fb1a91275606e0ad93c76ab5b87364ff66ca62d521d7a10596af3ab15c6a8dd05f85c8a5013bac838bc6c12ae50992431b6f1718fb08c19e4a68f09aceba5fd470f575ef54487d7608c3212e5961f62588f7c3021f59,0x62e91f39d952d9266380bbb289cbb96c50f399e06ac8d59fdd47a51835c22263e896bd80b336ca29141fca4ae5e4b11ee7ee7d3da837b6a74f6e30bf2e2844251eedecd7beda1d37fb23f1dba4a5c0947f174aed92d378bb589ee6020f4df805fbef5b85a2137318822c0cac0eab4128d7d2c2284390cce47899b553,0x62c3259bdc5b96fa23aa9ef30d9a7accc603a2b86ea8605c3203317b97c35d8a56eb81b9122b996da4e388ad2ca081e866dfb5146c70988e4d7b587ac640fd474bb690fc0baa248b1a836259a54c94cb509a66b51fa0e4128ef062a059a34457e8959776decdb0e5f279b21cda95865cd893c83a46955800d8cdb58b07b98ef28a996202,0xb82f40ddbebc937e74e39cec8e2e61aa8eca448b0038dc3a70f4bc7f95be9fefa9caa6e4d4074c75ec18744e91c61ace3a8debd75513e836b2e3764de8b0423c62287d3f996f6323dcb6b32f889741d5cd4d25cf531d66a0a7cb3df30370e52b0de216f8e2dce2438612aff8ab4c3ec8ba73f638254b262be92cfff,68719476736,590295810358705651712⟩
def code907 : Mask := ⟨4101,4123,0x43c401840040268291f51a31e2c12c1f626496c848d1d34f989187aa5bd0936603822252ea9899c2932a487312c915087188064c0a035085d4501405888310041f2592275c9c089124e01ca3823adb2d9d42906455c37445454a3211258c19402137c2b0c1652585800bbc54311f810450d10a624500c6a51033c9a5b73921a30a1446e0304c001800d9244a3421400a10088a24c31030158c9e8ed2904d1102e0008253594449dd42e472468aa356860663ed2c1594e07aa13d4c6c99b09941880b327087006183d44442012f499020150b90b0c58436249243b1868a3472b28a142a4404b6810a1e450a59013128743f7085651a69ae0f72170ac32e0107da88010ea17532440c76225464f02181188ed4613b226880f05e41b2d07011401d80c313a14c481c41215609319de920c2244cdc964957e1c152b9f4b5505516d1e0d71a82934d4d90714690abc8f079a21454c904082a406762acd864c0e679e16fec271b092a884cb800c4326402006041037bf9d3e11692812094693a6c40470fda0242d42463c12d9a11032648e114980a943a4a3429094242be249565847c4c744907349e217c891842d330462a90942e196234884850cc2922e9102ca4043a200c5d0a81c4e19e8200000c048248aca9306d3a2231000120104832fd485400c675f2084624824880db2a28e0580948ca861004d02aa328176096eb8829e24,0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000100000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000001000000000000000000080040000004000000000004000000010000000000000000000000000000040000000000000000000000000000000080000000004000000000000000000001010000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000100000000000000000000000400000000000000020000000040000000000000000100000000000100000000000000000000000050000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000100020000000000000000000000000000000400000400000008000000400000000000000000000000000000000000100000000000000000000000000000000002004000000000000000000000000000000000008000000000000000000000000000000000000800000000000000000⟩
def part907_0 : List Block := expand base907 ⟨238063183216901321625,158262343229276968065,2⟩ 40 0x3fd438aa2c5a6a0925de82b131c480352a1065ec92925a22107b6c64ff8ce554f25e20ed439e40c5f4cc69fb92883bee62bdf785bb53f193ff1c24400d31b1255e21523c1f38108b8689ee02de957e78e29735cff8d0457937eeafd943023de77e893c991077863bbd5938dfc0be5a3ff3dec3e0e18c7f5a0e9d71729822bace58399e71397b29b8e2d564fecfb6b688e6f98afb660b91ccc48e536b7faa7a8f29fe7d498ad863ff24db352d532bab1a29f0201b8c3e8c7c46e8b8642dc262ee46f2cfe911263b7d5f2375eae0352a11e9fcb0852f8d5ce13687f9ee630b3ff4082e903300ac1ddf8737fedf494a4407ce4a6c22b764aa5d1020ffcf7fe7558aafb2b7a449e8fa401a6c6c24b92900129b98b0445a43ff444439621576bdee80f240fe64bf74b558652ce9775266268f1ecff5121967280626008be094e3f57eb0d69f6177178898387c9716b43ff42640f041242e968101c6ad955d268801be38c9fe91e5359669ccff8f266be953aebfe57e2a7e295ebd37449d68219040d8928157eff3ff448059f492657aad18037472a5c62133f2a696ed470288ab55ea4fe5117f7e5d7f89ecd340185c688587b4e669503409b0785e9b118e3fe30ecff5080dc338540c38e8bad8028abebe429e1517a40ad00134ff9035124d3fa166586a54b3b0a6ce1fa7b93a931b065388ec99caa3ff27f829037a26b2797a3a2b76b582ec50b8abf840467a74e6d54fcff8dca9af4b8856fbc2844da3bf1e5b9f32579e607c7bf8a5ae5bf83fe3be620932ea90547d0fd39602c26c41d99e7bfec54e21dbf400ecffcff4c8c33b36c5863e24ca69f421a5497bb8c51c290fa2a2167633fe2ba381f6909c6d4350c82f3f71e6d4a3c463ea4c6c862662c7988ffcf92a6bcf16edf15f070911d4214acd93e955bc4318e9ed07d0fb3f844445943ce35918628035e53371401773fe3d77fdf8df9a0630e4ff1112af16eb1f06b400031b59a4fb2d232438f933262a81e6d7a713ff42313f342c8a59e46813dd27242908ff8ee5886b9bfe7626e0fe0ffcf7c6b899189c7b4482c4f2b7b538a0c411a02fc7a329da2b9f293ff3a478eb90180020c48c0afea670ec5a4af614920ce4657cb1277cff8ff926fe8714fd07161cbb4620a9425a4927e17013348e62060bf3ff3ca6808a0e2864ef20a2ff9af7f2a38f3561fa103a1e7b0d6247cffcbd1506a21dd775be832c082fc127e2d45b96c7d3dab97ee2430e3fd426a342c1c6734c90889d76d36b9c6c1b0a6801560221d39c4594ffc926f94d8353b3ccee8c7f9757c2d9afb0ace0b96a38957d5940d3ff2eda1d81422fb74f88bf7b506273020fd8a414d1b81a85b2d9230ff8f00683f1bfecadea227d83475cddd7502d986e895b1900457ffb3fd3f8923d5e56f20df8078870b993ecf350c65b48654d6187a8c91cff50d145e885104b972e08f5a5fcdf6c4f95e8e029ef8288a7479af3ff1f794973d8c73331c9c36567f4948906ff9d12b262728b80b1be4ffcc6b9222fad7a52eaa31867818de84bfada9584f90e29bbfce9ac
def part907_40 : List Block := expand base907 ⟨12415422655229494297,155740202147681291197,63788301164862603578⟩ 40 0x3ff240bb25f9f146efae96534262e98c16b00aa473f692a6aba48bdcff50d116525c868e30aa0691729b7b7e56e4a7dc2cd3f2874df0cc63ff2d61c5860a20619d593dff4b8df9ebeaa26438fc632a792785324ff90856bc667d60edbd2209f8e54166b88a33888087f898db4c26263fa4496d1496d86026c9006bad47042365e80627715a025ff1ad4564ffcfa42b362ac74dd4a024bccd1f531689091986430fff958880bbc3fe3d6cf23359cae37740bacd7e7d47f6a38d6692930eae265bba178ffcbb82ba90625a08c2a7d15de1051ecad896623d0ef04a4a98b8ef3fb41fd57e9323bc915481771e43bef8b2362ab667b02a9f1c000420ff8c19597704866102d229d0c64a04b8da78b712301dd0965c0a5213fe3d0dc1bcc0f88e4d983eeaf7369d02bc8b63168a3a9a2a052ba34ff5078d915dc2eac3a261d6a20cb6b7a6d1096c4ee2605889ad54193fe40a95e732ce28c41c85f2a77d0a9c2cf469dc12c62ca377fbd30cff88189503e7387b37b2576e2f81f2caf654689a002bf291c2441c53ff41834d344a37f5d159db8ea5835960c3429d051aea0a8316099acff8d629b2767e90e987a2f8f0ecf2cdb178eeb7604aa0e88d114ba43ff42e9c4c8da3237c8c80f3c7cc29881a3ab64c64a0d5667157473cffd124799c56392ab27c005999cc2d1b6294392ec904cb9823ca65b3f943a51859e1b2112ff008f2b7c38ce22005f1037f80b5e1bc9ed50ffcb2c7cf8331a1f1dcc3ad86579c026d5797a8f19c03e98d050b433ff1885345da231718f397f0253d8f5e73d4ae31c18ff72816a38e84ffcf661a40745cc9955e342d0642a7dd87dfd8ee05ae769b73ab9cd3fe448e498b0af382af480317d4e08c029e0ee29412a62634138b5c0ffcd42afbc017526a1ba78a193b10fbedef12baf1a670091838b0a33ff3d882e5df027ebb2c8668ed5ecaaf934baa6651ccb8a604d6fcecffc6eea89b2ff292dfc2896d1952d74b72f1a9e8dcd51aa2cc8bb113fe447b52656c09ff76b015821b3a0b17e993e2906047da2d4501724fe51257d55c8cf575eb2008098ba4cc08fba77facf82c9807053dc03ff42d698c04d79e3b6a9d2790a1acb677995a9976e357a5394c7d9cff8f60d1134c3479640e30e2a2fd2416d981e6a40622d2946a050133ff387f61c43e698e94487051e8a098ebee189ff149a52a580c7d7b0ff100fe32025c1973d7a0af0449bb94acdb91aa56dcfb07ec850ba13ff42c8cae04c1e846a68115bb4457421fec266fce5e4f295138027cffc29419a5c788f795aa83dae0645a7475bc3cdf260d3b9377641623ff44824254a6cbfdf510014bfc385682d63de3fa778132513e7c7f4ffc9813e6bc17cd958d24abd3162adc227ecf79e10d49a983e409f33fe3b1e413a53e42ec0e89d892fba482bf4e35ba47d8d7e4bc591db4ff4eac4f96d824e52f7a1753478d49ddd231276ec6473a865332c5f3ff3f3294c59e9c80ff08e6c4df5662234f93a2a79baf4a5aa76aa88ffcd137f399bfbd97a0aae2f705e6255e3d078d9edecb2a5acf6f21
def part907_80 : List Block := expand base907 ⟨102956959007609564162,83115703483832852317,176177980523574003253⟩ 3 0xfe9124e266cc0c37bc960082b316aacbe116183fb34d49807136be13ff4226eb87703aea6c8034ba5e0711f9abe864f97a3d96726624fc4ffcf2d3b333fa4f384ec30b91c6125a64303ba32bc5c6f9387ed16d
def data907 : List Block := part907_0 ++ part907_40 ++ part907_80
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done907 : checked 8183855095317 3060534307206141948614971175 158262343229276968066 167936 1024 code907 data907 = true := by
  decide +kernel

def base4681 : Basis := ⟨314918452640968629076956072340114515,0x2cfb71a89085adaaadd8ec15623c0d604ec72174e1fb26312e3abc49019c8c67d3de0a573cf91d37b68ebfee04820ba96236607d8706cdd87aac9d7a9295c590fe0d90acb1c4b983f987facdecd9fad294a27e6239b16e91c2b405388e7d9ef4fffecc8616d6ccf9e6fa44793fe25444358e770a93185eb66f9c508dece1362f2d3d955eb,0x5c6a2ea52e8b026a3bc449e311bf4d51ef11bd4638e393d145590aa5da7e905535dde106c1c5765a9cc7f7d81fcee65182f496b337772588289b3b38a076c03af1f220ee42c295d91030ef7d49d92e2ffa17324866e3ed861abc301f84ab4f39163826843551691874caf06350135928b60d3a7cbb7223600a18353cdc,0x30c00733f0ae77f5203fa9d9e69717a0b07e8374a505bcc9066b68b971a47f0bdbe412e7ed431f78e3b38dd786534d6fec93d2296d6f2aa45d4566147c8d8d9fe118bdeb57d35a79ed282b89a3d9324a5495497daf8770de3e51d4b6b491dfa66b33cf9f4a80c64b4f2d1ea8a404dc8e3308e5db24648954af62c1acbbf20cc7cbf2b2c6,0x6427e53be4a035664d9caf3022b1d32560a0aaa3c28cc72deae6f4eed36aa5d1662b745c457ac1dc987695f84c26e0c56080284b0053acc810c044fbf197c8a3253602f6914e630e85f822f4de0fb8a4fb8ab50b45fa02209a1a6784562514caaf0bd7e67a6a7bee3c99ee83d9dc6d639e8143ef79bfbaed5678d773b,34359738368,1152921504606846976⟩
def code4681 : Mask := ⟨4107,4133,0x2867105913029800800a01880204c0c8302220055a8091342acc2889a0942024040ee309224076a0090140a580489a0d4c000050eb408202845b0010202b84288980dac120090c8509224837004813428442088a1cec1444c0af5022268671801020220c288800468044490cc303226874305113433482880a088e1640408b00302085010401342bd804092190a1644d08e503024036b8001200a5c2881019e60600d08a50822484700194042a140809a1dce1240904370b206055884113023d4288901d0e1004d04650b20481618591343a080880818ea1444404d30902680588480200a902881811ec1644c04310a000051285911032cc0089a0d2806440065501222837000912403dc2c81209e41044506f003224807a84912403000c0180d400644900f30a22284130191103a140c8181064160450ce50a226866885902033140408a11ec1444c04b70b220077184902010d024a8a1daa0204508430b206053a81903412cc0481211aa1444d0e770a024830b8490343bd024898114e1440c044503204070b8111043b400801801a6120400eb002226833281013430442c81814220040500e509020856984112033dc0880a1d4a1644c0c550a202831b05912439040809a0c600444d02f403006851a8180343bcc2c08a1de6120490ab609226834985812433cc0889a1c4e0644904f00900485620190141158000980d0e125,0x440000000000000100000000000200000000000002000000000000000000000020000000000000000000000004000000000010000000000000000000000000000000020000010000000000000000000000000000000000000400000000400000000000000000000000000000000000000000000000000000000000000000028000000000000000000000022000000000000000000000000000000010000000000000000000000000000000000000000000000080000000000800000000008000000200000020000000100000400400000008800001040040000000000000000000000001000000000000000000000040000000820000000040000000000014000040000080002000000000200080020000000000000000000408400000000000000000010000000800000000000000800002000000200000000000080000200000004040800002000000000000000080000000040080000000000000000000000020000040000000000004004000000000000000000000000000000000000000000000000000000000000040000004000008000000010000080000040000010020000010000000000000000000000000000000000000004000002000000100008002000000000020000000000004000400008000080000020000200001000000020000000010000000000⟩
def part4681_0 : List Block := expand base4681 ⟨246489963629045013,561175955152186317,2⟩ 40 0x3f77c9a93aac63541a0028bad02c049978730ff060ff0702ae4ffdd4562bf1f0f1204c8f4f8a92eff8c97396a80fc1495c0393ff0d7a22ab49c7f297029e083de09b16c7d92cd6af6a8eacacff99a5ddb621c735349fc82bbecb8f45a28f3bf21bfb7906fd3fb7c8d2219ad3b3dd006c78ada72a3968167bda68ffd971738ff9b0fb8ad2f435794eaf17e56bfb18b60223244c400b08a973ff7c5acd1cbfdefc7477d72a028a2eb66bf984eb3032a86974ff9a2ab431b2f814f51df67cda35dc76a6016509abf423c54d3fd7b87519ffb9d4c8058d2957a445df7796b21c930102d4bacffd6d9abaa0294ae2d9311b7f685b07d5d06017ce4082103313fe777aea54587252131dbdff73c3826a91b6c0b7afdc6509e4ff9ddafb75416d6890a4a2a06dbc58fae46408a20bf77bc3553ff52bfed93da17b43a43883c192da423c94211b6af6a8e66e4fe5ef5d5958001e90405e009148f247be4e0764e33f576a40f3ff4a459266cd1810bb1a60df263350f2d62cc47e6f4f12ef5cffce7c6a20e882fb0147c328fbac774dee0db757dbe332bd473fd783280e043f16f307a209bdf72450775fe21bad017289004ff9ca723fa1218cd1c9ee8db4e60f10da463687a3bf74bf18d3fe6d6fd0086c70856503054782ddd9ad6e940bbf902b048d7cff9d8fb14b13ab022cac36d0f8844590966f28821c1599582f3fe6b2ee3a2b9cdbce2a0e11ad43b9b0d9bb5a14aafc6d60ab0ff9aeb46af60f606e90951a941de020f4d74068c0c291037a73ff14f05a0603bdf1f7d53f14f72c350f57a08023905df5cb1cff9a6846528f12a1750cc06cba909651b1b446643bda8027c93ff46080bd5dded8c05c9159f7a95852d796032ba1018ba700cffdcf6d6577e13a27d5c52d518b6f40291905ecdcc21774f653fc6dcb2d8c8ae60ad133b54a50286716c361360b2f6f366b8cff1cad18af533e0e1444f4807daca42b9b3d27ab0c0a91c9e53ff76c02eb123ec2be296735e4197bd4381800b07300652a958ffded4bd33d41ac5a09028a8cf915826de476a9dcc05ea8cc43fa7b370d064e98e27066466baa278f868d5536206fe364256cffde988f6ddc1998c8745f7b519a1fdb60ea2c7333ffb124353f77c8615c318ee00500d3326658284c6ac73da2baf9fb01c64ffcfc603685f6aab6eadfc9abd7b1dc1bec38affbbbf5eb2613fc6be0187a8eab071153f433f24182de6750afe27036a7cf1cff5dfe7c679c5560446ca34fef375986a0df5fe3a3fe8e6d7a3ff79301bdb0f685e576f73e3f2ec41234215cabb708fddaf94ff950dd954706e8464d65ebf301a39c648d37537443319e4073ff7497f0c24b9426d0a49348989d40ea7978aec89016314288ffcc0926c4482450dd40ea28d55e6e84600bc2ca9c017eb0bb
def part4681_40 : List Block := expand base4681 ⟨716525145180567,561165698049725466,16066391264011177⟩ 40 0x3fe414d0b85202f5533eb0f0e2df4db4db8c28e846f887979dcffcabd385728507e0e2ad3539b89c2f94a12a5fb6c316dbd463fd7a570ace4e7ea1803ba13c25f9064b7734e1971015574a74ff572b3d2808c1b13ca44d4e5983a251aef72adc4be0387ea93fb77a2a3607ca43d20a29162d2dc1a8dd529a249ef480de130ffd569e82893991dbcc20f5d9048ed81a545d5e54bf5fdbba93ff586dec956986d2364f805bfcb6b2deadd92a85efa486389cffcdeac85814b2a241bef62d72f2d2a16a4dc7fb2beb9039773fc79d6f1cc532d7bf07dc4826244f9dda7cd7014afaa94ace4ffc9d28abf15ea0ff59f8dc9be61357f5f9059d204032292d33fc7c45484c0f3caab0feb2fb40624b52b53c4c890f8da44388ffd0745363e4fce415a10cce75bc2ab8e116faf6fc001229643fe7adc09976d42ab72471992e3873e2a75a69d59f0199697acffde8f6d85f123c7ac52e8fb239e7bd59ef662199404b6685c3ff6973bee2a91d03f4319a659a78b847b33d4a4ecf9879b71cffcf923dfc8cffb4c504e927312dfdc6a484298783f8399f023ff589db55447614356fd60ee91cd7b1fbb087842cf89b1a44cff9393b4b2227f7788edf19d87a6e14ad91d5fb0dc0fce61fd3f97c90fa4850aad850031aafd95b29a589cfe9570fead6b194ff97e5e727f691322497f702b8156e2d9dac5b6fe405dab2763ff7c93631fde53239004d7459c0fc6e77ffeb0dff006c68a48ffc9ead7a216547ee590a3f8569c187d877507e90c3700cdb33fc7a79f6c9d40af2102617ff7dc43eba8cd229bbafe563e97cfede19ff578f83608014d9259ffea871dd3843926c062d86de3ff699811c781661866c639d329d6881df2353de9ef0e085094ffd1bf7362a1d82e74e548b41c7c8c2e594cc5b59c10c31d383ff267eb6615ea396b6a9ea74c107a7aa5dd43b957050f10c84ff5dca3f71c89704e04cead3c65edf9e74d0494e1bd34e7ee93fe736ae2fa08d489309b8d6c780de665724462171021b05a44ff9807dfd5770c5bb0908304590aeaade552f2b5d3f58728693fe7b88b6dace6cd7c03693f483e546af8368ef2caffbd65974ff9c59dde22b56f8446d0eaabc28362dd7180711fc1439e4cd3fc77e05f9d3def1d907ae6d8d08021c975b96c7fb01773c1ecffdd97b25b2f4321c47ae9bd50c79496e59677db6bf58be1423ff6477a914b9d0d362476e53c25cb1779d39a56eefc7ea4d2cff92a096875958765cdda9b202734192cd9bf9b8cc28f8d2de3fc7bda56bab7d4150010494b81767a1d7d3c92803006cc94dcffd5b4192bd33b0e15cefb75870091bae39feaac2bfa9b31183fd79ea1f52ae8a7c5119b0367baa9ac2440c627f7083b1abc4ff1cf8147fc6f9f0a82d45654c3b5ffe5f8b6e75e40129b4f5
def part4681_80 : List Block := expand base4681 ⟨282335955215768397,294089365754410323,809071226569656338⟩ 3 0xff5a373600c13f2a7873d50ffaf20f176ceb84455be46f6b163fd6528683a603ddb336324bad9dc94d6a2afecc20fb77e7fe8ff9e711b0d07301c2c347b222dabda8063769ea26bf9dfd7a7
def data4681 : List Block := part4681_0 ++ part4681_40 ++ part4681_80
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done4681 : checked 8183855095317 38480453157237912388295 561175955152186317 167936 1024 code4681 data4681 = true := by
  decide +kernel

def base4676 : Basis := ⟨345159859770801036329806146693442533075,0x16b84e6d2e5a096fe9b53d0dae32d11c6809a5a7665d68df5c2f2f17e04a47d877621fc21daf4ff3fe32c4b0db2d539b181898f966b109abbd2a204755644d4c169ffb86e551c02ee2c953f89ee414a9f4291939038c42e57755e64cac4b6b12c127c2daad54645af4e2e6f2da0a36ed1f75abaf2e5a8d76c070a38701bf7bff9f0b5f670,0x168f1090026b6b09ec9ffcc07b70d4df08fbe8cfc7b921faa6d80cd25e6395c280c336ab789a364eba01fcbaff0e74f5d0bd86caef1751ece4225450f61f4acf0eed1186bf86a2dc20081d9e849e9db57f7205ccd1eb398c8631b712cce5b5d12b862304f8f5801481e122baf9fa5c8faba327ae22cc4c5c98056fa0f,0x9de4b51857155cbc95faf42cdb8af9059f9b2ec7f707e47838c2de19b8d94efebf8155be6ab01274902a0cccf9ca92ad6ab7a098a235a99cb0f9f2771390f52d87811aacd06a81df7b8eef459ce4634b398a2b256e0a3c3a5aeeb111bf5d4b8367dd807fdb86c27cf09961c9c494614f2172fdf562aae7b7d78241653d6722536d51a2f1,0x9cc618b31d952b289da7027e8fc1225403122997f9d0e5d4ba73a50d24fd22ed495fb72b4610ef1eb3eae67aea17b16a483924adbb5292f35376e6c87e434182fd1abf1350813d5fcac7effb47995202a34d020ae3b04696c6b97d3f36dc7d210e5a340c2a4b28d35657e7bb286c709d8ee6e2ac4a755bafd7cbab4e,17179869184,73786976294838206464⟩
def code4676 : Mask := ⟨4101,4123,0x104089061e20d10d084a020a958e260962c0b62c2c522c204206961bbb0d00991d90008b9d417a400281910cd2889abe640b16ee00023fa5300a019550a914c93a46c98804d6a967122686fccc8d8498214340041533d4084c155c6d22102856923390a03e50807f80a90942f66a5009108e5520423aa6a640b1f01444139b3b10080155610ba2c31131a42010566d802c01525506171a810391c200af0ee8811c960240c61034b0591c0e980c0a000b8703a3d34550aa7a0be241d211d661712b6440051020832c2ac0006c1b1a61069d812b94338a01107079323328120199808a042e91015ab8e1519105864064c7655d01e0448655481a70160c0c2309042b894e9e78c2eda040050a1107a209f1810101bc42493dc844214a8b1210c0d8552261100b7d90809e02079b544294a420444e8ce89882048ed0cd52a4a0f9293703191f0a60302bca048831b60ba91039a96a3bd820da107d5be4b01064a59a0413d8c0049a0c0c42eb8a010c004115a200a4404a012f061a3a100e6b55c43024a1890840927a30bd03141310b3102c107fa9258689c2a6de0634a03c8272082cb9003523300202c150a83d73c208c06fea248c0306d226eda248b5415a41e86830955c302aa414521810902b2280879081c416600180812002453485ea38d072a0645422bd8a7cca0c4128426437c1312e400230136b9a508b4493bd22834485,0x1000000000000000020000000000000000000000000000000000000000000000000080000000000000000000000004000000000000020000000800000401000002001000100000000000000000000000000000000010000000000000000001000000000000000020000000000010000000000000000000000000000000000000004000000000000000000000000000000000010000000000000000000000010000000000000800800000008000000000000000400000000000000000002000000404000000000000000000000080000000000000004000000000000000000000000000100000000000000000000000000020001000000000020000000100000000010000000000000000000000400000080000001000000000000200042000000000000000000008000000000000100000000000000000000000000000000000000000000000000000000000100000000040000000400000000000000000000000000000000040000000000000000000000000000400000000000000000000000000000000000001000000004000000000000000180000400004000000000002000000000000000000000000000000000800000000000000000000000400000000000000000002000000000000000000000000000⟩
def part4676_0 : List Block := expand base4676 ⟨5238683630562545793,18578478403001711817,2⟩ 40 0x3ff252e9bedeb8d68fe4c94881dc90722d5df50415e4d95b5a5fe3fd3638d742938f942102af22e05fd000d519af1dc93dee71e3393ff2d84089a5e08b906ce28d546f58b1eefd513ecd00edceedbea3fe2d7d2435e9d44441c8d8dd912b81eee8a32ff5f192cf2c0f0e3fb405f735cf830b2f7c008978801edca9e580ff407be086168f13fd3eba67b8b564db56c187b39690d8996a971b38627e3bb095963fb3f32f3c5c62de98780f7b7d31eb4457d7328c16c7e8e1cd3aa3ff391bc33d88db2bafc2ef6c1ed5a88e51e975548fea39cf38ec3fb3b509012f1c9e4ed41a6ac1f00bf897d58539aa89e014d5d7c3ff3f505a1ab1fa85ce08eaaac87e72df89dae061c80e393ba8f93fe36c910f6b1338e80c3484d44a46c1a25d829d2f22e2dfcf60b3ff3fcf8ce3e69ae723c485dc4629a7fbe49702ba53e6aa4325283fe27a81736599d2be409d321d6493d28d8f603b6a0d6876c04af3ff207660f09987b92a5771dbe39977cbbcd6bb3f0e3eadd50dd43ff3f0430c0e4fcfb4bc2f0da7951bab59a277c03df3a93419f9c3ff37766345957e898445523cf3cef58dfc99a4d283ae83b8f5c33fc3d56472ef15ba62940eb5e8758a2f4cb1652c635aa3d9b4b053fe32a7e5634c4f5cc8073070b02d96b1283bccc9ddf5d3e3309c3ff0306a7d07f0e1f3c8fe7141b58e011c4fdc11c8369cca501053fe2c177660f8f7d659c705caad088911d8202eb7707f0ed1f7953fb3dc203921229f5e2c0b557f016dacd42e51b25c51e5ad4f4ad3fc40469f5c7369e027c0117280a44b4099a7f49aec2212d52ab63ff3cc8b93cc7df0e73446d8cbbc810c3e5d740857c5e780566803fd3ce53db813c28833832cfd003b7677c37117042052d8e499493fe345d22d2f19e7864c33ebda3f13679cbe625432b8e610b9b7b3fe384257c2ceabfb5dc4b0524041767b7da467edc00697e748d53fe348be5ba594507f3c45204b76fd83027685fdf09563e1eb7d73ff3bedcbe6ee7d5e780bd379000382b29e5d0705f7bddc67e9e03ff210ca90bcd077e1f48a39cdf2019cfd567bd48c48eacd3a9bb3fe3bc72e58e927d3274c134cffe545412aaf84d27e218829605a3ff375ce31807030ba6c271d9570e77156637834bb6868d40f6bb3fc3d8a6d8c3ea111f241a86f891e10272a9a9959a925cbfacda03ff22e7db25d6a9db3a8b8547f97cfa07fc584c8a581e7e2c43d33ff3f877c2e157bee7bc4e754942c232e20d97584d94a656f298d3ff2de76705bc4e9f4d063382b9bb8fbfce9a9c83ab9630944f993ff2c0f12e6a89798c1c5765a5a5c7db4dd15b91d5476b7a38a3f3fd3c69eb06ecaabca7c13aa74891d94c1c3717d4f5aa411cbdef3fd3f6a6acbb6a2657ac08dc7822ffbe0e7e802c026622462a5d63ff40711a4fafa1d41f46588fc1e8284775f9581bba0a703132613ff055f9b0ac397fd94d0bd5075d13aac75a80c258c5a9861f6e8
def part4676_40 : List Block := expand base4676 ⟨14503985384262872413,10717001097973965817,15878790631346912522⟩ 40 0x3fe3b419f9e26194b85c3ca131897eb272766e988cbd2625204263fc3f1d264c259c0cff41114b5ee6e7a4ce7a0854e805da80026e3fe3a838150cebc90450283c09f82a3ece2b652e3adde61d4feed3ff34277a20c241a15dc52a342283025989180e4c5b7eb104b1ae3ff40719e90edfef6c0c8688a5539910a876aea8f17be12a888973ff10b5d5e0f247b3ba8e0e23dc576d67a29a9b79bca65318ed823fe33d2c7ccfdf69df0066faad24630dd3353c4da6c1eaef0d6e13ff36ee7ce1785cb1adc3bad6e328e2e048b83336cbf6705edc1b3ff3f4f4c2919107cf443841ca64a1fad86b93536ad567c1ecfe63ff368487db49258bfd82d2b127a464039137c8cc83b6bae890373fe3e44a0ba6c14d80141fa9a468b218bd6569b4c5d82705967073fc3f1ac5ea5f0471e280680e62c0551d0e7850c277e60d6d9ec23fb3fab0a3119e77ad240be8f64dab2590f2cd040011d80ee13cb3fe1e9ac89b9f840000092c6be654c7af09350ae548369f0606d13ff28bd1fd13a0b5ce4cc67e0c41055461299902166664e0b84793ff3233875fed8770a8cd944178aeffb8aa99e46717a6377e775b3ff33d64675a0b21b3a4c4f714b8fd234c3d3bc128f9efae35c453fe361bb6dc39cc974c434a494606ba6a9979361e7d86170f535a3fe3e5361c58b8b49b541a10a7bdc285a14a8d09159461f22ffff3ff27bfe6d2274aee888c208ed01e8234a43a7e5d44866e4d19043fc3eebd5d5bc257778c0ac1f6d93e2b619aa105b4785da1c97fd3fb3ce92246fa54c79c00ece0d3e339bfbff67713ebb6359b522a3fb3ecf6923ac9c51fc816e24fe20cb78859bac7ba379a31670a33ff332e3ac0862a7cfec80f36111b50711768b9da7c06873e51d53ff3ecf86d2723de91941fd2a6df02ffff9e868fa4d92729ba9ee3ff3ea2c839822a41f1c138bd65aea0dde3980f4430268ea7ac3a3ff4056fcb513e62d48010d45048fe65044582c9dfd2aad5580493ff348b2d0a554ffbcac88fccf9f4240282e933db557e89a6f29f3fe34ce16d83aacb66047619c2f593fd77a6c5ce04779d26400483fb3f6fa95da3d9c848405d409a1fd29e7e14184ec4327272873b3fe3ef64261a99b1cd8005fbfefb237001778077141ae51a4fd863fe4001bf539e914dc888ffa028331234c6fb7de1254df52b18e33ff04ea6aad466624b74f705bbe70b85c1379f9beb4364ab4233a3ff3d8dbdfe0a3d50f4c2cb54088272276ca7c79a204e831620173ff37f7332254c2a5ab4af64e3e20be3cfae47ab1758f069ee34f3fd2d49e809940c05b084dd32886a0b8ef7f4b18d6b2684a8baed3ff12a59f0c62c43aa950fe8f72b1a047ffd3ccd6248b0b941aa53ff3ae0cdf8b6e158f00244152149365d3e787187d9367f7e764d3ff2611b42c1343ac35cd97eec6ed0b88053aec8c8c0e3579dcc73ff2aacc81f8474e209ca22c12eb223466c35a8b256deb5b2ad63
def part4676_80 : List Block := expand base4676 ⟨4368827580131996278,17079477693267127831,12234701533901388563⟩ 3 0x3ff401dd466feab5990c0dffccbaffd5a50282c26d61275d1b9ee3fe3aa6093174948de744b454abb647150639b0c399b226981e613fe2bbe6a6fac0b169809302a8cd3717b94355c501e0a921c74bf
def data4676 : List Block := part4676_0 ++ part4676_40 ++ part4676_80
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done4676 : checked 8183855095317 42175705184260882589147975 18578478403001711817 167936 1024 code4676 data4676 = true := by
  decide +kernel

def base4673 : Basis := ⟨12309163593053281455305182728189707943075,0x18c64dea8a8624ba609459f6e160b411ab73e157719e1eaedf7ffc4fb3ca39793693f15cfe523710c9498a31d40eb3cd4abd29b4d8b944a2eedb2945df23f16dae70b1680b9bf80eaa1a49e4599e3da22fe6ef514a44439558c97c099111301eb9fb82d8b5b46c0727a7b7283553956386cc26fd3710a8418882a746dcacb6731236b5b053,0x41e83b22fb430e87467f768369cfa01bc5d90f22b4689bb7ff944f9e5f24d8e4c87b15586cc649f677076094ff7e1018662ed7c0af91c7323967116203ba25b93d21904ccb2eeaa85c9351a414c93c307594fb774672d9c905dae3c3791efbeee863958b5bcb6a675c1054339cd4d21506a63620c41402057aa24ed53,0x2d6522d9f3eb7cd21952a72ef6fc7bbe78c08f6f9304b03ab6230d6a1c56b9b7600211ccf981afc415faa13d9c793e6308592f4620428e3b137fb058fd93cc4bd339aa77f187ab098f930ff7475b4c45553d68e652c7c9ab02d1f32ce782f8e120d17b051a2a27702ef6bcaff3eca630b3425378ff21f9e091e7b52b7d37dd0c8e6fda27,0x78c356f319932de40e5817a95aafbae105b3ebe87d6a876af24893c3eab86a00c2659654df4568d8599cd6ef36b33e5e5d58ad17108f78813389282cf0e56a7e1745dacfb12fc2f57374f6f75c8d6dd51b1fe2b0965acfb3e55836f6ed7e574e1a45c3ccf3b60126072c51ec8342c6936087a8449ceca2665611702,274877906944,295147905179352825856⟩
def code4673 : Mask := ⟨4107,4133,0x6021381911021cc08a821444104440cb609024817285150039442089010ae164410a750908601298411241ac40c8921d600404106e700220805b849414385c0ca1a0de2025490026022020643011534294c2c8980962104040ed40208006730580301b982c20805ec1640506b30a222805b84903022dc2c89a18a20404504030922607108184242ad80c0821148061010ea70b006806900113021cc2800214ee0404d0a770a2260778059114291c2809a002a164010a240a00681398411042ad80c29a1d4e0210004740b226864104001431500c08a1de60440506510b220055001110429800820219a4024090a060b0a4877080813011d40c890192a0240d0eb40a20487298595143a9c0009215281604506f50b086831901101023002009019a8160490cd7092220172058110389420882080c064040a7100226831381950428982c88008e00244d065203084874b059114391404880044e1644406f70b282052385013021942409205641440d0425082a4815b01002423cc2ca821d8a144010cd703224867205103423982808a19001254100d70122085338180302b1c0c89a08681204804c50b226077185043420982ca920c280004804770a200847b849520039428a12118c1600c02d303004051a819114110c2480214c21414802540a0268161859524321828a881cae0644c025000226827305141433942c01a0126044,0x400000000000800000000000000001000000000000000000000000000010000008000000020000000000020000200000004040000020020000000000000000200000200080000004000020000000000000000400000002002000000000000000000000000000000000410000000000000000000800000000000000000008000000000400000008800000000000000000000000000000420080000000001200000008000400100040000000000000000000000000000000080000000400000000000002000000000400000000000088800000000000000000000080000000700000000000020040000008000000800000000000000000240080000000400000080000080c000000000800082004000000000000800000001000000800000000000000000801000000000000200000081040008000200800000000000000001020020000000000000000000000000080000044000080000000800000000200000100002000000000000400880000008004000000000000001000001000000200003000001100000008000000020000004000000100001002000000048000000044000020000000002000000000000000040000000000000000000400000000000002000100000000000802000000000000000000000080020840028000000040000000000000040000000200000000000000040⟩
def part4673_0 : List Block := expand base4673 ⟨34455967373531698137,110946670040399506599,2⟩ 40 0x3fc5c9e29864b51e9caf0a26e613af39902ee704cc349ca00dea4bf43fe5272fb65c7871395d4ea5a3088c003ea93670f0c80160290320a53ff5cece216e208b50af16135a353136a298683767cda1a01e313fdd3fe5f5531a9b70c157840bd35004b3c8f8bad8dc0d30236010a23feb3ff40752bd4d47cf168e3ffedc8ce32a796a9be6264cc860174e5f7a3fe5011ee308661c8a9812c86f84dc3fd044d666890773e027e261f23fe580538a23d75510000d108bfcbbf710ad77518521ebe0153b1cc03ff5c74f9e33bb8de5681163f046dc9bd0da189139f2ef60256a00b73ff503da3a9202f462f92be44ccb5843b9a669d8a6dd4da0160aebe73fd5ca09f9bd65544912097d0bb58b7cdf78d6850dc17120172b1a673ff3d0efc6234f1401ed3bba0fa762f8eb98342d7a7deea04bf9294d3ff58a947dd26d50d5070974189713d3c8b457d23d3c56203ed003753fd5a4b54f271f1313371282cedb847ab68fb50ef2a8da201e144f893fe55618ab26f12150e71e3b5a67e170ba7cd5fd168aa5e02637039c3ff3b5d23ee391dd8c724c29612f1d10e52bf76be6e189603e1e00ae3fd5e8e2502272c3d7930ed0db4e055cedef6a1db9e1969ffcbad0cc3fc5ca1ce4f593586217081714cb98db31bd59f3462e2c9ff788d6e13ff207d3cf581b2d19dd796e414d7b48854d99d1e1c21da02473b9b33ff5119c606796c09df94b248d08647a38fd14e2566e67a047db453d3fe45fe1c44bb5043d1d2c744a1633701e48729215d2d020418435a73fd5e2611bc6fb874d19029eb15bf3bd130a98828bfe35a00af52b1f3fe5ccb2fd3111a8fd3304bf910bc034e2f65870850c24e00f94d7ea3ff2223499585dcbacaf617ffed0089a53d267e2033dc5a02d48b76b3ff5fd766c22e2ed795d1b11add7a403941528954aced420298c71a13ff4c823215dfab73ef348df6c1bc1266033a6c2c989012034ed36453ff49f3d933cd4d06b6068f2ea33b3662088d82909b654e037f155c93fe5f072816bdcaacbb13b07ede9661d6751e6420304dfa02aebbd773ff3919727bbf099c9ed8ba660be914d2c50a86b849035a0383c51ae3fe600663e2b69792b1f04bf59bdad48fdd637b347477b60178f2b763ff251efee9e2a132bf077c3e356aceb9c1f1b366a595f201f8b7f1d3ff4ae31ac75dac506eb338b5dad0b0c127318813704eba01d843d233fe5fad0e6bb1d7a5a2f06e534876a3a929d975d01257620144de4693ff4c19f38b77dabfbd531af5fe55f6b832735d4d0269fe0346d183c3ff5988e353840175a0a10289c658f16bf1b185d647f9f20335b69453fe5cca7982edce850790b6af72535c3535b58250fcf7fe01aafe3313ff5e18a9fa0e41beea118f58c19b05d0ec4e6d9821e89a0339a1c403ff01d113af920e254255ff8709819bc8870fc15117909e00c8d0ff03ff1a37e7de2fd88ae9662d4b1635d4b626b3b4ed8b3a7601d697c5f3ff25101126b87bbc3035b90976a6d406831a9c83a1f82a0226fcf9b3fc5daa0dbefb3921b4e0b04214da683fef1f800450a02a0053d3469
def part4673_40 : List Block := expand base4673 ⟨11704399387405386478,106781077673210715311,77489242632729075143⟩ 40 0x3fd448e3b3113a1ea08d23e34680c4c91626f9b58d9619a001f288373ff52f052cba2b183af547ec2a43d45b711eb9af400e2c2031705b453fd54255f5f18a8eb73f1f89cd2cee9ec9edb3d0f65ad0202c31ed113ff0c825dd3f762ada096957576c5de3ba0f5ed5d7b651dff6e87b703ff5e732f6d9ea6034f602a7dfe326318c38182eda8860602c0ad4493fe392ef0b94e6040e4c29e48d86ecbf292e53f57b25e3e034c929313fe4098d5035907597db2f428034ab73e85badee4fc0489ff1429c3f3fd5e60fb62d55001a57020975da05d9d202283b6e46b8a0068332b23ff5334d9962655f83db3441a337a596f5773d5d984b7bdff7fdaaea3fe449a35bda99efcbb41d781f2d3df60f9f73769cd490e036e1b7c53ff45ad55451e60250701b781b97c151187617cdf4a24de03b5701d63fb6037eae05c0136ada001d3df06aa30dfe781dfb684ce0020d1ff23fe4bfaba5489ed4acdb186af55139c1b172a62ce53812201daf0ce33ff519bc9f339913b4672c436f15b7ba8c7d6978c4cad4a030f7c1723fe414666e95dc28cead34ba53f9cc87932597bac8e13c601dde027d3fd5f2fced26e4ae0f661c761b00af64148574733a21bf202635365b3ff5d982e7c0edff824f06d626a8200bdcf0d84b4f9cb2e032eba3533fc5995ad78a0a9e970e0ba90a95add431a6d4d83716efe01c2712633f7603443439ab2ef133001420c6d2f7429126e0e6932120086126753ff1f31bf560358933bc4b8bbbc45e4ba86e96c6d49ba4e0415548213fd5cba3e230c1d0bd640eef73e50702770f7640204cc3e0151589733ff427e09ac286e80aac67d3fc87d83f357c57425df669a03b7041c33ff5def2e96e7e6b304b1737588d0f8fcc1079880b9800602343666b3fd50028ca1a03cfdedf137e9508ec7ce606a7eb07f223a00c24e3343fe5f837b5aef926344b394fdf5fbef93d7c96877abf16e02084f1d43fe5d9e1b91679f1cab4126d7a1791a9f854f823f67c39e00fcf43173fa60181994491f49379045cff51ddc3aed02836d5c8c8200046d2893ff5f956edc3010eed171c8289e0b108f75424b04bea922038daf3553fd576d70cf1b6a7718708dc6f926b4b543fe71621e301a00f8f3d1b3fc5f5cdaf376c4a7ace03c691d98fd7395cf77572b705a008f5b0653ff504c7807cbf3a7777518530f7f99a62e5de5fd0d77f9ff5d6ab453ff4c462059d190c578b190f32bc994a5f4ad82d209038e03c9c30f93fe5d78db24e3953a2eb1adfb51731576f5765f7b525cb202aead02b3fe5cbcde267ce1659090674b399b20c0dee288df9ec1f200fbe29273ff545e3ec06ad266b091a5b47af66e1de2eaa7274b76ba00dae954d3fc56f8717db72ef40130c0addbc4927f04fa500b5f47ba01b508dec3fd5bc238bf21790ed8d0d1feadb4ecbb15c178ef6d710200dc6e6eb3ff5bbcf6e8928ac95ff31421dd1059c7165fa70ce347ee01442134c3fd5bf52f33f65d690c008ded2d16827a3b778b5bf49ba6009b2b4a83fc5ed569c6800016cdf04abff20136e1060a70065b26aa00dd871af
def part4673_80 : List Block := expand base4673 ⟨41375810078593081967,79039214771853238413,146509907837151057318⟩ 3 0x3fd5e4d7151d63d873c803c7780b6ceaa6f5b7b0b79395a00c6fee453fe5b489f4ddad4d441916fd030a551c2daf15cad43e7c602ad9d1ea3fe27423fefede7924ac3e7c2d755dfab267be593cd3ca1feb7c4121
def data4673 : List Block := part4673_0 ++ part4673_40 ++ part4673_80
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done4673 : checked 8183855095317 1504078878436750773241877975 110946670040399506599 167936 1024 code4673 data4673 = true := by
  decide +kernel

def base4678 : Basis := ⟨8592667203677530187900186887980569016316275,0x126e8c12cfdab26ce1e0f68699359671fc2e70d53a16203591b47d8af99eb096b16b1929cf2a00e2ea855c8e20f0ae71822f954a47f6f504e24bad833bec6c7d71de37068c711ad22b9fb3f181f123f479cafae23c8362092f4873f35e5edbad58bec1f18820cd6fd8ae218c636f9c872b824410c7670a124f6e6136794d1807c06db425f7,0x1db195067564672aa2e7c70be122306f79824300b38077b1113951df9d02cc0fbff454266546b48db54e390047f3e7b7bebb1f7cebff0277d40ad9193ce0e2c252116f70e750a56eb62818dadb37227f079b37f725d2aa0f795eff127e46abbdd83d81910aa65d9ea01b380fbb78487699ea0ac260e0692a7e384a44,0x3f22f02d465c9b749b472b85b017c2094e1219eef5700a3dca5e6e4a2f839be67d3d1474f379d866a379e0366d729da8a31a62e23f77eebc629bafe1a18e62b97ce552b3c5bdbce95ce73ca15b91d5a88ccef86d8594d87cf0968ccbcd8f5f7e90a0daf9c849bb334de2bb95aa69758b7225c27f53b89283eb8c5df5a799a08421add95e8,0x65b680a4698f3de81cfd2f9edb21bbe55dc24556599d99469c3171d7d0da99f15297c9d54beaa0c406d87d58f7f6c4fe1b66c6974aa10702599d863b4822fff5f421d95879251fd795ef12d40c04fd97fb38c3851ce5512bf183b24c58fdae073f47e8ea5c989927c23d9a48c19f95cc9085fb0de456a45f1ff6f27,274877906944,9444732965739290427392⟩
def code4678 : Mask := ⟨4101,4123,0x107874580088a6665550c055110ca0846320a768103a100c1c2025a0d42e9d14030d4808616b12fb0293e54540936dd12445293081f0b14295940eb2d0706041458cf019fc3a14134579824037b31d04b4e8c72077a2340b8a20288e36984a8613e01216b00e0eb523c740b25702bc78486a593021d432805229104825270634c86a0a32d00870f10b2060741ed0c4931a448732bd91331aa38b884140606a4316e788261245984c23636515e01048418e146c21282020af3f499017321206a9525cf2130302380a50489944040934422a8404005cc1902e5239348440f66c0178e978507b48844a04b08a06809a046eb070989820648481000828ac80414460642eb053d2105502cad041161480208b04dbe8025d4ca04f25428c882012aba1974e38482d50992b2a912068f809e0e815604d6810082c698d2996350502136010612e0a345044a8c4886f0a2c95425e0a468e005856d507665893c31028000a0e62022c1078f4be0191440008a3c66c2ccd1742aa00544f12d7e8b5508381919867008d0c283a20a644888fadb3202722935445b09b49c0c3a171da4204306c611108e20f3545136518464c00c0009ed55870543d8a99b853c2910b034dc75227d00302610d00bd028b1206e06e2041b3c7906301958e000084052d1c4875b2e44015618062a141c1e950549c80041521286945b115014a4b0219a9586c500110,0x2000000000000000000000000000000000000000400000000000000200000000000000040002000000000000000000000000000000000000000000100000000000000000000000000000000000000400000000000000000000000000100000000000000000000000000010004000000000000000040000000000000000000000000000000088000000040000010000000000000000080000000200000000000040000008000000000100000000200000000000000000000000000000000000000000000000000100000000000000001400000008800000000000000000008000000000000000000000000000000000000400000000000000000000000000000000410000000000000000001004000800000000000100000000000000000000000000000000000000000004801012040000000800000000002000000000020020000000080000000000000000004000040800000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000040080000020000004000000000000000000000000000000000000001000000000000000000000000000040002000000000000000000000082000000000000080000000000000000000000000000000042001000000400000000000000000020000000000000000000000000040⟩
def part4678_0 : List Block := expand base4678 ⟨2070747258206395148593,2931325161710575258217,2⟩ 40 0x3ff470844775b5874cf7c9161a6b4fb7f6ac15f9ca85ac0149447c75f38ff922638e540212a7f2ea1ed71f6955287e03f77bc1f1c19e4319e3ffa3fc4e436255b088d2bccb0117b477eece3081be5e6e22399f84fb65d24cff5362c6ace947f0c4e0a07eb7e809cf06cfa438f200ca7f607d5ffdb33ff21687ea9a345f5be13a438e475a4fc20bfc3ef5147b1ff8b39afc0d8ff52372eb2a50db087ada1caa5e85105b5e588a7a86d58da2171b9fef23ff4dd53e5d706b207efd88c1bbea085f828ad8668cc3cc8f924136cac0ffcc84be57777f276f2869a500dc849600f9f4e7cc233a4aa6d553ecac3ff47a86a2b0dcfe222378e1baa5e534e3099a9e81a4b6c2e90ceaf9f84ffd390b2f33994a027782069f703669d6fd073a94ed6ac41a433ba0ca03ff40d690afab448e1d328823c4e0915b748a4ee3694aeca996cc99ee74ff92f5eb1c7a49be6cdf61538d2738f4a911b1173053ea5263dcde2c283ff4a89dc46abd7a2040182c59e5de0915267eca23add3887914297173cfe9333f471264f4da8bc807ab0e2bada71276f1b8c7c68fb5d2fceffa23ff21c2275a5cc30833b8a772b64af9613f9a2f9c84d666dc9b594690e8ff52a0a4bbefb0c8babda1ddd71c6d105b967c7547e154f824295c79533fe45b22bb2da9bbf00b8860d327a6dd982d983a5c6c01d9b8a208bd624ff90442a0c9f381dd1b1e3c405c60d78210457e92e6102c4618e85b3d93fd4b9973340830514cf09067092da025bd30fd9db6eeeb698a754f1bbcff13cd255073edd4b9a8603db3e574bce9523ba72b800c2ba141073aec3ff4c62b3c63bb8c3f7e582d9086facfd3995ea64b613356f936904936cff9336ebe5c05c401ff6e94d6ba6df16e33f4596741de6afa5920237d93ff3be42cb929a52d3fd51f7b22c66ebd95c87eda043033579dd1c8a88cffcfa0e2f21673365e22a38c38010597f31b88185b5fb6d165dc33947d3ff3c2d516c04a24ad56f968bb240e1c4a8eeb0e95b576552975e520514ff91b8151de4310ed41ee3b698c22c5c1cecc22b55d03f855fda4d24c53fe3fcc10c8321c5967288dd39d1628a92cc42a96027b48699192e88b54ffc9cbb63cdc1e60b95be7d3e5cd831207bbd16ad4dabd40e37804dd813fe4b0030e83a6d17f06306e8e8e9d46ce0162d63ea957c5f872b5e9d78ff531238da7e4ecedb07a23a111b7c07c906e2e99ae4b210e001a723f53fe4f2c20e88c3ced7f8800ae266b2e26ec77c46288af443d88cb54a7d0ffc96e899bd548d9ba250a8d5a0b098dae26869eb90c62a2612f42e1ee3fa4d40ca7b6f80044d09013bd82ec2e6a427fe683208b8e179ed09f4a8ffcce93a97d41e6df926477ccd791966a4ef3d9881cab4dfe6717674ac3ff3a8e8049c4e2741f8a2e320878ebd38adfbdea2c6380f09733dc2b1cffd1eb2e5ac3274b6738458fc95591cc17c90b76890910c7e629b263c03fc4c15747c95f03bdded031125e06aebcd3cbb56e371465d8af5ac7768fe93b7bede6d47277b9b801da864d2fc03191ff74ad9417160dd8c58ae3ff4e99d8405772ab4c2200ff7b17b5aca56f956688adc75a99fd323144ffd07edeea943ac906aee2d087168aa00b20bfe8ebbe2e6e23dc19a24e
def part4678_40 : List Block := expand base4678 ⟨1282524638852571399550,2620629123036615384825,1344980167174908298143⟩ 40 0x3fe4c5bd2339acdaeee8081f55e4ca3bf772a15a184b9ba858cdbed0a04ff91eafb12b06d26d5ec01975d9d25c2c537daf8d80538ae23251b3c973ff4d3ff6ccdbb192cb6f1708c78786d0e91513dbfeebdacb97f39fb250ffca1b0ebaab0c74ecf92830bb8c9371147ce669a7a7121ae6f4297a513fe4f6c5b2935d92beeeb114d4809fb4e9626bae49bdc1dad8b9544fae4ff53d512a6f6937fc33ea02e4c7622174b74e1f8525772cde1a61d551e3ff4449e6e8a925dc6ca3a0c06b61b46f3add2facdcc4b81595c5379984ff12fef274f4594b4a3be110a99935fe0274d2ed13c871949c32fb11383fe45cbb8b8796b3555c8871bb36eade62a40295da473dacf8fd5011390ffcf81e42a707601e7f963226427c689e74552ab1acbcd4461c1e346173fe4cd21a2994063ac99a01a5feed4a5a1d7972e43458c97e8989e79e9cfe9325601a3c9819cda1407105cf5ab9019a4ef7356b5c53e0ec4a9ba03ff4afee578d6418552649290aa6167f733c615a59e86297d8d5838ef1cffd353eb67dfc3afae218223288d77535bdb0e98d660322b66b2ccab6c3fe37fb71141da737d52f124184827ec1c77f32ec45a248e5820279740cffcbef5da7dc91067bf0278f9285e67da122d8785aedc5dca5de1b43f53ff34e02e8b43841e9c11be832476e79d88a4d79cde9b4495a49b599b7cffd0ab3ecad3fe4b2ed3646546dfe246d4fda8ac032b240f2152c8b3be3fd456022360f9ae35d6985ae1bec00a9eb69b6e6f626a55182172b1520ffc1dbe1e940ea46876caa5a5db3848c7e3cdaab107a0a82a5b7d82fe03ff3af29cb198650f487b9f66b7b5567fc91513e5d74d0212915d3b6decff9358376e0b406cef2304141c5ead13d934f5fa643d1e75e0388d34e33ff2c85d285036eace747b273213d272b0dde89d2e2906174a4e83f1e94ffcf0be240a204556e4d83a7d09e1bff3275dcd88d6be8a6a68ab68c1d3ff134cb3dd43a0b7d7a8ae887745de0c3b2a54bc759cb29e7df5b3ba90ff1234cda39db7540b01e119f672950bd2d01df5554351ec634c85cc143fc4e5f164a04e05cdaf980d0376c8f351fed139dc6670c858518c9774cffd3cff5dd1641e95fad200951ef6d20e426a2a8f6421dd8e3e5374f853fc4b9a493aa1ef0541280224a72124ec07853cd9233e2d768a0bf7f644fed32ef7cf58dccd79ffe05b7dc7057c26221be92bf3e337df8792e8893ff3a54c45ad4c5983d59970a27c1e53a43b653a64eccf27d95b2f85c84ffd2b94637537fde0fb54804b5542d342c4b561367fe459568617799393fe3dd5e9807f310655208a519ada2160a65157dda81f90ac8e4c20b424ffce3c22b1850b5c7c1f26ca7680c53dfb875be703b10da26759f489a13ff08d452e276eee3be3b240010b61016fa4400e55f01190c950e58ac34ff53cc81287bff1ae7c822822a2c6e27690b4fa5b2a30b1ce397e3bbb93ff18c47b333451d8bbd42a4a5733fb13ea751c76dd2a56c784ef4f69d8fed352826dae0cf427d9c068b9284ec33db1921a76f71efede3b31b78f3ff06ad13a1730beded1aa761caa87cf98b6e33757e7285128440d18454fe939d2824ce7f6a914cc033e775716f11071e18eddc533e5f69f7f6d2
def part4678_80 : List Block := expand base4678 ⟨144509590107953342550,2817137914288910753025,4542267229898742286763⟩ 3 0xffd39ea39e5e35c58948e080e7b0c0472c1f18d9460b56636582d99e0b3fe4cb9d2c96ba506f9d48bf0f5726e865609b5de4041b4008d08af0bacff5389b223009a93d659c0a9aa728cdb30cf52198280f36da07adde1c9
def data4678 : List Block := part4678_0 ++ part4678_40 ++ part4678_80
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done4678 : checked 8183855095317 1049953488129874436903506377575 2931325161710575258217 167936 1024 code4678 data4678 = true := by
  decide +kernel

def base6768 : Basis := ⟨364879367728347296687470136030421594675,0x5f7c5f5bcedcb0fbb4887d0915a02a6169584dce8a5ad5fc33948679d1616c1c7666f83663247e204ff03f16271445b928bebf1ce895047f5c8265c28480586e0cb8ef263ca956a02e50b4c13fe0c50cf4b6f8392bc172b8ab033e4735d0d0cc8f9dee2031f13b5a2f29b0c5d74590012196c1c55f7c48fb6d58c7d91d2bb11bb34242ea6,0x5c3615b310666c6ae7692c04d84c4cad1fc484fef86cb18016709947ba0b4a332f0a9122cd695cf19af8857fc72e5663ecfba5067e23ad1a0a7af767f9b0e68860307cc39da1b66f87db2d0f64a71852edf861fcb1eb9fc707dcb1c85f6b03d5f835c59b7448ec65019b76c7b1ebb36f259b2a56c574bc94ff4ecaf57,0x5e20156e9d628087145048cb4cf22c59ca5d8562ac472fda4c3ea9eacf3b7ce5d061874faed92125ceba653a698b3a7b1b97d0879191395f76468676cd8b1e5ef3923fce4d82cc9eeacd2d802da226f0fed9e3e59dbbe31f20bec306d1b472097244ab404ac9cd31dd28504d0372eec74ec83ced0183fb1c4dee4ae17f3442ce8794b227,0x5ae5bd76e2a3f7135bb322d4fdefdba104d74c850dac5d5cc12e56e232519ec9912c10a77cba5f70cacb4656b27c89706a46779a7d989a96de47e177252680fcac1433af119acf0cf73097d84262ff8c1dad9abbbee8ef59db053fc14ef074cee7043d7b88a787f2704f5196b4c203e847db2ec16fc1bf6de3669e3b,137438953472,73786976294838206464⟩
def code6768 : Mask := ⟨4107,4133,0x2205690411042bd40421804c81440106a70a026857085050428cc2c20a19aa1444406f600084037900811000582c818008a0644c0e200b224807b8595143a0c0829214c20604d04b70122607398190102bc0200801c68105050e770a0a6831985810433d82429010a216149066409204870004902038942881211680204c0e35080060721850430195c2001a1d48105400ab70b2a0856b8190241b50040080c861404d0c600b204817b8111303a582c89a0da21200802820a2220778810134205c2c0101ca00454402e702226831205052019c02081a058a06409027603006031b8410202bd80088a19ce040400e850b286071a018024104428012188e141400ee40202285198104101ac8288121cea121490ec3090a606698494243b080c89a01ea1404d0af501200855a858104120c0c08209461440d0e1503226054880903439dc040080c800604d02420922081698490102bc80080a05e60004d0cb608202035a05903419502881a1cce1644d0ce3012a68579858030005c2889818641404d06d608026024b8111343a9c0c88000801200d0ca70a0a403110405343bd40481a1d0e1050d0a610b204073a05903032cc0820014ce00441025709282865a01141031942ca10096e144480cd409202074a80101423dc248121de612505065501222077a04900008182021218ce0000102b308224854b841110285c2801a0026104,0x400080000000000000000000000000010000000000000000000000010000000000000000000000000000000000000004000000000000000000401000000000000000000000000000000400000000000000000000000000004000000000000000800000000000000000040000000000080040000000000410000000000000000280000000000000000000404100000006000000000000002000000000010080000100000000000000000000000000000000201000000000000000000000000000000000000000000410000000040000000000000000000000000000044008000400000000000000020000001000000000000044000000800000000000000000002000000000000000080000000000000000000000000000000000000000000002000000000000000000000002000200000020800080002004001000000000000000020000200110000000000000040200000000000000000000000000000000000000002040001000204000400000000000000000008000000000100000200000000000000000004000001400120000000000000000014000000000001000000000200800100000000800000000000001000000100800000000000008000000000000212000000208010000000000000000000020400000000200008000020000000002010000010000400000000000400000000000000000000000⟩
def part6768_0 : List Block := expand base6768 ⟨36208498777434646353,19101815822804576937,2⟩ 40 0x3ff3f2221448e56b6ad4d2f912236858e61f62a37990cc187dd0ba0ffc7b04b81aaf394feb243b51a90b4ee65065541c762500252da4f3fe29898ae1e5133d7f86751c6b3c3b4fa158622134a0c0185995acffcfa5cbbc77cb31ac51c5645bf0204195fa80c0301cafd8e7e9503ff397f8b5ffac0034fc2685502db45e42068522e3764c077f42f58ffc2c11e520bc884a3639dcc0697f16c09f598123b1df054fc935e3ff232789b753c11d9fcc39b96c871a87be785749ce21405ee421f4ff104c191bdf1f1973d0a573782e95bc228a313cc3ea2fec6c03523fe40aed65a7452fd378244f33940edfea1b8cd0d5c663fce2bd304ff106b0189e44e2f2350114d3d567aaff249fd3a7e1890057507463ff404e5431f5eef893c53ff0d43722b0f7d7dac0dca84090f4df24ff4fe847be19b062203124d69a6aaadcf68a83f6fe0c2fc94bf7883fe3c94e610b109f0d1025a963c656361d5f742afd456409015f024ffce6bb1031020606140fc0ab387d6ce7195cc57748df0381a6fff3ff314753dcbb1bf8c0c47d6d0e62daeaafa8070d63c74070ce5218ff90845e06296806809164197bdf9fd01cc5c17a15f2703374d83c3ff07c78065ce637b03518a2797ccba362d3b2b98d72cbf017d9870fe900cf6e0340b6e5e50284a20271e367e3eea62c8546f8da310c13ff3bbb4b704ec3109d01d7f0387cef5132b7ad492defc09491f120ff8f121aeade8cae81908b6d0123a92ba1660121d531900ac3cabd3ff42446eb7f1fa9577c0d1e0161d788137e826453ad2c0906a1a30ff507dffa7eee5fcb8000837878c41a9673602c317659004f37f833fe3b8979e3e29b9efc477de474dc2c580d692f92c7adbfb0609230ffcec67ea3bde1ada4e13fc22c9695e79f75ef67780c50303b69693ff1e3bbee4137a95b0d4ec5a78cc450ba3ac8fd415c7be4db072f8ff0f7767b4e6307ec2d0478e7ef066358f29f0c688be100b70afc63ff3ddd3106d2a3c2c249f51e7e0e69a187d7ac82239dc0b041adb8ff8f1b24f667323898b23823b48c8cb2fb4da6bff234703a4a842c3fc3ee84e2dfac857ef42e15479f46468e9985693fbd2bfeb396650ffcfe77c4b59a31466d211bbaebb3a6f55d5c982cde7b040ee64763fd36a0d70979f13cb6c51e2f6273ffa0def98c53f917bf5eacf588ffce28e19fed010d0431bfd0809aedcc490d86b0e507f0539620fd3fc40550f0fac1fa1fc00955c942a536b1e98250411abc000066f64ffd06aed06d9ae71823046c22db821ed0b1a0b597fb0f01941397c3ff34bab55a7a66b25e8667b82bf2d558f0d8d204c48dc03e4c7a38ff4d9149ba5058c36f311a3bebd3f3694e14d8381e943099020c923ff3e5f48d7e5bc43d3c0ff76a65092878ff800434943c08040b690fe90901bd2cc5204129001ff6f6dc756c0660e960bb0cff988e3613ff259cc662c0720bcac8897551175043ece8f474b2b5c010330ad8ffc380cbf58738c39f64595a1f8ffed477960252fe44b01a013f88
def part6768_40 : List Block := expand base6768 ⟨15202201960449631775,18196940607708650165,2220120501995554438⟩ 40 0x3ff3ea40afe799b23bfc58bb73383d78daa27a555a1c340d68903c8ffcea69c77eb703192f125ef2a23007c39863bdcfcad2ffe6a27813ff2e555e3102ad1d2a4634b9fefaf4d0c567f1358b4fc08ead3d78ffcf74e7546be3d0f203d2a3b83f4699746dd0d41050303d8a09ef3fd40e2a932ef8eadf24164198dfa15153f6776ea04c0c0601afd68ffc866378919896f13946746923c7ce8920a2713518f70142dd5363ff38539f0e6303bb89cebb583a570864cba4c1cb4794c1ff56cf78ff0ef60d1ecffee3a83089cfdf3dcd9e9139385ff4561065a47b423fc3e18481a9be1000541b7293f4c3b8db1b555bd2e1a415bb6eb3cfe50759f6635ceacc7700c76db5c772c3499f1ee741ff0077f40263fe40049d1f36230ff606f38fd717f44ff4b537fa319ac190af9524ff8654500b92923cb682d3a58229b12f5d755b745050f062fb5b6c3ff227485bd337b343fcbc8c49ae0e4bb57b9d92fe3683f7a0e7634fed06fa9202f90ae0170119bce2cbee87d69d08eb351901a274c063fc4184ef628f4c8d6dc0332307e206148d17f956f7d240177c1aecff8faff6427972a484d211cdeb14742ee4a9c37881cd7033f217043fd3d34583003c1244c43bdf20bc530a15665435a1cc6417ab44208ffcf1242ab0a649ee090776f4d584c8a48fe0376b1999017d021bb3ff40b0acf106b772cbcb71857a0351a0f726b739ba64c14d14d2f8ffc8a1cc74a1ed7d2d72687def1a87ee9cf9b96d31d1d048af02623ff0e8783debc23360ecde6e0c21595bcf33c2cd4dbdcbe4de4a824ffcc7d93f382ccd07aa109080adcccee3e3e30cc32eaf010b14b323fc3f2d7a3d890cb6cdc0de30d2e86d28eb794b5578243f6c45c224ffc8daab8921568ff6920bd58e4fba7bfcc9be9b997450445af9d63ff249edd29e484a5ac49bf65ba1c384b6517ff79eefc407fe03fb4ffd05631c3642d4650332414272cec45066950d3ddb0706ede5e203fe32c9d7f1d37920bd050eae484f18ce65d8a3914e75bfe9093264ffcdc3b3033b496da402e8108a12717e92c680b8f037efdb7ad7f43fe3d128915ebadd271c22f37efb87db4f997def8e549c03dc92578ff8ff195f3bd30738c91a1a1a7c062b9880d87a36748f04bea44993ff123e0eed3329ea6e8ca8f58ae1108e92d562c6aab141becb3d14fecfd17c7de152c4adb03d3d6a0961641969d5bd798130170ad3583ff413498bdf24f6ca7c1614b8353275750e7eb93f24fc0a6747ea8ffcbf7123b4a38abebe21e641da653efb99dc1c4bc8cb0431448113ff28aefb663aafae54096a4460e82406f817604f5629c0a927b908ff8f88f9835ec69503914640bbe6210ba1de889269e84fc8991f1b3ff1b92b13d005c42628b12cb717b8192ecb98c2144133fce5a7004ffc797ad3def1356fb02a82ca1782c368bedb001438f30467a41ce3fc3e9145a99fb3443ec1e8bd179c99280e95be575ec3c12fdf6814ffcd20982c42cd16f24116183c0fa001baee06af4c047027843094
def part6768_80 : List Block := expand base6768 ⟨6393830781369244322,18054979258441043711,6083534743983504457⟩ 3 0xff4f1e3d739c6d323e90b9267ada0b5173fd7c03b072b0482bf7933fe2a8134151481ab4b07a6d9b0d2631eed54f879e96dc1ca236e90ff4f706c11574be28e5049b540bbb6632b7e09a2cd63700606e115
def data6768 : List Block := part6768_0 ++ part6768_40 ++ part6768_80
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done6768 : checked 8183855095317 44585267392764579114772775 19101815822804576938 167936 1024 code6768 data6768 = true := by
  decide +kernel

def base6765 : Basis := ⟨1446962299727565859754504859385278558795,0x1442f975bee6c094ef77e7b5f2bb907c49607d54a7a9bb3ee0511c445b53d8555adb636c5316cb6a186e157082f339347c6f4ae69351ccf057589cd11c12f48688942522e9f004d4780c53cc6daa4ff67edac5bd930cbf97800ccc8f5b98ad869e27d9f50fe80df292708332c706602fbfb88b9e50475c87dbe61e9c3b13ea548a32cf374,0x9d363aea1996a6b097fab8c04664657fcd3ba122fd2ba6a2189d223f0d219cfea9f046b0af4306230377477172a96ad1f01f9f6c4f3c4832539f890b723d5236f935ee593b6c54308a5e4d677a2f177eca6cc2f92d1e21f3124199963d1697ebc78404b3ae29d2476916aabbb0cf33444b7c3272dceb3d682e4cbffd,0x81112a43d269ff6a589577b2e4f91e8c627a6eb558768eb4fc90270265de069a0083ed282bcf2d08cb62b92197a3387033e882d3a292e57541c472e7c4df331cdda817d9b5456a358de5923f836bf3fb136e7248e3c325c010194090ee4f20c46eb2c32ad84c8c5c87784e09efc86992479e64f7198c707bc8ea7c827cf08eb479e57649,0x3e9718e2f7702f04d3b0c7a9c17119386e797ffbe5c59ca6eaf0fb24d5346edf67bfe08f6ebd15e17287bb562186a32698f43d05d8d831481a9278c6cf2520aaeefafb2dbdbbd25f8b2f3c1ad43067bfdb18a9098ec9b3012fb094a875bf966f0ab5e24c1b4147adf35b67e24c27727c4aa3d99a14754d426694375d,17179869184,147573952589676412928⟩
def code6765 : Mask := ⟨4101,4123,0x56282a9e629524db4a33043ff611c2d28e1a50c0c4621907d01006504ba1211fc6605b60b19c0c44936dd50c9083014d31d3204b9c0912c309889548184008564a2d96707026e87176e80c12ec2822239516100c88681486888525c1d7108c917228800228808ceb6aa29743f010245b4286d2707880b9816241571404a80645c48000646801510ae0205c985c29209a311f88805d670ec7200141040a3285e6196134d80ab4e7f594534897024080b017b07b30af05513760200e4c604623e991982421728115422530e486a246838fc210875a4c80d001124049a61821d33fcd421612920970022b209768413203d981b01dc03820a30168813020361422b418a027d10842896492ca063228285c0925c9044c22d168a21c6860252208b25299d207c1090a4488c3b6e284228443204f582c83002009842409c33301961a20eec4c9a88136482ed2823292b48a7aa1241b87b042301165c45e81b1889e2d48c01e8b07110b2f65b288e1dfb8249401d8a51524929c7d06e2702416009a40a052828a8809e8982132dbb11e26244060c908e350e840991e201d498651a1584030c0316468c0ea094d0006a8c884d828a02e8984acf51004088e820886174b2a058440c01247230312b9114602587f107026daa0062421bc432489132c2037aa54031845122211e058a7ab6010218d2c58b69184c72481000b2e4d63491ed0f38,0x400002000000000000080000000000800000000000000000000000000000000000004000000000020000000000010100000001000000400001000000000000000000000000200100000000000000000000000000000000000000000000000000000000002000000000000000000000204000000000000000000040000002000000000010000000004001000000002200000010000000800000000000100000000004004800000000000000000002002000800010000000008000000000002000000000000020000000000004400000000000000000420000000000000000000000000000000002500000000100000000000002010000000004000000000000010000000400000001000000000000000000000000000004000000000000000000000000000000008000010100000000000000000000000000400400000000000000000000000000001000000000000000000800010000000000000000000000200000800008000000000000000000000000000008001000000000002000000000000000200010000000000000000004080000000800000000000008000001000000000000000040000000000000000008000000900000000000400000000000000001000000220000000000000010000000004000020000000040000000000000000004000000000000⟩
def part6765_0 : List Block := expand base6765 ⟨27999226845966181617,38038957658268790419,2⟩ 40 0x3fc40196eb46a5c3e956041f7e133b7a7ea3df7ccd0f98944305c8fed0561caa599398d84825231ab311bedd8f352a1640e8752b3383fe33e3cff3bf1fb45e630d54d9592d61de1dcee53e98ab0e9e0f4ff8cfb202dd35c36b6916f2aa264921f750373d7f2d96cedc65653ff40b7330e906a8bb8a0cd3504fc3638d80a6d46fc55baf405570ff4ed63eca07af1c5f70439e0fab9fcc735d8c4f1ee522cac38593fd4029bb1f20c84542a1e204325011edbd0b3ed1052d70fd0c838ffc7d3846543e6db9bc1396143023989eaf5be9b08e7276710e833ff1e02ebb74b7a4dcc46400f12513ea1003e603becf7d9132d2f4fe507c2559b935c74d080b6ba40514c868ba4b36924aa59c2098e3fd3faddc11a232e81820af2e64f709e0eabdc86be16a983ddcc94ffc206a5d00a697056ea041c5d4152d279a24b35197e336ea82723ff36c8f368e01c812c62bfec1c559c3eca4e8313d293d85266b08ff10462bb8a2e4569bb821a797d7d12e4b29852d3105a1f0060193fe41f54856eb8abee16013c4fc82d2723d8a34f90055ab095ecb0ffceea2c312ba795cd30c070adfb2182117d7a810f8ab6d08bcf93fd38045192f6c8d770215daeddb48a308fb91087908da672609c0ff8d8592bd78af7f3d38820fdfffcaae1c56839976ef2b0708fae3f941f24aa8fff37926a006fc852fee348895f2d4dff5824319e58ff50798e7322c7f9d7b805d020e9c2c0598985c8cacc6524ef0f03fd417fdbb524837ac520d73196ad3a19a8b65b935adf867566250ff8c5000b7519508d98958866893d0e2f1536fb37ae36d0f818e73fe34efba4b918349f546397d069fb14fbbadc13aec7fb566476d4ff4fedda5737145b4a5855859275bac0d8aa76b65266648852f503fd3f97a787cec0d5fce21fa43121c653ba4a77798341890e606b0ff8fe19434c818ce679852923de2221e6bd69dd1dadb25bef4f6e3fe36ada067d4267527a261f700b9bc937d4deb88a498b0ee368f4ffcc10aadd9bffa62c816b77329b41b927e3b87a3bec6c8f3b3ee3fe3b90025bfd09ddb2a1a4e3aa3dbd79ef15ccd2bceba2d54f204ffd06110387d580605e00a4245f789f956f9927a71ffaec2e7f1f3ff2d6f82160eb97bfcc6646986a16ab8db5edb131efea3a78689cffcabea953f0cf8a9191b63e23a909062f298bcbd51af1c0c99e33fe40f7d33853733d8e616860004c8077c459a0130558a8328d4c8ffcc0b7f729bf5d74408b46dc2272bed6e85a7f3b7bcebc089c5c3fe3a5f5b3a1a493a80e1c55cd74f20917f8e75fa150aa81cf81b4ff8fa7658ffd4bdcb3783a7951363173f91e70ff2f20282c4660e3fe3e32cb3a861d75ce20ba92093be7ac60a65a89438b9cdbd5a08ffc83927c05fd0b169a936e1b0b61918155f6e2b1d00716fbb9653ff3320b5a416de9f2563cbdc027b3feeeeeae6670740aad67d318ff4b9ee07c4f9b094e98c3dcb46d5b9d1c1985c5dd0fe4dbb7990
def part6765_40 : List Block := expand base6765 ⟨1188378885988416143,36950756912022025387,68668220479489247182⟩ 40 0x3ff2ce120907c8e38aaa462065825a8194a6dde2cbd7ce64150744ff8b512df5a85989faf0b69ebd7afeec6947b9dab5eba4697511d3fd3e1a1edabcf19d6200b8352dda2e4ea9d661241fe285d37b29cffc3187d625cd72b58925868989e997890e333223e2a3c4437dbd3fe332819702c8c717e81f0d346f5f6f6840e52489e29986358990ffd024dec98951ea9728392a2003c7e1a0098fe7dd6befca74b2a3ff4070d768f2e373a9a0fbd35cf5044a764639ca6141be974f7e4ffd07bc41762ae470d0801b132a0400eb74e918d499eeed3a50303fe3f2d449f1cdac45fa25f86b47bed05c6b96c32b7f2ac0413918ffc21f8c953be786fea9e12b71ce270b37196bb24e49b2e18025f3ff1f5abd494d76ac45c9898fe0c9791d6fe73cd2561eae3e5024cffcbb431510043b413b1192bba980c96a44f8ebc7d17f0f063d4e3fe3ea76a0ff10b4e8e25259aba3db749b8df42043fd78e2a4f060ff50416efbb0fb29c4b80cce1560ff8b5fb58ab5fb74e43f0e83e3fa419541cb7bc54c80a018881d1e068574bd7f4a1b038e7ac6618ffc7ae174d6e7d6b61c974a84bfeb5393d37d2026db6ed9cf0e203fe32c3ae706431638e61f5167024fb654565b58c7c86a2f313164ffcd403ec4d63df820d106dec53e49b4fd71a970aac1f2ccb5d423fe3b3be016a35848c522269aafd650af1d8e528d101f9612617dcfe907bb63c060f359358027f46d67472ceee7f279009a0cbe46be3ff4100b84fe781edaee11196554d47e281867e057c75be192d96cff4ee358b7b3bb0eb6183d7bc65ee78997a28560aa51e5cdecd223ff413b06632b80746562af2675680cb9bc4a8f21e937b3c7a3930ff90631563fe9b6a888807fc3bfd8d7b08be8776910ae6eba89543ff3118aa8d8b6d667beb498bc957b12639bb30657b46c206fcd78ffc9d76533bdabe00f6993e076db8b5bb5bb770e0e5e35c09dc6f3ff358f3afe93bd07d8e380976c0529698baa8b0b6dc1b61472db8ffc7632a83f6cfb061f29a794e2a068ed2cd21fea0743e70164bf3fc3d3944082c13bffa009f9d01c9634032d6a66ef98579c9841c4ffcb069b6cf5a29fdf70e7c70b6378c578e778fceb3677bc947313ff28673fce6703d36de34b50abee25b03c0a418d125cd88130cf8ff0ff5e022ae52ed44b843ab1bf7ae6845cb3301e5a82aab684ab3fd34b20a2f4f1ac89521ad7685640b09f46bc6e8e6b161cbd72d0ff8fca5929933169a2d816f927b4f393540e89fd5ef96aa13d81e3ff3a290b5e8c212f1043148b8e681d96a4865eb862bbc346d2c90ffcf9465c5460986a5a9631fe7b747773fb35a4d4cb3f1f0f427a3fe2a38f88fcb84b0bea49ecdc93aa5e11b0f51bf75918e71b495cff8c0b4467ea20224328a94d4d80466b75c65e520a8c2d465d19a3ff2053b491c923663da4d652e7e6d2e1d726bc49da1bb3f8b36ecffd0677ad63ead6f3838075031e776cf5f828cd9cad52c9ac1b96
def part6765_80 : List Block := expand base6765 ⟨20212601569793168027,25871214498926413141,38473155342865796182⟩ 3 0xffca5bebccde704b887915f48ab672b727c69f525a69f1a7fcdac3ff39253f264b0a1be305f7bcf9a8fdd9152de1632755bf781cb10ffcaf67c4436a3acff1a74d57af4bbf11d4f6059730179ece860a
def data6765 : List Block := part6765_0 ++ part6765_40 ++ part6765_80
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done6765 : checked 8183855095317 176806930581597506005223135 38038957658268790419 167936 1024 code6765 data6765 = true := by
  decide +kernel

def base6767 : Basis := ⟨30517439260953298542472914353158341961755,0x8739d584835ed8871a52dacb516240c6c8859f5e74370a3c5086bc3ed1a6bc730c2e178a930869d758f649388d53e0378e5de45747169737b85dcb5c4877f0e98b1c7504ae2167ff14b5d2294267232c65372678463bcd33d0d901ac410dfb0be2c663bb5df4cb674296bda050364590a679080a1b7429470ed240df68e5ec6a420fd1cba5,0xe477d5fdfe45d6fe65a0b6f3a67fecfb8ef28a84e2bb6323ffd1e0d619ba4e56af03af3f7f217d4f279884d492f5abc45efc6023ba5288f41c5cb1ef60d6974e7c6ac1d4e130925629b92a371891975d9259fa5e8d048cbd465d481ca7a6460c3c3479fa634401f36fd2f83f3c7079c8a5a5f505c32711f91f0bac86a,0x12f1b2c06db30e46fc6cf96982191069beddfd69d7365530a6c8a54ce748331a93da712fccfebd987863fbab14cbcea36ad20fdb812baccc7c38267d8e96de2df9076c8af92b425fc3e76dfb61aecda3f6e46e703ba268554f00beacb8c7c26a5464ff9d510e7767870704b8ca35aef2f53fc323b84cffb7c8789536160611e71bb86089c,0x2001b4bde4ad421ba189830253150167257aad02b99c811cf3a4e298b9cf2bf5557ad2234fcb32189b5ecd730176a0ff83c448dba12ddabdaebf58b44b1997299a946abf0e3fe19d6e3482f05c3cb893b4e9af009bc0de74920985ff19cb3c183523ccedcdb1a14968744b4b04b2a2348308c5e5bc379fa2eeba068b,2199023255552,590295810358705651712⟩
def code6767 : Mask := ⟨4101,4123,0x11212a20d12bb88820b228010e882284614594cde020b91d54200c240443188032033281400a0c7058c90c1e0d8ffc8d14f160a80171300a2a222e200442d6c862dcbe80169e1c4d081039665b7b10100a26de5310588810188e1a596532971399826400000e8e15262917c98041090543642e0d477e82c04401441b430244730900100820068816300d94511c40858cd641a8220a616004d1953a450584072048061497e0f60b29a64a0e002209245917980810309129583505a03897b1314cb84207e690a135917b325b08819243f5084015834c1b1c02523429c00a271009781633032205254091b05618007101d59408ca8e42000082711d4adc951470e00216860b4b770b992edc1c3990241488120212c3aa92616195793cdd2019004930d28d73facc081104f10c010175b4070418064810f2020970756c22c20231202c00201610b80651582012d05ac6a24c0a19a322410a62080074434364b05415084030d00dd6594191c327e5c04c0b202064c4b040c06ce1d1608d0462ba8049f71d22944a8c1a20081709903618a51efbc895e2ef108b086a47232401418a852cfc870ab89140202005820b32d4002e4046d1446003039a44c0e0018c892d56d2282e0964e0166125a8606936a10b48302e005380091049082491db101000033b38016418091529093013e3c38666272204e1c1d49c4c1a0c818524425731362,0x200000000000000001000000000000000000000000000800000000000000000000000000040000000000000000000000000000000000000000000000000400002000000000000000000100000100000810000400020001000800800000000001000000000000000004000800000000080000000400100000000020200000000000000000000000000000010000000000000000000000000000000000000000020000000000010000000000000000000000000000400000000000000000004000000000000000000080000100000000200000020001000000000000000004800000000010000000000000000000000100000000000000000000808000008006001400000000200000000000000200001002000000001000000000000000200002040000000000001000000200000000000000000000100000000000000000000800800020000100000d0000000000000040040800000000000000000000000000000000001000000000004010000000000000000000000000000000000000000000000000000040000000000000000000840000000000000000000000000000000000008000040010000004080000004000000009008200004000000000000000000000000000028000000000000000002000004000000000000002084000000000000040002000000000000000000000100002000000801000040000000000040⟩
def part6767_0 : List Block := expand base6767 ⟨70649839226831515033,174692413289625427117,2⟩ 40 0x3fb4ba4a6be9f93fecda805a5ca3fc468990ca21ef190b14ffdad2ae983ff4a4650825d0086d9181259fc5c5dc064a360613f2cfcb000793ffaa3fb48d7cbd6afd6979e68269eafc4ad6bfd22b4ee5b8a71efe894aac673ff49de0e1dcb8c716aa01618af4efce22ca05f8d70585d50012ffc7e33fe4adc29ccd0a72c3c801010086b490c41c960f9cc3092efff31f7a073ff12e5b3365dec80f699fa923a98c8dd8388d4f45b354bd00d1aabf653fe2dd81571d44f3765317b9d9b9826110142e7b3c47feb4ff7e718fab3fb4a80729cd32b6776401cc3bec18c633b0e70e32df89b6fed1cd2b403fe27076c6eb57f7722292fe12aab4b0db0d29b218d4977d005e7f2ac43ff4901dfb520a0f026a85de0a2a8ac57c8f0de931a7eb9d002646ff293fa4b0d95bb5ee1fca9f00e9302ed38ce0328d933696d3b1007a62d7b13ff176506229ed3c15072789f212a199d37c1ed99fcad71eff189faad43fe337127d6de70e556b12f511a9972facb095cb6d425ac300415c85f43ff486f0549f8b4423578ba82538a46b23a65998351925ed00822f10c43fe47360fabe1eccca068249bbdbd714b6c8f5eb47e8237b001da5b0813ff49863c044ba87fb27826bef2f8b2e149b95e61acdaa7d0027962f9d3fe45ad78bd13025576c834e118e158dc239ba0d597a41c2fff95036a73ff46ac01aed76309a06096de3adfc8b3fd97e2dbe4c3156ffddf552533ff3dbabd15e657d051989c25ea5d2893a68a5beac662ce70056586ae03fe377d9ada92f3aa5510cc776d75ca6215635eac2e6ee3b001f8b10503ff44b4ec42b78c64886216f6a42860cd62335236167756301014b455f3fc46eed67c959e6069084842caa60101236966de7f03c46ff865dc59f3ff3a62c4955f0f50df89a3af45153815258ce155f054bbefff331b2173ff4954fc1a1047be3e790dc89c86569f805c5b39874ea7f006619d53a3fe3e2bf17acafd8bed40a9a45d1662e4d7af531fe1a39cb00ebbd0b6b3fd30365858f4c7f01578f486b3fab5c8cff3577707180ab009ce3d6a63fe48757d5c3e27369a18605c9ff242b169fd9dd7d27b773002ca8db873ff3a219ccff5709b0341d13b32488753ff2d5f6645ce25b00193e75673ff497412eb99c1e945c9e4e58ff7db19bada5e9257ef431002acb19273fe497362b19c4eed0638b3840cd2cda57f4fa12d0fb4590fff0a0c2c23fd4b295c67154a79fc483fca9dcafcded451e73a2de01aaff81a579893fc4386fc6dd1006fe44854bb62b237d86efa73fad38fb7efe9b0a42e33fe4b8e0d12c683c14f7802a73cfec36bcdc3e021d953af700036f29973ff3fc69cf31418e5d6c8997cc54b7e5053a060af2511384ffffadbd7d3fe4bb98825735099e49802b621dc71e4e364a0125babf8b000657907b3fd47dcf8c6f8e1a32bb04c5aeb49792bfd39615d9ed828cffeaa4b71f3ff46c8c73026f205369157a889d34953d79ee6e92f123e0ff91405d153ff3b760730e8def5b900dba5f6773e1c1e815b754aac7b7005c42a5df3ff2f81366a251398ad799af42ccbd6ca1a5164666b90fceffbc9e60573ff3ca5dc80b781253069b95d5502c79c68f0e0005c11f8b000ab30a3b
def part6767_40 : List Block := expand base6767 ⟨1627814866295350322,174421273173645318581,58150793064891214777⟩ 40 0x3ff492991ffaf1b6909019f1d6faa33a844d3deddc01b2c500232169d13fc4aa9088f8da8429a486bec7661df102b66b02a111bb12fee04f670d3ff1cc98e4f1e1b4a50698f99569e803ae71392bb1fc765100fba20b9a3fd424c7a8afb6e06d7084e0593e410c2220c5a7e585686300672a51303fe4606480292dfc45f6846b196257cc42ef99f1e28423410014f52eea3fe48652c5047aa4cc048cd209e0ddd4936936d872af1fc8ff121ed17b3ff1a101020ad54e7d7e9aeccc42e46f9c5789c5cc40f92f004c677cf53ff420225a246615b04b982a6cba5eeac17669905ab5b473008823178d3fc4943e4fa0f3f308510316511c0c5829759e4ba8173b28ffad56d7033fd42035e7a06d208aa78b2e1130ff4264b6f95b10ec71d900bd53cb6a3ff3178c10b456ad7c1f950ac6ff99d21be0f6a76976e7a6ff4f66f9763fe2d1c87a4b163b778b91d670ee904b2d8e0af3cd6b0bdafef5d5b23b3ff283c479f97b2adfcc9200ea506a8f75f579af055916ab00665f70313fd40e1b6382e51a42490c5d7e9a91ca01aeb51ba3c912d701036724033ff10878bfd1c2277d22a4060c41381f219eb5968caf9d71008751e7a73ff33ad60cd5670bc4a519d52bb5fb24f2c7659007e599af008bbfdfa43fe4298d01e7debed37808e967f22219349d065186bc44d0ffac3e9e3b3fe42c6e9a799658d4cc07c42589362e9992fdbac6506b3100550f16713ff30c1237e791ebe1b0954fa87e294ae539096cc9f9d26100b2b200f23fd424dc7d451c89de5b85fda49f0bcbe1ebde779952499cff7d46c91f3ff461719610474ae0dc0547107867e9b44c95d351879251003e751f933fd462d09b92964dd2a28348432e27e12cfc7a6a5f744a2aff8c02f7c93fe3d0c969e296f6be4f88208746fb616e7a49c5244ba19f004851befb3fe3fa423071d1a2786c8f80ab664343a4ee896182b2867700b6e4b4f33ff33c009584869c4b66980289e25d02b2764a981fa9f216ff5f36e54f3ff0df9b116962c9970ba6169e070584c7337a1b162d0766fff019c5673fe4bb8f471f8a883c2e803d0c8f3b78de7f6a00f304b1ef00043b85813ff47c66ab923fa734678beb8019a7421c8819adcfb41edb0066ac53613ff47002c138229025de840d1324f813b234fa1d440c602cffeb1ac9e43ff25495f45c6d750fdb9561756a5556f6a7adea746c2a13002216fc0a3fd4b166516b71aeae220446fa3efb0ea523fdd8cbb840b7002f58f0f23fe471ea323bbc538f2289361f6a6bbfe23989ad5af4d4d700628c31a53ff393690254cf87f1ae13987ebd65d907ec9d320de1a90b00efd5a0183fe3994bd637f40abe018acbe95068486fba6a2d1acfa2baffd20cda3d3fd4ae8ce73597f3cbeb82d1c55a07ffed463a11bb4e4a62fff05e0c5f3fe470e661027f1705698af23926418f18966a3d7402ea30ffc138a8e63fa4b4970e2135be4d7a80e242b26354a16625739874c855009dce29bf3ff19fdb85f3afad907c1e0689893ae6e0dfd5d72fb1efe10039ef78c73ff4aa75cb70ab1b7fa3043d8eb69b73e3368615cd6fbab4fff30409ab3ff0c750a3a254cd1b4da81bf7125471feb889cc1e4cbea3004a9ad613
def part6767_80 : List Block := expand base6767 ⟨119648748307465966415,168700971716939948320,17195511292993150837⟩ 3 0x3fe3b0155d0789c79ac80917e63bc49cbcc8d5c3c8626d97004a68434c3ff18e02070bb6f35824af3187c30f4c10c75a7e3988d8beff8170527b3ff401fd66990bebf1eb114089289583a7e57df6cf485db100161815c3
def data6767 : List Block := part6767_0 ++ part6767_40 ++ part6767_80
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done6767 : checked 8183855095317 3728980890487188128810396015 174692413289625427117 167936 1024 code6767 data6767 = true := by
  decide +kernel

def base6763 : Basis := ⟨31009350387636260738131748094838640657475,0x9b4cbe7dc8458c988243d83b980a6662b7a26aec9bb03ad2c537a29db864530db69e7536e6c113eefa4a5539d489b1694a8fe3b1e46b13fc81651c02ca6d4e3a3135a03a0c3866f51b27fa8eaec66580579095ec4b03850d19095bf0c3a00d099fb55326fe819e520c4facd323f3d04d6741a67522ad380634602e01e2cd502a6132c519f,0x1044b45e497a9a64d6d1a75fcbd035d77ddf2f38696b950cd4870522ae6c036d880818b9c1f8d12cb08432dd59e5fedc19a859e1a9d18b556fe4b1e9d6170faf5dd9a5f80739e85451aae5dc5ea9a88e4e394f87351f42add3406f4241f41cfdf2199fbd792ba8ad4892974d4352ef68ecaa6f006d63583c46eda0bfd,0x1102b2fa14c03533f5aeeba1d3eaa4667ca89bd056fd089d4fb18a36edb393d6a4554d01d04408da01481c709f2927c41388b27d773f9a539034a07b7151a8f7953334a46693f9ca804f36d117c322d3d2eef29982bf8d99e75177dd6024ed7e2c23fdf3870d89977ba98ca23111c6dd53266bf139448e5b75df2509f3471105047c8e2cc,0x1c82cd11220862d181c111adec1c13165030b2a6a10bf56314763cbe5017e27dee25e19a9eb2cbe23f7be278e135dfe8ded8832c530302c50f64f0c45d9bda9629d37937792bca7b153de9e18fd18f06f266cc0528cee8c2ef82169e6d85d50227048de6ed18f6a07bbad86488e60cd51532912fdb22d28e309c9543,137438953472,590295810358705651712⟩
def code6763 : Mask := ⟨4101,4123,0x1b1118425d898cc818010d80488a22aae964c351f9d428b68004f29a468a2a5d30e22a4009142380455c89645625300219a696f2ee10c211241c07450944ac0b080282769649059390c36312e543d74005809dd28336624ba6040d6802532090e8c83101c03d066f2d900364835853006c802e0e05a8aba564444e55078a6000203a826c8c400a804400565107a0b0140634200209123709e2d28074cb961618031119e523500a05412b25c12a008042656341651a2bc8084b900770ac2c13220b16825488190be1c02d5d087fa43cc564cb0150cae298330100c981a034c84ca87a8ce8001e94cb338a101d04d885a6a4a1080118345c2a619816208980294139099d11214238721808084930d491608958063362a2a00004733601c6162d244006363239c050b84213c273ca97121721845a091096494c99051d800c11a9a28a108122203640def8d618b5018160900b18008b00521360b8bc411e0b8206092089323cd8cc4c011891802f55da989480197f95ae6968720024b83d30f42193856102284de452204a11a1609f8844ea2505a412f0aa41811438a09c4524dcc03e8790004805a24641b767e64400224a9518dd014b80b1301fdb74e2ec6423264600b2a48b36bda314a1f10988a0613c15588c6203ca0f9b8104637e6247a89320a0548202c18d0c14310681412010d2c4c02c342009408140051302608102130c,0x200000400000000000000000000000000000000000000000000000000000004000000010000000000000000000000000000000000000000000000080000080000000000000000000004200000000000000000000000880200000000000100000000000000000800000000000000000000000000000000800000000000000008000000000000000000000000000a000000000000000000000000000000000020000000400000000000000000000000000010000010000000000200400000000000000000000400000000000800000000080000800004000000000000000000000000000000000000000000000000000000200200000000000000020000000000000040000000000000000000000000000002000000000000000000000000000008000000000000000000000000100000120000000000000000420000000000000010000000000000000880000000200000000000000000000000000000000400008200a0000008000004000000000220000000000000000008000000084100000001000000000001000002000000000000001000000000000000000808800200000000000004000000000000000000000000000000040010122100000000000000020000000080000080000000000000000000000000000000000000000000000005000820000000000004040000⟩
def part6763_0 : List Block := expand base6763 ⟨96317063528595657625,176094719931167330665,2⟩ 40 0x3ff42a04ce3fbde793ae8620487d21c7b3dd3e51d41ad1105ef045773ff4aa0f3bde0037d36c80f9602a81e41672ae060a7d99508dc781373fe32cf54dea7c055e5a933cd5a5b51b744905b01f07e7b08af034e33fc4b15be0a27e2bf55884380e10e67bbe70ea62cc9adf0fbcceee773fc4be943f143b3c6137010c669b4f98a7471df21355cb902b07ae313fc4aa06da98aa62dbe38393fea5ebc844f985b94f1578f05c8cc79a3ff448921377fd9ab1b20c1a522086cab8c38e2e5cd85ef0d07cb4e13fc49b7ac1bcbf70109c8588bdbd8cd4640c4a7412ef9fcfb43c410e3ff3c4a5cdf1704c2d3e9ba31a7b40de70990e669b77a5709f5a6a313ff1b5e7ff334eb5efaaaf6ff02907f41a332ae3e5e91f8fdf649c773ff18ddc630f11a6a413aeb29cd17c2e6791a8eddd13ead1c143800d3ff20f29dced167bee54983adc28585bd49559c6fcfab3d0f31df7ab3fe4673782b83f43ef9109c4ca344bc396443e0534ad821046ac704d3fe4c0bc0ad0f5f8f67e98e055328530e3082656be6261d02627ca2f3ff460887f7830a1a94191c66801eadd6488c5cde3ac3d50f4614fd53ff1ef1534ab0886e978aa4255a224751e57af334b13b4afa1e815b03fd3e55fd9dc5c2457bc0acfdad2eb17984def201e5476ef29d518683fe41df07eaa4a19bea809edfdd089b3b62f4e49af06fd300758dd5c3ff4b7df11833ef94aae81d69d69e23ca0a7ea107e48e2909d8309293fe4c209b5f18c65e03c8404cc556f753a8ae9dc60c36a10692fe1f93fe37c637bb415be992d175bea60572fd2fdc4f900f7797154e7d9593ff1914b75a7cdd3e8071b01d690a6fbbf1d2cd4615fb3318a661e873ff3e3684567d1fb1c3588a41ff59f8cf0599a10e065f710c61c3f753fe4b02875ee7a00c6fc948273eceedf8dd1c8938144b951a719be133ff43ad74adecc04658a0470196b0d4a3ab8b61fe223e630c5726ae43fd47953302d9e06e425886691cb104e7396d871a818b2d17ea4d24a3fb4a9d6e17298a0d1fb811b2ca0ab0066c95e6438aa55efb2e198043fd4ad4775c11f6d56d5819ff509ddc50b1a8a3882ba638ff354afb13ff33845e61335f0246911b021f2eff4aaab3e4882a833707c6fba9c3fe498e96140dca4beff84d17106b5040b2bea507bea1ed0112cd3563fe2a17ec9e35701506694a77950e6076d975de3aeaee1b0911dc2583ff3e585b08c2d38e03e38d5c2a1eb3c40c3a4b0b2370c3217e851283fe2f9565f717249a0a70fb4532f416579062d6f851adfb0ea03125c3fd4a312186d54053d2f0214d0f4db501ad045bdc4ef9f7072c154af3ff48e8643888a2bac1381c763c774fb385b8a03492a91d0907148503fe40b109a37b3ecf7f48cf847f6a8d29cbb166843d8b850005edb193fe3e4470418d4d10778935708e481c2cc6046bfe115c44faca284c33ff2fcd0b3979cdd235d9d79b6fe788ad21b561b8c8b17d09d7a0c833ff4b29622df93ed6ce79263d8b041c5aaac8687f9fca6b0181720053ff0dbb8e01e17f8f259a78fd5de4eb9b6f11a0f14c946d0968c7322
def part6763_40 : List Block := expand base6763 ⟨28251677808458004303,153629495835004708701,262190743053884083558⟩ 40 0x3ff4c2540e00c44aa6368099bcd5b500888f060ef14f52f08285a04f3fe4431fbcd745fdfdda934b56a3960500da9b2571db508f54e9ce933ff1950075c625a47cd29b553d3e254277a93b2dcf4efacf8550f17c3ff44937eb7f9fc3bcf8850e4565611dc9eee5ea2122e6f0ce9220413fd4144040f2456d427a8744dc5451c31bf30af5b67217cf54b7d87c3ff4369a4782b071265985e5f22301df3135ee4519b50cd080ff518f3ff43a453b51d8a3c60e8513a956a395960a2e3600d0c5109ed049d13fc497cd79a841a7af9782092952a84a2414bda222b8563062a4578c3fd483f5bcf8a5113ed70558f4d11f1ac91a168d4b00990fbb6c02933ff32298e80cd8123dc28fcd5e56b1bb34d435cdb90c8070f7aec12e3f84c52738b558bdd7b2800dcc6d75e15a188a40a3a7c18fc8d978013fe4abd3a3e178368b1e00ece8966d3e8ce34e015b39573054573e993ff44bbf321114097fc00c533cc526a5a49c4678ad8383f053bc95043fd393c9f2e99d3e8a5f8acc6ddd05de2242d9e1bd210cd05073cc2b3ff48644061675d45f8d968b44c4b9a3cc476a43a26c4dd07fba43673ff486491129a1017e79097baf4c6581c7b61e753f86b5701831e4993ff3374448e4a1c27cf70f1c6c8961f42d868e111b3879b07573fa3a3ff4bf513e3cdc97ce7e09c49ab8274d4172dde635f93ff09fca47183ff298b50b9a43a44e26b3037077e89b31ab7a22f6345490b825b8773ff4a5e6d9a882448c291f9ed982493e2e85865b4facc0306015c6023fe4a00e6299e7781d8d05b3bbe8590d273de61411fec9703a5545693fc4c1c2d2c40252e946018501e72d16fb3065d7325f19f03bd5a2293fe43de8224232dcee2a8c0e7b4726047a828a6a9f25bacff8ef83853ff21b5d7b7a9580db9d2c8ae1a40ca518211d37442eb2319f9a43763ff47b025da3db40b89f83dffec8852e63c13a25483e44d0da395f2f3ff40ba839db5396a9270bfeee1c415a4720f6728a7456504c895a413fd4069c9ed30dedea4387c9c4765ca2dd49453b76883c50cbb44c8f3ff3c9b863bdd5d3d09f91f3c719fcc5f264bed0c654c64fd67bf34d3ff356b152dc3b5ce4728cf326eaf48bfb09be9c15d601f0222d3c7b3fe41d2daa8f51065d4f056d1a998fb9cef7bdc16694367080a718fa3fd44d79ed7e19547d2e07c3811462e659f5157c34698b10a4a40ae33fe465e4938eeaa56c5986d6fdcb007552942e5fbfc055d017e051833fe2c33854e630967fd2933a3317f3bacd08add64ca7113066d1dcb83fe475c93a956bc453be1e187a86f26442cb367b8f1fc9d0103147df3ff3bc35edc3edaabcd3a0b11bcdbce7c01305ceb368f5d0d9c4cdcf3ff4282c5f4370dc2f359b0ce1e7c476a975bd82062ad970ff3cb4893fd45d0c2c0bbc3f576c089c1028cc3e23a7867b5d7e026fceab0ad63ff39fa35091f3c88c869492fbe3f588c719193da268ec513b1e910e3fe467704f8ea49171cc83f9d292bb00883f1dce0f9ae5d080c5c9bb3fe346333ccba3ffb11b90c268c4c77209fd348e67818d5187d96c97
def part6763_80 : List Block := expand base6763 ⟨2769491039199830977,175579617665391873133,65408497643454614618⟩ 3 0x3ff4c121dc2f622b433a806e046b5d04d4247610a47423d0cd91d2ff3fd491fa1f07948cb20d81bf90d8fb57c64e4ddfd46c2eb04871a2823ff2cf1f436c42ceebf49bdb5362ea2e88515a547a7cc4504be604fa
def data6763 : List Block := part6763_0 ++ part6763_40 ++ part6763_80
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done6763 : checked 8183855095317 3789088397396058698929981175 176094719931167330665 167936 1024 code6763 data6763 = true := by
  decide +kernel

def base7090 : Basis := ⟨763136109300817568033023220059161638300273595,0x6d293329e941c30aa8e3b41defa1ca553281c8c0f5e29f4112138d85e4c43202f3684bf08890be305275b78d1130b751e3017f36d7759a0a7adfbb4b22f8cac4142e8fd28df566750c7f8b4ddb7bd3f89815bdb873e08c6f4a496ce6178e1eb3a590434120d58d3365aa487cc53e48bee8f8f5ef0a6ef454cd416e185c0d2ee1ec776a5237,0x12a91e07d8bb43c379684a73e69c5c60bc73ae13e53ec22bb11de3d7882e9d2ea7f7446531a2e0d1980ebe3fe9afd9d5128aa4e1866b19764dc9fb19632af86b1a614026bd32b6306180ed7e4856b2ab771b17151c6e724617bdda306c251b7a43839f22ad24b797202fd0fc427a5e16f6a152d1ec9408ffbc4f1a34,0x1e30d5113814ac2357b06d9bff243aea3f3fc653196c6a7916ee0642b017e02b50554d37d84e1d5986888eaffb17fc454432973df85240c2acfbc66e0fc2e961a744fd33db8abc8c00712774b1b5afa3c4d8a9d7d239674bad4fd6a97db4a674f4843fed2ca2c9f4cd717d165b24794d1ae78825a7a1bbcd600629c4ac001e6e97d7db5068,0x5293651a4580a85781ad1662b55b4b28ce2c97087f4b3d92087716d1d7972f46b49a3b1af5a04bd5db33a2a64a58e868b75b8160a85e3cc32ce6bfa1c8ec34be62ff414e521c0247f50f8d599a4b300d3202621433f14a23dc5f17de414944bdf6307782f2e1f0670eb46200160b86ed070c822dbedaff0b8923767,2199023255552,75557863725914323419136⟩
def code7090 : Mask := ⟨4101,4123,0x1d04621308491865b29ca824ac4b813c454cec242d10009a57ad58da2c31fbd5de6f11c400f135f88994f4590cd8ca00536149282008c323444152829a2c0d68f014016104c87f06086988568f27f1522c01241628900e0a56d5c23c234939b9f15bb61ea0a07a023b38945cb5e3142b901007a832d25882a27242086188e82a21437806c250b45305a6b27792044017b26b2c8403374db98ad2102e5e2296314c1a7802a92013a0c160d505252a3a042a2009400d0a28092367a00722942448a4a222450b550020b422b8108a05f299c00698086c040c062fe8b9183572516884125c2e20130e9900484000a6682484087d87d93c420cde82306cc3963070c8c8a812ac319d5ed228d118ce89a8942884c045b0013d72d8299117e71d5b27a0102a3a00c40000460029476cd7a0048028e3ce8a9047570227601887ccd443e980e549420101409901419c1509174919af0106a66c310e69890e81503b0644b0189245e1474021995b6f508522000065dd4e62e65085004480d9034dc34e1112074078c8059508f510012a74e8d6d6314932582037886d16500cd3464577052c1233301018784931248081a0ceda66701513dc4d30c18629d018042d3a032f115ed7821f40952da0053137436e640c34304a490ea83826c151380e08a2a9433158e98998474cd41a184161a054b10250002bd1e2248895d0816418db6864800a04,0x8000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000802000000000000000000000400000000000000000000000000000000010000000020000000000000000000800000000002000000000000000000000001000080000000000001000000000000000000000000800000000000000000000400000000000000900000080000000000000000000000000000000000000400000000000008000000000000000000000200000000000000000000100000000000000000000000000000000000000000000000000000000000000000000110000000000000000000010010000000000000000000000000000000000800000000000000100008000000000000000000000000000000000000100001000100000002000000000000000000000000100000000000000000000000000400001000000000000000000000000000000000000000000000000000000100000000000000000000000000050000000000000000000000000000000000000402000000000000000000000000000000000000000001000000000000800000000000800000000000000000000000000⟩
def part7090_0 : List Block := expand base7090 ⟨51830470039718036391597,27624918267767192943951,2⟩ 40 0x3ff4dfd69013cbc4f6fa793466a330f4fae76123b93fc66dacbbf767e2ac24ffd37ebafe78b9696c5fd487a1852d3fbca0e8bcdd14f46d72b0fe302b2d03ff27ff24de947f27fecf55d479347c424e19713e5fafbdca63c74125e4bccffd0f8f565ad3bb953e0e0b6ffac5c0a7034a5e7deec48d44650d040f427b3fe57b96028499cca3315f2c06aed724563bb7c3e47108237aac9387be6f44ff971060b179f8f337ca1c061afabf578f834db8a092620c70102b0033ea63fd5280bc26c84e2f83d370e6c3724032bf167543857ded7701bfb6db1070cff57245bff921bc9886b942d944ca10f1b3fa276e83607a499aefdc3eb2b73ff4adaa225f39ff2e7947171a6b386dfce5d9463826c969ff9c2a15530c64ff96ecea9a72a7e66430cc33892f12d0c99ce185e023fc7197104539166353fe5d12d9d09a56e97a5371720101a5610be7200a8d5d32eee3bfa93d421dcffcbc24724a5cd9d6a816142c77df447b7467519d7c731809471e7106941e3ff4d9277800aab3bddc57175d9504b3c877c80c67c82c2f8f8436d3069d38ffd1096b671744d8d4eb557f30217cf39d8976bcdd51efafa931150f0dcd93fe5b9c8060065d0c0fbd30c2a27826086e5d5f7572e59a68144327c73fb24ff93eb88124ed028fcd90046d65c7122c15e1979e0dedbf8f7f047b0460723ff5920372f80b851993a81c6679cdd923035454b8b5e02403a410644272dcffc72c05f1b2dadf8f43f94a6002b77a65f9d7c0e1828d6310d0947c5920b3fe59e8a3831ceef6b1d4120387faf763e707707a70a200261dc3afc3eb13cff8f3b36859cf46a71c47d202aad281f200403b5ab018a9d97eed61021fe93fe4c24a9c72980ed9bc92243787352cf4256839db2f5f1bda3ba419b01198ff56bedc5dfb6ee5d1f3600b42d27a60e4c618fe5e86bea742f0557519ae13fc579bbd6eca3675c1b6d0a98c1c93db993a747f858637ae0ebf8c5c1570cfe975ce4fd37a6774e7b7407296709f42934e7ede22e7ed5a0afb65e148a73ff570f833e31ab486de792e0a960f868267505779655ae8f4abef34997018ff5330763d887e5d00b5f87c8c7c8659b08c2c63def5c04a0d1059ddbc72d3fc5d63c9b14e3114bad3903b263fbda6a45b5f6679a70ae6e3c14b2c6d5f4ffd0d7215f3f6d1bcb9520fbddcba84a37662c52e7f4edee75ef99841589e3fe4a8a63b5dc51d9652a2184d033410b424e2aab88f459a4894018aa351dcffd1e092711df7330f751d3f686c4b439aa2d9129a5889ccb7318f175a0633ff304e70b066aeac18a2e4d706bfbc86f4fa3b117e7738a2874309aabc47cffd6f001d649af3873d604ee48060d36c6cfa3e499ba700371d18eb72e2dc3fc5afe0e25a3f1cf2a55704647d39242bdd52de57ea3372414c07f8ded780ffd6f45f17f5415455003490e96d1cce15c81634996f0a1027b164e3ed9d13fd571b80859c3c12e3da408da8bfa3973efd3411847fd657473fe8cefeec4ff955344186eec7325ce44ec3ca89773f7335f43a11921138a9040a70052a3fe59f0bc1f00fa0ad2c773cc4cdd3fa313cff6f14b6f81333dc8ed9dc6c6cffcf1a6d41b6b229cd1f7c97ec3b2b21c324f1e2da9502871bb176b541b543fe55c4e0e46fa8f2a7bd10922bf578b0f52100968a393fc9b3bfbc5d75284ffcb8ddd10edd8656ce8dcdd5dee0cd2e631dfdba00984d17410b42a7fe66
def part7090_40 : List Block := expand base7090 ⟨15466024010795340665403,23018550739202477587065,15083542544919538497790⟩ 40 0x3fe4c41957a21c0877edf41f99b95fcdb5599b26bae51f514beba80285694cff8edcb20c05aca854a49ca85a740ed65bc8dd65d148e28abcb25428eaf213fd400ae42f81eae2cbb1b1e402d9263b46d31fb55234501718c70e36bbda0ffcfab2275d96f63c583a8bc9e12cb65b46c842dd9c9a3dc52d14e63514bf3fd5096088f691c7e6bd7f1997eac1d6ab73ecebe6be7f1100f436b0b7ace0ff95f26ab2a2073b76e91c598bde22bbf8591787e73d85e36e6f50b3f0a573fd4383705ab408b6e8cbb1b7a74a0b7d8c27a4a3525cec3001c7279ae88c8ff93a1b8840e039602dc904f0729bdab9fdc1d9464520d0baa2fcea4672de3fe59b8ca76749816290a8056307c9727975f97ad7ebca0b4b54113d855d3cff964fe3cac0ea3416a6a49ab4ae89471d7bb40e9d6f9ddecb70ada3fa6613ff4e7f31a94c5ae11f2d4505360073026d114dd58da3eb66e9c158c75c10cffd3c993d59942b126ab3cc4b7abde470f6a9d1e6763a597034f7165868fb3fd47d26393d89188add26228e81518a102d35e15adaba34fff3a88b2b346cff54ef56b3b305c6c42070429a1a1f1f1f8bca136919a79600eeebd07f3fd3fc539c4e50161288d96f70c0d71636e38b75f0253a7e22750ec9dad87f338ffcc2c7f26928317248db4c2cb302648673b0d6ea4393bb392302c5cca0ed3fe531324318989351e6631313f2b1174fb5065529bd7a7f360bd60ef8c3ccff15315d2b2e840b43b04825999844ac57dd6e88dc9efe945fb091d0bf14d3ff4babb12b65ed232570536fe837cd981813f075928b94733e3ffd89b30a4ffd491526f349f29b30554638605649a49672b95a255f8279310430b09a923ff19c1b3fbd4062732e0363c6e7037f6f7152ced8013b2b3f7c2b77984cbcffd764f51b973cf871f12455e6157dfeefb055fbde6c66216110d1f4cbfc73ff5c0549697fd3d669dc6045530e880cf3dea829836d2692ce414cb2b547cffd0ec1da556c4d50838d882e30647ff38aaacb0598e4f2cfc9177700d37b3fc52f36598c8ff4e6b8e70b060c79a66c094f83a89663e11f5bf13891cd74ffd3cfe4b59791d66da1654b3276a3adeacb096c938c80597b525bc5df1cc3ff42124c854c25eb7dc2b1e922740c0a1b2c71899395abecd83f6f30be5a4ff8dfaa28eedc37f64c3f4b06b382b2feafcf007a4acd53a240fa261d682a3ff59d9ef665f27ee2b1770f7697301a1799a51ed88d05bdb7fc0c01253258ffc9a234c5c94982ac0689184f9dea4584dd814365a3a5b07c700a83940693ff2d8aae1ee4ef9e66c31441bf1c8977814f3d9d69d9e3f3ebc63c15765e4ffd2db852408cafa163c247e472e6c670288e3a1dc7adf70dd9144bba6ed73ff5933e2d7af19f844d2106153b7034da4dd5e96832c83fb2ac1aee0b3eecff51a8841c45ff034bbf1096dbd2421342f2d15253fa491a53f1dacae59573fb5a960f1fe959b5a3f13060a5512271f2000c2743881e4410c8799d3ab0cff8b3d49815d895a90e4bcfe337101a81ce95dac69a2724b3a2f0da0838873fe49ed34a082607ca981925b970b240059e9e3d5a63f626bd7bbc88c620d4ff54ab700147a0c7bf74c44bc11fdcbe53244a9d56f4fe0fbe7161024e47e3fa5c496802ed013ef5b3302a66052e83ba5d431a8b011b3e6cbe8f7a3fe64ffd2bf39e90db8fbe0de6588eedf8bf2077684a8a49ac645df5018f0c0a34
def part7090_80 : List Block := expand base7090 ⟨9326816902089696457323,22506853876340859858420,27509668151882677414465⟩ 3 0xffcd26a28c876fe7879554b1a44a0b2280f9cb76636344862e3037813e70e3fe4b12b5a39a03a0c0bf628567f5781693dc40795fb0b7b476c574ab04dacff970d3ffb66eeb81d31b40ded3383bf0d959b91e08bc128d530567e185ca
def data7090 : List Block := part7090_0 ++ part7090_40 ++ part7090_80
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done7090 : checked 1278910785575594853 596707853204440369922963615 27624918267767192943952 167936 1024 code7090 data7090 = true := by
  decide +kernel

def base7930 : Basis := ⟨79698127654266198812272806438242323510414155,0x4ca35e5f490f3367f046631c130623eb88d40d00885f06b64cbf21a71c16a626de9fb39a9c7fc01284a10f307572a7f2af9309b88cc425b695fc31eb0a48c874fd5694250834b7b4946abd6c5af0ba84889ef36c2024fa67218febf06fe8646fdf6dfded9781b841eaf6a0a6a77e93a17b7cb6de65a3ca6bbf531a76f59d67bea487d62931,0x288a2ac24c3b07beeeb6224c814df6aea06b9f36c1cc3882a5c2333a991611d58a5eeb551d3b856aa0e6e03b6d96adecc70f733034b5e56ac524367f1fc3f4ac3f648a7a8ab13b2ba0fccae9a52eb9603c80baf17d07a157fc552b218c9285ce94cfd19706c3173eecc7719e7aee05344bf6b5a0702fd42663fc2c84,0xabbfe314594d41f6f3e78352450f7e6f1c2e774db08f7470699592c30c638fd17191fae78ec399966791aab49fab13db73f423d28e80c3e95dc3a561b4a160dd2ac22b9396962fae7273ca7351608bf184c619dcce8f87db5e000e99103cf22831d75d469b559de50b0ebcf18eb38a00b26a9c37826703a0fb9a7f5fd21a9a2928575b3ad,0x5ad9f0561722222673ea2efc349adf38908ab7b2f60546412a1910915e5c5fdfa14220f4f27a948a5197996971660e660349f94e637c88c321ac32d7692532be4feb87ea514a035a3af96076237aeb7e0baed2b7a893fe3734ec3c95c512575190e62d64b842965b1a3c3078d10c9e41cf11997b1bd15b5cb0ad7a3,1099511627776,18889465931478580854784⟩
def code7930 : Mask := ⟨4107,4133,0x6845b05111013140c01205ae0400c04b103202003985911428dc2809a100212448086701000864380913423182481a11ce040440e7209026832285913001500001a1d061204904f30922606498010202b5c0409a1180024010c860122205398410101a442c89a15ee1404104c3012060039001030290c2c0821da41644d0ed20120001390511003b882489219e61644d0a8403026045904912023cc04812088a0004802b1012268633859114015c2c8921c64100090c960a0208579810104019c2c0000d401404c084503024854b05001028d80c88818421604102d70a024845b0510142a18280800cac120400e5701202867a8000200a582c8021dec1600c00440b226033880812438c42c81809ea0644106760b022035880110029582881a0d8e160480c560a206005b850014208800892014a16409082500006827280913022182c01815e80200502920222685728511302bcc0ca8204660440c0a240320686398511240ac82080a19661600d0a4300222817805902410d02009005e20244902f40220407090091143ad40c89818061240c0eb201206050b001020114c2008014e81004006f30a024002a85111420d82400209ae1604906650b20206520010343bd40c89a1da41440004d60b226057300811433c8208101dee1004400220b026017284813010502800811c81044104f102222035b8080241a542801a05ae065,0x200000080000000000001000000100000000000000000000000000000000000002000000060000000040000000000000000000000080000000260000000000004000008000000000000000000000004100400020010009020000000000800000080000000100000080000020000840400000108000000000000000800000000000000000302a0000000000004400000000000000002200000000000040020008000000002010400000008000000000000000000000000020008000200000000000000000000000060040200005000018800000000000120000002000000800000200800000000000201000008000000000000009000000000000030000a02000080000000040000000000000000000000004000002000000000040800000000020000000000000800000010000008000000100090200100040000000040200040801020000000002000420200000000000000000002200400800100280008000000000246000080000000000000002020800020400000000000000000000080000010820008000000120010000000000000000000000400000082000000002000000000000000000000448000000820010500100000000000000000000000000004400000000080000000000110000020000000000004000010000000000000000000000000000000000001020000200001⟩
def part7930_0 : List Block := expand base7930 ⟨4386463541733431461477,8927380783537027934399,2⟩ 40 0x3fe3dc8f8d640010ad4ad4f3d79027d2d396fd4e41ce3e9f368ada247b3a3ff17cd8f3759f5bb5d67da7fdd96be963a146814e290aa62a8a5797d13b3ff5642561d8adbb994e7d2a5c8deb805142406ebfaa29841f7ba30a38e23fd78c6711b919525a28c400e2e8760ed858a36280257cd5fe81807924fe3fe7408070dc9055a5bb24b55d2c2230ef4550db5bc6279967877e7646bb3ff6a679fbceb433ac5ae0706159f50c8d95c46f86e4c34c4984218287283ff476b819f947a211d1ee3134f28298a06d6e95bf04a9256e7bf0e390273ff52c93921894b2ba6298f2e41931b56e72158f90dedc2d728166b53fc73fe786c3ec4b842671b0bc08e861a794b355241e7ea2ef3fa3825f8d8f323ff20bf723e5b1b1e8b132267b4630c533a2e8d9a4bef16423811e13f5233fb74f612a3f98c3c6784026ca5efd1229204bc3c5fd1b38d1768e25332c3fe765c51fdcdfa047924c1018f4a75ad942cc058558112c578239b21f753fe78f10bfd9a1311110080034bedd909f7feee78025f4660b81a44edce63fe6c7ca28a07c32a2be8449aeab8ab38d69fa137440feb8b183bfcc75503fe6f70d926cba803f18f46abfb5548340f3efbf762ec92598841525767d3fd72f5f2320e3b0864b985afa8eaac6a09f678f78ba1f75898214b3e1d13ff6474903ce013fcab8c763cf4e2d748df2f6da51f3937e358c976965423fe6ac32d8a0552d849ce8a164a124e44b981a5356ccddc6178873ebc3db3fe47a7d0e37db10538804e36af00f02d65fb4128cafea55297ff2d8bf043ff675da8276b976f3a482b3cb950ef7496e049d975659b0e082e12993873fe703e380c0168c26d6a4a8a92b3e0df4c3fed235c9a0c4338c11385c903ff743ead9644297ac1dac1932ac6b909decb35a7e2c08aacd86537a3c183ff3975fa63d18917edd1d24663814333fb0931a6f520e295f883213fdba3ff29691f47fbeb913d2e261c59bca48dcee6d33900f21d341828ce54bab3fe76acc6bffb5f53375284b9cef1409913022f159d50ff70787222ce1803fd71df017ed408b37022c1e6dcf342b3a8a1a9d7045e2c2c88322e76d173ff649420d0f556acee01499ae77a067e0ad6b366b6fb29315863db818f83ff5bd50208fc67aa58d90df17413891d660594d67835bd55d88a3f5bb613ff5cf637b69cf7bc0dc2ca8653df5a9a329157668dcd6ce7586d7e5c3f43ff31c026e55e3f9003ecd8db2b10d5077de2a66ab85e888ea7f7c8986ba3ff62c378bdfb8972b964c8683c7ed6980f0488383a6c5146b85b395e4033fc7800c1a3028fcd751c01e5e1786322db6ac218ba9a271547f23fe41073ff6c2052363f248bd4360a55c0ee93e848e1b235c6ce7cc6b88d376c9fc3ff6a0eada377c08dd22b442c9a7a9440cf9dbab7a827b2d20869275689d3fe545eb2d82123ce51210e3968d1c8c26de68cf9fd88377937d4e317f163ff718f4497a44a9cc010475755ff66aaca0063578bb20655f85c38a7a7a3ff4f3527b0b0b4b4771a5b019c777e21835ab5d4b50ffde698d4e74a8713ff4602848ac17be757cd4db556b88c5677cfb268075fc5d9283c73d34963fe78f7a66952541509b44491d55dc74126b68dd6d099ba9648560cb25a73fd775950c28e4e6716544090c8d40faf13aa92e8031d69282816468f302
def part7930_40 : List Block := expand base7930 ⟨4498091768812668386638,4558931794673904865973,13097613737953767578927⟩ 40 0x3fe6ea9bfe579ea91d653c60c83defd7d098d55d967fd0e80a7f7fc61da73ff22afc3bd88c1c8d6d396e5aa783de7044106f648396c537896b987edb3ff276ec462d4548db460df77ea05f0f2279f2f29bc6da595f80f49049de3fd72d545b3082e1a1c8785bf52cf0a6369582a9ec2643272771a9f115903fd72b4f04efdde90f0b6c19a9267af76f05a90b7af73464e5820b8e0d543ff6d4fe05fb159643453ca3226292ea9d27842f8071c743a58476f2a6283fe78f02bf0c87db9d3554292cc4e7c3167ff94368e1a0154384d98b74053f9776d560cf5a467df87806caf2e4908d10f337c03e1916e977146a99573fd5e6ee3b7cc0f1c34d4c805d81142d7c12d9d693219a7df47ec456ba6e3fe7740e9b4571dcf2bd84204b55dc7cc079828b7cfaf43b8782cb4c2dbd3ff45b2876fee94ef599ce924d10e35e838ff282947567a6e982653b0bf23fe7397556c74139fb69d885d23cdf1f92eda9c18c059c126280d26e2be93ff682df6f41c967f770811e1b53e9d40de6d54774517762af87df1213db3fd6f9a397f53928ad413c8415e5f14bfe6ea88aa8e98b165a7b557753f63ff5812a5f1fbb9ccb50155a5195e00df07328315e1cc971648805c38d053ff705f86c044014677fe86651baa9bd1de24cb9806acf08af843c173dca3fb78ebf378a132aa43af4252754f0f7a59449a576397faabc81b8428df53ff6e5d63ba6f444cad38db654013ebe3f64dff646c67913678cdf97ee723fb756e6665fb411a888b815d9be3dbca18349214fd5516337870017feec3fc778c0bdf0950da57ddc0a3bfd1b9a937587ad77db67d56c819418d6b73ff509ff96ce5714ff49457f3840c8e41a3c88ae64f0a86ad087de589b623fe6725b8337a72c63934ce0e3c4eb138f1d14f9a4cf323e917d20b266d23fb7679b645323ba6206341ad87eb1e446bfddaf9132a1d32a7dca8aeef53fe735551b7ed3c60a2268acb6119790fb7fe1159e7deba1297e714dda683ff5adc93efa8c7f552be4def47fe1e0bc7f7fa38ade416fa08496d15fa33ff476f7f503b3edb83a923d4fd74fce5394759946043c88db8dd16f89823ff727317cf5617d96c8cc2b958b0bb15ce8f0cd7bb5a4e7a985e70473c93ff4464188d28b378896210dca52c5a1f1416d7964bdbcab3d89e01175163fe675345c96c427ea69a467da5e2391a935bbf1900284634480db36a1013ff2baddde35355b1217a5c48b08f2dbb1062b2ad18104bba878dc4e157e3fb7584051ab84a4d1677c11e800008204e3844181ed17bc297ff784384f3ff78d0640b66c23281b441be08494ffda6623027ee2d4586085090e9dca3ff5eb9863aed76184da652c1174413131104a1b7d3baa28c984e495f8c33fe76f628089012c742a949e34441dd3c49ad4f2654d173f3085aab89f3a3fe64ef885803a891d6704dff52bac25730f68cbb8618c6f5d7a513f7d8e3fe6260035961f333ed66493e3f2d97fa7a36565550d31015f884bab340a3fc715aa27e94a10c1981c2c57e25804df49280db32a398819794776919f3ff3a62a2783813d2d77dd697afa18d89337ebaa90a3fcd8c882c9b920fa3ff6052a164a2d5f9162ed88961cd7ca885a430d4fc603e0c28cc720a83f3fd5c8ae9d8f2759dabb48856c3027d5ed1ff94140c192e9748a6692c2c3
def part7930_80 : List Block := expand base7930 ⟨1785316383567478576477,8165494382131205855567,7294409702120844931058⟩ 3 0x3fd78ed297b37588075e8c18dbd2fa796d41ddd57f859dc49e80dded8a433fe779fc32c318e6b1dea91eefbbcc78ff0ecac9b34628a76b7b461cb5e13ff5c883d781ce620a3a74e668aaa3a8964b909a96adbbdc1e81157d8062
def data7930 : List Block := part7930_0 ++ part7930_40 ++ part7930_80
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done7930 : checked 1278910785575594853 62317190966840383974353135 8927380783537027934399 167936 1024 code7930 data7930 = true := by
  decide +kernel

def base4849 : Basis := ⟨51408876858189491736903773736928495728104715,0x1866631b97887de7b89e983443fe61e687fb8596be9c770551c60b0867914f1951473fdee69dec507ff8a9579c2756065a3a4f6212fb2eba50a63bba2b47c3b1aa3be2d97e308071056f4d197bbcded5141bd91720e4e53fa9ea59b30521a5a19d4d17e6112acb094c2b7348262ca3096eb5779a19d990bc9494187b803c226f47d977ba98b,0x10120cb519a368f82707ef7f489dc85770c218fcd99ad5d0bdcc4776a263e27b5b36d1b72bacc0fc89b2b7629c528100cb58c2f43987763de15840741b103ea1c020dbd5a73e48c22cb44dac659923f29a5efa3c952ce073d7451c8966437c9f9ca3a15b3ff6e071b4fd6dd65e542c0caece4448bc9cb6cdecf316899,0x4ddc6dc3029fe535eaf293e13d7efbf18efcc76b2a8c688cbc3a8e01e055bf1459ddb2615f75b771ad554d86d13a9c546a1a506e177c2b155a50cab36e2e10c00dc8cf6cdf1870852ffca62ccf5edb1a86f97bcb1637dc6fef18bde9c0899cf17b073620bf2e7d666180e7dbbfcfd5e9c3cc1483dd2de66204ef8cda62e837b815e0529af,0x334811a96ea8c7c37e30cd6ceb9d0a3fe78e198bfb3357897accc8e83e08c5979ab26bde87e11e25588ffd5e4fdcf6369a632c4aed109ad261b6773cbac810faf9916983fc0afca5838cdc78b52f50fb8f0e2e77b2add1973917a383a3694455a5b15b8984c23324c437bd3acfd9b159295ce9bf3eb76fe2ae647c8,8796093022208,18889465931478580854784⟩
def code4849 : Mask := ⟨4101,4123,0x15395050820a58016ea90410210328c928cd0008a4d21ca8c864021102008354679405b05125d41cd8914190c066867e40ed1803452083442c2182aaf0e59348a81018c914c1535080514b1e9a8810e10d1a57024a512409d2a29c039213446201192c9be93cc824071625c422849d93738546d370281531929a00d5401c0182860dcc2473d0a2806c4284899f42cff720511389ecf057a868a9611d012cb90cc41a01c00d622214b30cba7986324210730e0f12f8317b6c800ce11c3054a534113430d09002c21b84183ddc042d1753d4040fca90820b8830682c28aca4d118952009246220248080009ad85520a68e5425bcbbae0e180a3015ae9a627eaba633939aae10110a88a9a932010057980c4658441d500199210eb0c1920218209e193fb80820871498a841cc468a3d844658150b4d3358131efd83a2080498a54330c988d110a9da071422080d02512c304985408b08ee810f6ec6672e8511de616c612891e0425f2086f28859e1ad41e09468292044220be80166b928c5c3c094c10b98302414003c8a1740856051260124c04088cb40a0c4d06748619254058129a2606ac04f01810108196018fc04c02fdd054281894249cdeaa1e529a22c112b12896094d800062028111e2104e05e65b94224de49c0ca844de820de8b2a150cef45fbc18094a8180149a81723042425931074f4c808a2830500a2cda29f81d0,0x2000000000000000000000000000000000000000000000000000200800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000040000000000000020000000000000000000000000000000000000000000000000000010000002000000001000008000000000000000000000000000000000001000000000000001000010800000000008010000001000000002000000000000020001000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a000000001000000000000000000000000000000000000000000000000000000000000000000000000800000000200000000200000000002000000000000000000000000000000000000000000000000000004000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000001000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000⟩
def part4849_0 : List Block := expand base4849 ⟨2620378413654850840113,7169998386205501213683,2⟩ 21 0xff9322a7202ddab69093516ca7faa9ee18e9659a723b8a88193fd76df4a643fe4a586d8f8a8bd7eb4d46722ef605b0bf6e5598e5a56e06eeffba823ecf8ffcdbfda0cfe076c669485619054bc15eae4fac65acc3380953fe9bc5118b3fd4dbba4989b623ad82ac98dc7e096e8f3523594908916ed5d016da338024fdd844946c356474fc0f100265ca7ed66b9d25ae1d896f560dbff440972af3ff4d3de8180fd810691bd5635b3692ac8c1b3c298804731374ff9aad30d88ffd7573a0863fff2237cb079c6393f0262adc0be0294be54a140077385f8d3ff5b30fbe46c6e09a4b851d1be5b105c0a04ccf97e827c981cff8c8a2469cffd5966bee554649364211a57955f8b1c9f4edbde703ba9161c012c399ac33fe59fef53d5adb82f69e468eebc798480dbaac661f5e000e8500d3ec98964ffcb690a541962272ef53344c0aea0a71dc9f9c9c768caa729402053524083ff5cb1360522bd4c6095434d04e920f114634a97f91141e7eb0040bb9de04ff57c01905ab954c0dd201ad227d88f6b35742ef3d7fcc1f033f83bf3b0413f9609db14eccd0df7fcbc0281975a0ebe16580799a5dde04fcff5cec4182cffd16083cacd7ddc8ea4f1e6d63d4d7f5bd4c2ddb7c7e944a140276cc34253fd5984850c1ce2d84afdc252f36a0807749a38171c101cf8230065cb5d454ffc4d8a9023adde61995359740e32d6e1e3d1f0ac6c9d2dd573fbc0f5d7fe3fe41d5ba0b83f6a21332c859397a5d736a3e80f709b3afa7f90076c2f3d5cffd1ba4d2caa77f8778294ca8060fb18f3d445a6489a37775bbfedf2fdc173fc5d7770caa1dba14af8c2d3910eaf5c7bcf73ea1baf96c23cff2e84a3cccff5828eddd1a53317ffab00fbd228c4c0e00475a0012097f2b4002675773c
def data4849 : List Block := part4849_0
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done4849 : checked 28995068598341373 1773021390993717907174860455 7169998386205501213683 41984 1024 code4849 data4849 = true := by
  decide +kernel

def base206 : Basis := ⟨82856845489330233073499198908725886401459675,0x4af9a74f1303dcf9e53e2a306f42b4f3a860b3b72af5a8c398a1fca7fbe4ed4ae703529397b19491fefc4e8d847de8701f66e27261ca8b176537cb845e0e8fa7f4abfc7d9c63227615be5a35e002abfbc96f94e8bffe906924d5fe7b83ca8b0cae92bbb7cecac2ebd8a6cb3bd49358f30349df24944260bd94f13d5b7ee8a9ab3bad063d95,0x26e5909771d4d3f1ebe4afb1513ea4377a668c8ac4fbc3fc4941ccc946276eea03f2819aba63c98b3053e47016641de892aac1cb421629f1a8dc7c4c14bdf8713d8bae98b166caf53cd11f448c2622c370fe591c4dd3c3e621ff179b5a6a1de6730f5b29c7792b57a874eabd940c62970f99ddda4f01525834f55049,0x1de3a1dcb02ae13728df011c048d0634dded88eddfabf35e91d4a5d791cdd9f53cef0411862d68b4e6e28ce41015459b4df997ffe9452f905cce4f6aba5e275f2032ae3ddc67f477df5fb894418e08c393b4f835c6cc7843f5721c8757c9309d4acc25242bb9c63cac43eea435f52004b5110793d5ea69433ff3753bbc4a5dcae501ed1dfb,0xf81a03b116ba17afda292ab45417c784718b9d277813fbdea942a546559909776bb8beb4ca759d0e5c74a2b8d9bf3b26ed167847ec56736be95e3435fd66b7eac0c234bcfcb9f12f30d9edaa1e84419c8962d53c13e86b2d09b62832c049a87965335cd82ae6fbb6c05d27cf2d1724a259f76b6f1afe27dde9ddd44,549755813888,18889465931478580854784⟩
def code206 : Mask := ⟨4101,4123,0xa9df1ba68f009d1a6258684808e831b88b152a066804e76c8550886d10421ff08290984448da0cbc80e8dfc045618243004108d09941b2c06061574142b613c9e5544111c1310df354b351324e03ca4ca12413a85ba00126cfaf86c1c881a472a650891713cdb1897889c6448228b9819b53965838a088ecfa480518172500d1f025eaa81099f7801488a004d4b491b09ad5c1b297818e4a312580682a460c151105a443e9103900465020eb7bbaf11646151225686b3c9249a5b49246f8919021182a468f259043c786820b859ae4340044ada75915898629c8646a314940f011c34468d08627004078584b097580b08450666e9a9a384009834b80a48328822341451a69a051a00750652204dd9803750a9608a041e051524814e7052a80490912608dc14920990130004089736237a86026d10e1102ec01e6405c1aed069d6fd354486f8ac39481008086e61084fd31e21ab01db06245513d6b952098a004d86dcc0e88bc469123e08bf200a5aea202208043006a0332593f122fa305c1a2520b6da5a00862c184935866a56ce13f1e70e00720b31aff351a2d02a3c5c28aa5480004008ebca2062d0d27147c457dcf8c61386248c3c83cc243048cf96d4d3248823ea8510f00a338ad33562400c630e38d8a70081224871a852a2ac84b69403040f483cd1324b1a04b99805b58f44a4108715c7851759e0b55086e03161d2,0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000040000⟩
def part206_0 : List Block := expand base206 ⟨6395110528130645349997,9102573564071329880959,2⟩ 11 0xffdc388b6b6b7ca80e9ef451f4148ce66f8bc68e19dbc73c043e4ac12b93fb7b1de734dd199599fac199c471e6c7c1d006b5e3f43470d1c62500fa4ff5e698b4ec11fbc7929d06fafbad47b2b1cd3e586b2679e8c707dbbbe73ff56c2f9526627c326908e577865aefb193652f95ea31f64506fc53342cff9b433499366ae2315fd34ebfbe606423e1aace1c2745e27c1c36847143ff77d738faf40d708a5ad4c16f31054c5bd39da372e3f79694aa2de6804ff978d690b1f263b43c033725e45166108f2427b03f78f649352d85a1a23fc7aa4c438073ced894a4094556bd43caa4b7a990b158bd7af5aab8a4dcffcabadd79f72d9984f9f529e8df9d909af5e7da49765ac40423e89f2653fe77ea45cea8c752919f461257552ebdf8652264f6641b4052f0f5523e4ff9a616c223919e0c6e1b1f3cc4ccfc2648b436a05b8c67e542d886e612
def data206 : List Block := part206_0
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done206 : checked 2225830568625297837 37225135936785928842628775 9102573564071329880959 21504 1024 code206 data206 = true := by
  decide +kernel

def base205 : Basis := ⟨543116747918824677867575064346277814172883835,0x96e7ff58110347e28febbc25cbde6cdfe0521e0b0ee9615c661b489b8283937191b568b584341ef70b2afa47ca178a41691050e93ccfb829245b4fb9165a29fb3db79200f9afa897ce5af3056ce60c2f26604899e6a4aa1875a5a719e3f6c73eab12876e242566b2f1db6239022196860dfa3959e9321d00bdae21fe754fcf3467aa85535d,0x1e942b8b777bb7cdae83c384b3fb7e4fbf21f4242217a7cfc7a8cb6d1314ad1a2f2b16090b0c809d8885251ce57bd928b391d2f10296b8bd98eb96c7a2371566288f195f020c274f2ccb09b456b426b9c8304ef26802a21202cce1157bfdce65c72f8939ba8e6b9425dd06b97de754a9f10f156fc7fa9cb9b663362b,0xcad4faf6726031e9903c0f3f3cc218d5aaee9c414a7c756cfbbd0dce5a179a46af54e92c03356a9c4a5092a39da4693de80567b27e8fbb1715ecbcd0d020bc2d8d174c6e56ee795f08c7a349a5ffca4a1f73fbc95d04aaee1e63d850fb472b06c9276686cc560d8bae0845a272704b0525c2c365aaa5bcf2efe45b9aab709df80ab51bf5e,0x2919c901c78bcd75113f5303e86d1fc73b127a5fac00541bbde5309b606f10cb3eeb56fac24d0fcdfaa0f278d4eac0f1eb5f919f3e01e17c993cfa69cdda221dc0ed96e0a3896870778cb1de829ccc1e3abe2ccff55b632fc7db4550964c6d06d45f09095f6f22679d68b7b534b7b03f1ceb19e006b99a3bc07705d,2199023255552,75557863725914323419136⟩
def code205 : Mask := ⟨4101,4123,0x9e4575222400002722e74b45910c65152bc7ec22ca1a12cd27ac38f81d70248520020a80b71e1155b52048907201631155432d2181092560e006c085a4101f76d04806f548ab667485d21a0062a1943d6d0755252470c4b09158b6494ccc60e0ebd7ec30320f89aea188013940492832a20bc091421481841c5aab08094056a3c10ab1922e2923384930181de283d1c0b0dd81840f3022592441911e09a0618823408a1864d71de70a406d5089f274a9673442819040ad813016676f40c1c942323224821a8c97c80da00105c0625b2f9ea09f81f57902a0490b1c3714035249159680186b1ce535d0601aaf4b1c82c96c835d15dc7572dc0c3204cdb0c8a047186642f1c8a828ad8044a313b9e0a29e73b5502c65da80eab186ce5a20474e95d48a101010100032ac8455a20224246f05c45410b0220c1190435d1692eb1120be5c01c4018ced66d6282f016d8a9d3fb2bf20245021224d6c2ccd00e0410671cd80128f0194d241120c8a3c59c76ab440617a3c0580e1200cb21c12d8f7041d15906ebe89109e8bec058902a0d4b01c080702a641ac13d8a66002d6cd6d868b0c4eac4c35e9155de421075254a4881115924684383cf0a1ec40830454840002682564a64ae2831f638a0c14c12592680c07069038c43ad04be10069387b4a5a97c188f26b454309bdf8942490837c0d5707802320ecd7e0b0d288051d2484020,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def part205_0 : List Block := expand base205 ⟨33877514431056708494305,23304865327197766878485,2⟩ 11 0xff126558954ff9f1dcf7bc171fe8d23382986fb69a6d340922d04b3a35d153ff1f377ffc8db1be157ae46f282e3a98323581af80bcfa2191c13ccdaa91cff93a4b91708cb97eda8f874ff53515dbe4168b3e45fced38bb00e341af5e3fe47d351ff51ae73496311a4f8d0ef3fe92ce63ea355b7c6f43f4ce3aba24ffc177ecd771c792b6d619361e9e33a3fe5a3836d5b771381d70bcdc339a53fd4b3fe0be029b7ab73150a9da24b4f9b1ee8ab24e9ec91867426a90e294cffd352bc238ab4b876009c083139b7eb818c632aa00507d5741046011c6293fe3174a6698e232a7b93830d79d2fe45a34377a31f37ea502bc4e7bfbf4d8ffd39a546666daba89d0b40296738d072fc3e5eca0e61530a590701b8e3c13ff47297d52461d6754e2f121f47368929ee4bf26762b26e227424a3ae094cff4ed3b6026ea4619c67c0656c2b0c8e5917c076603265cba6501acb04b51
def data205 : List Block := part205_0
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done205 : checked 2225830568625297837 244006329850281779218464455 23304865327197766878486 21504 1024 code205 data205 = true := by
  decide +kernel

def base200 : Basis := ⟨3827616691041329083100135806329547868355099676155,0x37253a1970cc4600c581b9fd8610ed9b9e489d573d15a683a80651250ac9cf99710510c10a7daa253b3abca8197e7e5ae58848e6a604a425e5a27c68bac96926242ff1260974146e7229270046dbd3c99d48e69241bbab07068b54d97fcf0fb1e4195c891e52f2f250763444436dbd1e08542ede0187512603ebb13895ac07f8bc29a4b36e2,0x2213617a7497a5b13ee4b94fe9fc39003fb7c77f10fa34d5847103976f28f505e2482099ad1798d1d47e9923644d43d40e58b3e5774f7afb6be089bf5d1f5e2e1386d374d164ecb034c046eb0ddf66b1f38d968b7f849435e0987bae01c96f2cb3dbd4899b8a66cabd9ca198ed348db5b264697ce84a9d3ba022ffb,0x553195affd999b5b1c8c091c2bb94024d494aa5a2c3c2f5b73cec815dbd0416067adb8db5aef194e15625f8e3378f5bca3716fc6c6a4f7d6ef4ce77f3d72bedda8c887b804a4264a7298f328ed2678827e60d1f1cfa7a5457bb5ebc04e9d65ed00718709c78f013ba18681c95fb1a55fca0f328906be1f45af6a02a1449e1957c524dcc625,0x34a4ad63b5272fe05e0130004730a12351dc00d4738eef63c6d4da26310995d15187ce5d53129a669e9457784c96cb5c2781c2cbddb7a8d6a831d5b99d91ea5a95263bc5b7b33f4d71f5f6a1dd6306064a658f11afdee0d3751d187acdab8afea64e2ad00ac879d6b5dcf73477594dad76aecebee4315dc6b798e4,8796093022208,4835703278458516698824704⟩
def code200 : Mask := ⟨4101,4123,0x713492e3c4c56b29d1e5615e26b5000772052100d524d3816700287a1149084cd1c4a80659a04c609ac10cafd7171e1103056d651556a55e0932276f108281a88e1a3096a11130d1fb0ccb309b8a64e2ed9485dab0ac31784447885155ee4a9e4b92a06c7e25af88aef2de700521394eb41a8110881986b021210c2ad058ed31e847a05329815745e00ebc12300930c7418044b9144470925330001b8064129125bc0202422820b141603962069210009a24028888f283246393a4448061a7903c3a552334c42153b7252280a0a502a4f0457d4c408b528823524043482b2407ef00114a6906bf180c610a8533810440e8186828c58c32a3682936026ab2ea08ae90c4b28a05c00110c90f50bb03a4b118ca047b96a8040c94d719269e44a4c8f4837008424a08926ac8146a4c7ea818e60a5f347078e450ba70d128809b68a7a30980c968024228563a7469a325b6c646a03d8c2641cd8c010c8942b444897c5606983312a352c11f5e4be484c5b6a40ab09ab3207c962216c636078280b6e9d6f89801cab002d4d2c082955868112d98f7d4243b44f2ff295889092cca48016e42c48e631cdcba69080ca738612801a14118838e97610eba695b70008954e30c823b008886107184015180411a1caeae58068045815fc8a936094035382402e844281c5008e39afb89a02b7ca0a22e48d024639959280194994388000031c2,0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def part200_0 : List Block := expand base200 ⟨2103287419961855700339877,1956429577327364237653049,2⟩ 11 0xffd8a04d2fd5d33ebeddc435c78765abfae9085566070c879767cec16438fb2353ff435cfa8efbce74a8285452ef8dc3a401d24de3b89504e913db13190337a5af4ffcca5132da65167c946f897617559f4c1b7a45c4f0d6e9b06ef7dc715e56a6da3fc64279283b66feaf6fc47439f7efa6dc43b26ecb6efd2155e77e2eabd1631f24ffd615864fddca2cc938f4e121dc6e030bdf932e03166b9c268fe643bcae01b1d3fe3b6e9fe44c4697b53aec8b2763c81c860ed34ab6569a7783d0610fc620655b4ffd90d121eb7cc443cb06331093e961e5db53abb4d29ee5a414141c6a1c83c0d93ff3affffc6b53ca39f39d251d04a21751f31e2a2e66b186bd1cd1310e7d7116b4fed9d6b717cd16cb9cbab95006de558504f10188821a1441ea4808c01da1b69c53fc61a9e1eab1a9ff935f52c2e274f0cd7ff3cc42de64baacc54bff0d961834764ffc41d8b32f3f3bef8582ae64d5f89521d3dac32394e0f79dd5b0cc4257709e23
def data200 : List Block := part200_0
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done200 : checked 2225830568625297837 1719635243128732557303422847815 1956429577327364237653050 21504 1024 code200 data200 = true := by
  decide +kernel

def base1163 : Basis := ⟨4225036273767619941271724975132872178352552742995,0x7e44db92106fc3fc2e96bc09d944eb91971089376cb06f18765a3347c4bbef6ea1639acb458d4067753fc5b62bf8938e9bd6d0671af7e9ceba0e4814028e6f4cf5ac964233f32feae26b0c419358d0d6bc0897792cd906aea9bb9a2bb0bccec64f614e08510ea62e7c42d121f27de4a21653ec7c86582b24556752058895b95cd9eccfcd501,0x4a43b4559ccc86aedc33a730378d5a92885ebfa6a229f6ec5c54344aae8dbc447a7bcecb006238b957e4a11dd574a13859e5084ba2d9d8bde49f917419a71ac864d747e99a073e3d0d5303bf20abf5e938fb2555c741317839b83c104833de170ecf9e3b7ff5e2f3fa736eb91624d5df28f407e930030e792856053,0xbe7c60732e312b4fa28952febc47c44f55d0a7d194b3bc26cdd60f69e8c2e0e46a69b2092ecd385e2c2cec6de359818df0cd42a88ce58b7197c7bc26c8693982c5f90a5e48b9813d69801891a0573d142898ae48ee19dfd639139d8c3641018975f707951b266cde813770a3a6d6dee9b1f5edc1faa5b5acc8cbcd86439ddb2bbcae9bacb4,0x7008869feee3236851cec0970ec833a9a10147a3c4a2ad58fd9f9951230be01c22a31cd244ad6a66c775d10ac595a4eec5d2d849adb1fed65a333da34570595a5d9067adcf7ca28751e91c04bdf916e93ae352a1235a5438f5d0b473bfd43b0363fe42f68e5454d7c1fe81183ea48d84e58570f93b242884c61d5d,35184372088832,4835703278458516698824704⟩
def code1163 : Mask := ⟨4101,4123,0x323a7c245a1687c8dd20892f640aa62600611ec480e980b9ba0127ac94211a205612510bc0848e724004029621a3a10c0321252011e0690962e248f72c482de04cd8be09c7402e8c36b90224d40ab090bbdae0a860d276a26f24f4030d02054cbc704c3d1880927e20e5b8210fc944004965e28b25453870900c02ce66da702102349094b3090270995704446887c042fc40283440ee0a10a892132a4448452356d086cc121c8f81b6e15a560459149e39f0d854a041e104e104167a04045007c2084524d163028ba5a00170d4100182aec18544053a5141d242038019029242470a4468e6e919a69a1e13d146201bc15dc3494ebb5510a020b1d51c04123b3049462ac00280c1227610141180440dc2cc08991186bb01a8d8ce31630517492001903e243a420ed33cb8104453a9600b105746d2b164f05500553830a6dd820988a71f101d94692c8168640fe25c5126049c11d6d726a4caad2e08202fc2d070e0c80d9f6898d20841480644fa10c1366014908027907c1220b28aa0240cdd647a0e4012a1552280aee58468893d2bc99b3484ea4c444e319c4c4988004840942030504d0f0d61d0540c383071bc17a6e7ad2420c8001005293ad4a162cd5a19d086a80305114458008106ac1badc2e1c446fb2a800424b4cdbb90ae2037826ce0920c00da57288800492a064050ce914ac5c6002cb24144002500b589831b886,0x1000000000000000000000000200000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000080000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000010000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000⟩
def part1163_0 : List Block := expand base1163 ⟨4038914959255972634754817,2055489302761661161078519,2⟩ 11 0xff90e8650d9d0a0b0a4e3cf3189b25f74af19dc17a16919c8207636fa37c34def03fc6984adfb20edbffab546c20f0b05cd26f74959576abfc5f69be93e00b7ace4dcff98ff58d9f110fed6c44600a64b82e0a770b20418e5e2c1e8e7d39025025b792f3fc69b59ccfcb802e3c7f1fc2405d9f68e79bf9b2cff681aa1477ce41383ccb534cff1ae4a9dfdc9d7c9cf3cd1027dbb7a3c350f6c5c786275a991902efe61e8dd0ce3ff218317024221ad73e6251a66fb37756e53607b8b56894b43f06041e687c7af6cff56fd7b1c99e4fd4c96b712a73015fd513889bac4bf24752a3fb0ef300debd0e93ff3aa859d1e1f226a1d61bce367f41ed3e0a8746d1a730cfda302541163bb49120ffd65917ced135bd241afbb4e604d80d85a1fbb5da564cac5800c5aff3f24d7a683fd6aad4d40f77ed1575a200193faf3b4f13db64e0e57ec20c4a187c0431ef87720ffd99a44b3e5b83a0b7922e41d2b5c0f581ce3da38fe028a9b72c4d02362922835
def data1163 : List Block := part1163_0
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done1163 : checked 2225830568625297837 1898184135541393781006774555135 2055489302761661161078520 21504 1024 code1163 data1163 = true := by
  decide +kernel

def base4787 : Basis := ⟨702107576733492814004451983164103558235503235,0x50c9b754da665d4d2db0f8254af511bf8bfd8531ad235cd2f8c85820210c9cd5b198ae43dd2d7b331315d830d5f56bd170eafb744137340d74a40c7e8af997bca7036db08baef0c2903fa7acca57dc40ebe6c4bcc9209441be21fbace81a71617bb1fbf3778469502d939e64b4eecc4590722759ffb4b77b7206b83b1d2603dbe425409ad1,0xe65e8514692d8f45eeb473042ec86e877ed25c1fe272363c77f7e5c3f301a87775295ba3442d98bf7b244ce133a50f8e6841176a559d801efffebb202cbf80db531e085afe0db06fb9c22e289b5faf688f0b6c404892d8a9c4a6f1fc09d45a118039b2c2656053a0a7d3e21608fb097710e2d4c43654011da5ec4cd,0x2b7f8daac25ba2eca0ce59e6a6bdd8148de0d2d67ea41bcd61b09ba9937ef90965f7c12d1ecf3fdcd934e2322d0cb27d42e44156f7702251ff943272f844ae6c99885a06354d4964e8cac90b981a0132f9147745c0b07e497749d4966696a12d0022f9149022f507abbda7e0a99ad7862d707379b4386c74f721e9f3720f742c016004184,0x7c095b5ed058699f85f6f621cf5cae1f7f93f0ce87cee2fa286325be3ab6daccf24a990fa0494b70b2ceee44796d25f5d6ca590d3dd5e85df5d101fae51d6ac39a6c6081cc733cb61b4f570bb9aab242cc5b1ccee60d8d9ae7815c94c9d4e0015a836b902ea9ccd25e31a4b537eaa048a6451b8094c851fa095ea5,1099511627776,75557863725914323419136⟩
def code4787 : Mask := ⟨4101,4123,0x747a8085c26289bd64540545800a483648216b78b800b58422988a1423548412073018381b1cab1c520d400327a222736a878484e567b19a49a0944524b96e3f8f568b69af360384675229ec98a707a109e6434917f20d8080047c75648251888e088411916155c1317ce603084045141231480125919cc902ec64a498c353d6603c3b54506061f51943d2db24a2d13210824545c441568521f4d27384fb319090404052744612a7153acc50ac6390b88925dd03248385bc8c620d684b34fc20766040e5574221943f692ab490f2803bcb41421a9618a488914f2982a1406a107b6b0077070455327e78f01159054006f29461030211cc32870e085617f82812826c2cb4e334b6260a5839b84b2659582c92424f88202687ca30aa2c90724fca8c820c165200805868a57e0c00c82187f18dc5cb8306c1ad140844aa0104049200a211222c442e972242144e3b0aa56c890039824438b269c8150c108213ed41400a73e868b2001262210470446083012402111bb320f5018802ca413806082dc07904b11edd114886003961c3cc1d69cd01c44f29021240891b29442780d29540959bcec6992609cd6088e1cf549b3597976d14212461a0aea09601c4118c80f91102c6cda20269fe24d452820a3ad44410c0245b03e0db3064954b1d48016cad8106225f015683606827a6ca1267c928ee669028848b086440209b6460c524f,0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def part4787_0 : List Block := expand base4787 ⟨45246652693597170842733,26497312632293351382387,2⟩ 11 0x3fe36a15f8649144b25a782823f8184b9426cd0ef62b738554988a28eee103f859b52126162818972b9002c2009fec5105f8967e646ede4680218cdb7b3fe589fc6fc533ef3beec918dc541a70d2066e64a31736d4e36873b2044d73fe58165de4a304eca40d801c9f7223e060fb372983b681a3b386a8d51e843fe595acf75b6565f95b7b2543121ed8eca2310b28398a4259e8515f40e753fc59b0f45bbc121296d3d0db9303355fff7ad8623a58215072847a54e03c3ff26a09813c9ac23ef49d35226040d7c8c91518574120425198f432105dc3fe5703b375b8830093cc107b6dcf834b849125b28bd555d900845c3f9c833ff42e09b57d5d432f2a88385a82edc7f11fc9edf3a590424698b73c4e3d33fe39ed0e09d6335537dcc22b87ac9a39f6a8756dc22b05f0c5839f2ac9a93ff37309120b7a9c751e802a26f8da9ee1d88c68d88104b3bc68e46c0a5d1
def data4787 : List Block := part4787_0
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done4787 : checked 2225830568625297837 315436218115704855889660655 26497312632293351382388 21504 1024 code4787 data4787 = true := by
  decide +kernel

def base213 : Basis := ⟨22431419981301025088137815902391586499268795,0x2e333ac476c2084420debdfb61366c7783147d9e04748ed8eb6d3a5a97190d01a4b76fa72bde88b652dbe5113aef8b8708cc9f030f11a75d088ed4edfdd6d6468ba7b53d8efb9c89112ca28ca4cc594a39b95b39bc54871d693548a130f40a15e9ae22ec70e5530cb0413b2ab596cbe19e33e2e9806f5f62e342d8fd41133d2dc4f8b378be,0x2e10bab5ad6cbbadee9d6ddf8170963a976993164e3a8e7a7557ee994b4b147619154498385d354d53e5b847819b5ed4b34fdb3bdc0ac95a2f168d052edc2b5b3dc4b3183250aeff3f583a966071f65391a6f41a05c895ee2028efde4a954c099b15c57a945f010345edd5bff779e6e62db36b2c2a9a4a6bf77e02c3,0xaccacd2ceebed949e69dcfcc6ee112290f08f468f7a05f5f9bd9f930c3fe9b41bc892ad936491c8eceea5b5934d0d4b3e1b27eeb1a721f53b6fb5165e8723daf59fd7a43d772715668b23a63bf813e8f335c42cc781b161e93f428129f4cba9f35408cc1dc64e76073573908a6cf77a76d66ea5aedb6f8469e8a1673244552dc970d0f86b,0xac49c48f78cc599b4eef400c4efe025b42dceebd78c3bfa0801fdfa34ec1f6235348936fa9a07c0bb14d77fc13f5bacd6e6b03839577b133057c150e02d2c35a592ca83c06d550a011295760658c30f048c79cd1809f38e94cb8adc0f3b59d99307b349371fe13ff5d4ad0b3c7ada0d4d4937666c992a9bd7311040,549755813888,18889465931478580854784⟩
def code213 : Mask := ⟨4101,4123,0x468e4004280203204720a45820c18c87370508ee080c5a4428ea42fa0c0905521a2a075111b0a21b255d4a6a050653099f3bf0024628bb0860190a84581535a04a1320936f850f4c1d550514f206c26a33a628410f10e431f805d291857419055a166972028de0e91b074d54194420c02a8730ac983a89c9a28181c201a8b89205e9b065208b2cbc0e3184995033116d3209e8a88008986b008e952b94466c3de98281b20c6c51371483ab4b80443310610d5b69a9df95b5e6d10d0bf2333320945cb483c16852024d3a768751893164612d11502506998d90b95050b88280938aa1528042630a70b13d7671092090e765c025e440d7340351992137328f2e2492c5b4c62e34102a042e50b8093900b665fa88e03006d1022fa4bb531c004320c6d12194947522845cb22a310000012b6c5364152a62904293960074024b7ad509540464d4c26e228af81093222097400d894d1588749018a19a431ab2d200624a40c7884528f12e001890545ad744c967c95a7a87e48015c0901cb0575a016206ca206001ce402220408c7c2900c0e240c2466b093351a70283208000c08003c1b4d828208209a5a04412444d357a43147f259022bc3400485c6fec548401a2517f86cb2aa3306295298078acb4bb0c80188014e4db1eb393199ac3a5178a3595590215870920d6169e8370c08a1b42cc08941502c1dcc196de3513768921848,0x1000000000000000000000000000000000000000000000000000000000000000000000000004000000000000008000000000000000000000000100000000000000000000000000000000000000000000000001000000000000000000000000000000000000002000000000000000000000000000000000000000008001000000000000000000000000000020000000000000000000000000000000000000000000000000008000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000401000000000000000000000000000000400000001000000000000000000000000000000000800000000000000000000000000000000000200000000000000000000000000000000000000001000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000020000010000000000000000000000000000000000000000000000000000800000000000000000000⟩
def part213_0 : List Block := expand base213 ⟨2262136915155414939085,4736182004663780347375,2⟩ 22 0x3fa3e2a4d9dd8321160fc40eda138df2494629eaa340658c6ef0303c282cff4f8961229a385149d660a25991257d1ee41b6603e2b06bc412875519b3fc402a6efc98eb21f431815dbd258cbc1d22d674151494aa71f20d278d4ffccaed2012875c43f885125a2e378ecc0a2b52d95d0e72a747c8ddb3ff3fe3899f021c64f1bf65dc1ea966a20c6b4e935a7cf6476bcd0c212a1100ff8f89a08c4dd2c491a1f0a1461d244f1420049de2e7fbd81c318eb46df3ff36f1b53319aa7bb052c900c3230391306d9bb76a5e0199f19ea31ab20ff0ff8b07aa3f85b378d7014c0c504225706fb8a1665161a33feaca62043fd3d45e06af1af4993f2c27368047d00e867ee5585d5e74b718092ac370fecfcc3248ae49efeb6490164e6fee6cee198e394a93bd0bec583d689833fe317dda58bffa1e5f4fc3baccad8862a58bf4e8da328b78501321259d0ff8ef015869d0e0b23ab7157de63ae89ff95f75d875086d21c62299eb5a3ff03c2b4d22fec2db4f550a6710c117fbedbcba448db50b772cc74c596cff8c2a5f071c6e6fe19801baeed83a3ac84b689d707b40686465a9293773ff19345b3370b1621008d2c02071fd0774a8a62dfeda7f92ce5879c97a0ffc8251dce8a8e1c9d725215759014798ca60ac62cce818f1c1ad991a2c3fa3fe0521b2700066faec0ba6dfe76010f90042944fbceae2f72ad55c5cff9008535684b596c986b0065ac358a09ab0f2da02b5288a6c27da588bd3ff1c05b16723ba8f697e4a4da906375c9ebf33e775099b6531648673ba4ff8f57db53bf0ce82fb5011aef1fead273c65a55a02a935334434d3099b3ff33883a9e757d24326d8b9719d9a042326d6497b7601cfdb13c6ba00e8ffcf57a692ba27757538320e56d421eed8fdcfda0ba56c26a44cc53a71a
def data213 : List Block := part213_0
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done213 : checked 2830402022303513637 7925170984383796352029535 4736182004663780347375 43008 1024 code213 data213 = true := by
  decide +kernel

def base1176 : Basis := ⟨24760463427524877717061594896903643549665555,0x4754eb2572f9db041f5685a76484854bc5d0c089cacb99147b77b3d45280f176fc02d34c6af718f1097bce1033ad7888e02dc241a7ac82e9dc00d33134c26ea8b133949c749e6d5cae1951f5d8eeb70573df9f086166513409aaf92cf76a1a7c6409394c47571508b49094e3c215da71d5448e6343711e5f2fea2945f41e7aac31274c7ba1,0x43b22c8985c9ec5a9d4e71a6c7af444258b1fb7e481686a6b4cd9cd294b9f22b0ca14930c750c8bd81d5a754a53d24644cde7788b6b23777ce636233b14e99f8a7fe315924ebcc859b0c0909b8ae07b16722cd6dd8b6573b4f48214416cad1c81970b8d90652fe39d99f9d5a285d99f0853c569ab5826f72796d0116,0x968e7ad18cf0375a8a145e39daad2b21ab505e086477b115584155b795b9fad19f31e712fd15c548ab184a502f52f208a55596efce214b49bdff3636d0d383cacef92c7c6103ed05310127b2d87014d36b2032ee5963b944b5c3b9f4001532ec58ff41e87920a2a05527e4aeaa3fb387de4812d4cfa8347b1adec11f57ef0ee58b42649be,0x8ee20004781c089c0630e620b18089d194190ed097652a0c8df82a2048018ff96ecb255c6e07f7252fdb0bb7abb289b255aad1597825a50fa38f06504e5aa30bf0d9e880846838e6ef70d8354e06469aee3456963b484bc155c8b5ed25eca2a46e0f864180c9b18c425f7da15fdd926e284fe1244a46fa17b4aab73,1099511627776,18889465931478580854784⟩
def code1176 : Mask := ⟨4101,4123,0xca2847e5800609491902222226821150d304ed7503f251055669201085526835a0734c802eb11110444e004fa162b7352a0b6402c927ae0864dea968900711de90258aca61909c0a5ce18db74068511cc60008695a53d62800190caa59504328a4915c080dfb93780200305400321e5f9b250c52f81c336f2a54406618132024c167c883014128049eb5408a2000220dd0334b01269ee205828c41061cc41c874aea54a5bcb5504896030bb4d63c2a82491ed3c18c9c312492aaae592d3dcc1902cfcc340d53c7602180128492af6324c009056880c2dd4c91508a86e0658ae10488609504b3609cf47b0ad147c82435c4c1591391c780178b404e3b869a1569b8603412f2a252095c487983808c021004619989391ec88fb707984936844c483d513e06817854ab00c34aa24d2e46468105c6e842c0542500492318de8c384945412980c6a12693a250f4762992041406010a306a666043872205a26ee8ad200258201245925782041bb080d15814113ef21720179b388291488642d43311788081e1ab2081a050b034341791154d163389b8d94b080653236e115800123752610a9ca41054a12e100422d089078b65793a2590d2c8e00acc920bd0047c12254045c427080568c0284a428402c982d52d4855aedb1f03220eb42a546e1042aa78c821c467e429faf824f940008c83328409214144f3010db04b5a164833a51b4,0x8000000000800000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000008000001000000000000000000000000002000000000000000000000000000008000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000200000000000000000000000000000000000000000000000100000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000800000000080000000000000⟩
def part1176_0 : List Block := expand base1176 ⟨5646373422185601979965,4975988688444224921925,2⟩ 22 0x3ff3e31df17caa49a104e4a145a16c2b0c30959263cb23a303862d78565b3ff312fea5da3df73c36788ed76fa8ac499c13a773147ab48b8407d09ac53fe379877001e92487bf44c1f452bda547e6ee67d1d69188db76ed8fb3fc3ff3f094f777d3453d9ec417935ba3d0669a9dde7f8bd216db82f4d8daaf3ff3ff3fd82c7ca3b6d0884ef0d5e95ce5bc88ad7a343df79e845ae3e4593ff36e04adb07a89e7cf648fc2d14cf8f2851056686879d21a863804a1d43ff2395ba7719b0b200b04b7050714283d9f53a975fcca55cc846d9622053fe4127c10e99aa7bdc8ac2fedee1f390005b48e8a594ed5247ff381e1c63fc41bc2bf328e7435fbcc18ad7b67d15810f2b33e6e2dbd3f88fe3595763f8434de1cc10d383f1be00094e2ab6d02f1e31381069140b07fe33e24913fc43021091453213713382a8efad5a041fa4149437bb3cc82886a208b0d3ff1de7177a12812e9b770b0368d033bf6ea9c458aadf8c659814cf1f1d63ff31bff76d425b178eff1982d9607e27a4f22fb62769e7224876787afb33ff3db0102a05773d47d1c537ed6b49491b3ba526b40caaec286291e68903fd367e69620ac91ababbc3434225d63480f0dd7b6642f89a77995ba6d9c3ff3720e56511d7790f20838c3cfe07d85445ba17e311d8682830ff2a0b33ff3e41f0a985d021d0ec092af4b7bca31c3fd6d9295f219e87fc67a87253ff3b7855ebfd83499e4246e9808305d3a1b8c025f7c63493f86f5ea006b3fd3c63bb67d9826c0e63c2120f216eb95cd0faa7c2077eb6b8158a01d6b3ff40fa2f344b43b564de45c6a8bc2811c24f49a7a85e95d9f84507d791b3fc42fb9c97107278b0fa80702115dcbf0def2478a0ecdb36c7f1aabb6253ff2b3308d039bf2bc4828826783a5189547919d80d3879d89826bcbfa0b
def data1176 : List Block := part1176_0
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done1176 : checked 2830402022303513637 8748037640028837216653015 4975988688444224921926 43008 1024 code1176 data1176 = true := by
  decide +kernel

def base4799 : Basis := ⟨28997945627919452398607883984157560404102595,0x1a1015c1644a9534f51cb55087d0e193bfdecaa15f5a2760c29a51d8a8dcd11b7ad9a9e4edc96b267affe818b56e2964a0005081da3c0ec9b728f9b56ef9951faa605720ede2fad0fd4fdfd56ac1c8b44f94251a87334bfd1da321281c37d9eead346127ed256e3ad1613297bb0831812550ad2936395d148478b67d631b6e93d92f489c27,0x16db1a044db9deb751b8f23117793db8289091bc833fe912698cab1ebf0c374c07bbe92eb16f43a47354b38ffd4f3cf0ba969e63f13583f46e0c0b2114a21aa0ae92463e180a53d8bd1b7e6a7936fb2163eca6eba07c0b2ed969310e9f733ade0674c54c86ab8150b4d0eb104a8c5e4e9eb666fbfae0a1ad69ddec31,0x6cc5a27d7559b6a5b9f06427e929dbeea8ef501c5ce33d55ae464ee48dc123fc6cdd14ef1ac6a865bddf27e4b612403ee764a4917b96886c5c719113e00d4bcba0a89768bdd0b4edb8e004d3256400da6e4793d9397cba8e3b95563c3001bba18d5bdcdcb1736e5b8e0f0b74236ab45b82701a47f5922be2ddfd3f5297fa2934ee3cd245c,0x5f634c90b5db2e86da2561f3c648f206ff9f429fcbff8998f17bca93e0d57f66d97e9090a6acade5d480581fbac8c5e3e87e3b847179baf33f83c135986925ab34393c89c70ef32d5027920cdf7a740972c292784aaa637f12ba7e670035766caebf85ce7f60b8e19608cb68dc62bebed89c5d25e6d07cf0b02369b,549755813888,18889465931478580854784⟩
def code4799 : Mask := ⟨4101,4123,0xa582b43898db5de2d53128c16401c1058004d84ad0d71b8ce8126ef0c08ca180ddd2232ed458263880013ab7bba943240c1c18c2090c02dabaa2602dc64576e76b03103c448239214a834c708034e42543481209100138da21858e64c49127a6410f7c02ff0180012066ac09ca604fd8424103a2001b454d124322f99324b8cc53914aa44ccc0d928d32428044046082a85108a8e20108084825532b144af44b2ba0f23daa861c0d39c00090030e01296a9582d904920088d544a0031072013625f1287518af2a802d81890dd2794e0a6b7636465d141d45e01947d79122853a366001bd03854420a03821441bce68297682e8609e0dc49704098be32a1027281558602200a4142e2a888591689081b368f62c2f00748c27d6110d08b0900983138639a00200a4b046e2404c84527684402712b4d43052773d0f3181425956d76424d22529502eb0c22446081c9cc4e9c4cd0cd2cc2310d4a95a904e25e045e2508f320d563ced01d1c9061047041ea3e8f442101e4044385881cb5955a9c2e2280308e6f1c1d210b136dd8320234324c9b4128018586921e27f17a828240908f3d48835944063110005a0132203190421b2700c210943906931181804a2ce3722590ea54213e7000082521602ec2fa3432a04a814ca5cb0694011982533d5214137254278610421754633a03ad0035a032209e0250b4a61884818e2986e825a6,0x20000000000000000000000000001000000020000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000080080000000000000000000000000000000000000000000000000000000000000000000000001000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000100000000000000000020000000000000000000004000000000000000000000800000000000000000000000040000000000000000000000000000000000200000000000800020000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000010000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000040020000000000000000000000000000⟩
def part4799_0 : List Block := expand base4799 ⟨563813436689557686757,5384974060097174915509,2⟩ 22 0x3ff4776a8cd81795d71c34192d8c3ab971379f177f6779910f216fad6084ff517fc9b463fd3a0ca9e0583ace77b3459857b609cf4c99ac1e1a711f43fe47bc61b7b35a0008084385e07de8783ff608e779e92866d18b52c271cff8b21ec4486914f4e04332d354405adc440c1a9948ac9a98484329f77d3ff398d36ba87a915b7860a63312a4f05977f7f19b39cd26ff15bd0dc410ff1182dc3dbb06f321e1b045d76cbf8b3e2c68399bac150274425f874b73ff1b717955eaa68561d1cc4bd80a0e2ef3ac0d2550488f52930476121bcffcf0c60b42a118a2d0ca0fc52fdd5b91f588935f1c63ec7a47c0668bdf3ff4655fed45f18aaf9ee41ea326a53331c66557891fd860bb1594cef258ffd02b578ae578f3af9af0a5b1869876289ba90a24a4312dd4955ba379c3fe270b80da0f1770c1a0c8cd39a13e3a102d18b9a46623a51024dafb6ecff91989c2d7b0882baf83072c871ea82ab2ebb1e12f6c2af8c2fc7c96ff3ff43e0a20d90065a090c8572b1e6150766478236f151c556927883f5e1cfe91b93b44e082bb2920b0269a45a5c600b660170211a7eb437cfefa5b73fe2aa6ed049465c3592247f03a1cf8a835994fdab70081f44fdfbcb854cff108a1d86313d6363de307a84c4bc4499cad2d6dc5202ec9399283525d3fa4701809cd8aa7b70ef40b8300134af4cb7c89b7370013d0e43e3a2fd4ff5075548819f676e91470ad6531f7e3121ab6665a34cc799bf7e4dcbc23ff17a7faba60db1323260d594f1c1ded227072d8a7d7aa33718f376def0ff910aafe1f54cf45f4a5205c2ca855d7f643799c92b3e13744a6a9387d3fb48bd01482932b54f24405f88f7894346edf128e3fc81904fac0496a24ff8b127a667d96e3fa24823cebb6db4a9ed0d00e05051b1fe43cb07b5a3
def data4799 : List Block := part4799_0
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done4799 : checked 2830402022303513637 10245168495293671058196935 5384974060097174915509 43008 1024 code4799 data4799 = true := by
  decide +kernel

def base6910 : Basis := ⟨48507307765684270603336555062693902365488075,0x20c459d183dd948f7bd43818391ffc263b965cac08689850abbd188e6f9d6e90710957485330d02e85f66d94bd0cd747a3833cfdabf19824885f05770cb75b430cbe8e542556d30fbb3823fd9bbaacc32e54b08858274f2bf4d2811db08fef4ba1167dc4c553be256348371a2496be161b111f19f245abe84ec255cbe084d79998e2c7cecd1,0x1637a5d0e98ad6e2f51d2e3f81757aae3e38b42334a3814ba7e72bec1a8fe7cb0cb61c66f6c7f1980406852c2a2a65c9569e319994fc9453b4176b4539cf2c16770f0decffe0bd3c056db7a0149f656203e6c850e7ac1788640803b3f3b794172cc85b2332e331aeae1946be9242d2ce666dd4e28ec13ff13fcf10924,0x16e09deec6bfb6d0a63095ae01913cccc0dea4d1a3cd9f837a19c9e6051626b5743ac72cbb742f42f9c2ba5b21d0517f8f041b2aa36fd8d808a06f579ab98120588fb799efe34d83d18f091ef256665e5e92f486bd9574c88b1b258327512b961f072794b5e4068bd1ecafb67b853ff3df850bc2e2c1975fde04ea7307180561278fae12a8,0xf830719abacd29c849fba44b54f545e9f910d65d9f633dc9a91ce1d680b747cd4988ab57e10b2d0c12576131fa5f44b7b77943524bac57f4132cf4c6846ecac0ff7821f74415c5ea91bd2e7d0b79fd5fa516dd0fed51ae0c2223e8d6b2c5fe26ed5d32d40f26f7e436c13854ca795dc3c43659903d8ce600124896f,4398046511104,18889465931478580854784⟩
def code6910 : Mask := ⟨4101,4123,0x211336429570a8002137536dd40c17909a20120f6b2de341c7950bd43c0038030492180232146497405d0b0902dc6dcd057bf4043193420104088a8d8b539f78021010386b22361a3291a01a997a89c9221647113011c0a8dd0112103cb181a13c136f35029630304524774d800a8344ca04364651821b8e02114296b004a6a888304212a1da0aac8131b30e232813cd00403a97a0bc20840520200c00784cb0ab0111586f54a8c424d601c280c11a5140208a50e37834c34b8020e085e0fdbf92504c2e189423870236050da42541700f9446523292ca860a1215725a93d125c3b0980531404ef6114453505325490c522e0058233044104688d149f4b829994840473779b252e194144d0e163b5f5787f70c3c5a840ccf10502c0d14dec6282e0260b0906516892d980110b061487210e79d5c00b45466a0020680856d0d7169ba6a0ee88ecc41da610521d75049d0bfb4c0c7422750d34873d18001004b03125d4901843c912c05c91d9052713b247489e98bbf592c0f1a0044400882042c158009e17e83ecaf527140446c00490acf30d08acec00a85328f803aa089740956b1ca122e5348a04613be434a94e80a4098549104208650b7a2216002494c62cfa98290eaaa01b913598885c10f0c44804af801124394e7ea0eb01184130380301f72b410642c2bc38688fb821105822c0c8802281ceb809c0354745341b8a58,0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000010000000001000000000000000000004000020000000000000000000000000000000000000000000000000000000000000000000000000004000000000000800000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000010000000000000000000000010000000000000000000000000000000000000000000000010000000000000000000000000000400000001000000000000000000800000000000000000000000000000000000004000000000000000000100000000000000000000000000000000000000000000000000001040000000000000000000000000000000000000000000000000000⟩
def part6910_0 : List Block := expand base6910 ⟨13569859685721814533117,6964718785829351100471,2⟩ 22 0x3ff410e7da0f6616abe701353b0143c9f202624f355788c2c720d7fc5974b3fe5ce96c7eff13a6d65780cf7044d3a6d54516f81c52a7b3f1fffb26b9d33fb5e43a52a1e95a88e91003441b73ad52ed79ed92f44b5313dfcb7d239eb3ff4633f382c785c12090c896eac2f1c6b54049fa82ea776a61f96fc148a73fb5cb8fdb8694c1a50f5c0c94545ba7709cdcc67a6db3df22601027d0b833ff583324c5f1492d899456a7dbc93b2b8058406c5de12a17bdf45c2f73fb3ff531d5706ba41302dc886339483b6a62e32e278a61b156131feaee91df73ff52256b5187a97037a00defec6bcb57cef2a7dd7e5bce3ba5f1240078ee3fe5602e4c72201b3847502a1e29c92fa11b43a77fb1028e3a60062f8b0bb3ff5d8207a0292b9eb8e452995fb536df4605c1f450c12d78220aad3f02f53ff47e4ddbee354e32bd7d024afaaea2daa5c3ba6350671f69e059d3a821d3fc5aa0920ce1507417048367594138b98c45e8f53a6a0aee4e07cc98d9a93fd5c8e260b873b2c29b742649d82d946d9984f38bfd3ed4f95fe0f0423493ff55dd77782944e525dfcac30c8d0ef7ab1cd9d6039c5e69ba05f8818e713fd5d72dfbd4443309c8780bea687f6319565be196df593129dfc22030ade3fb5869b8c1b720f66e784181d7bfa7f13eb5ddabfba59bee05f4e79798533f75e3b5f0a0b30c7fff40021e9241c81cc16f75a57c4826d61f9758cb6c73ff55dc26d17cb99683648d8dc56e0e90c115453bdb85f55e61f5aefb72b13f85e48fb647dc87edd9fc00cdfa2cb7eca9781e98e85b6335dfba80a7c8d3f95e2069cb7448dcbe8140226aab1d87b82a0eab8d19dff3f1f616f8b3ce3fe4ee559d8ccfea2026144a65459fa97c0f0a89867075c7cbdff1ac006993fd5d80b4059605af64dfc2cf292bfe3e18852db8005493b96e001a45ce07
def data6910 : List Block := part6910_0
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done6910 : checked 2830402022303513637 17137956863882803919516975 6964718785829351100472 43008 1024 code6910 data6910 = true := by
  decide +kernel

def base3125 : Basis := ⟨36664463263780124487116465313298601807248995,0x2910cbfc20f2e44c5ee0315215b94b372b60a7e82d22cf853a9aa9b3af606d958be5b2fcff2dd55cfb3539e2e37d42ea0f2475182ca9d26f8bb84423c9a4c941d369b620590aca390a523ace0a736577338ab19a9474014af9751dd710af73132baea10c328eb1bf5de3043a264168f6260d7e84792646f1cce96556933167ecfd4c0eba06,0x2006e4f742e03376e3e9681b01eb87fc6209f005fc0eac90bcf26977becc3bd171716e59b3e792589ba971bf32f511db10c75f389e535c78192299f94e268ea781fa911a0e6317830c2aa104876526e44fa449bf3ef619e836040d7ae94d6653aa9bc8906bccfc1dc63c0bef246fda3bac6aa7823d4a3595ce4a1d9d,0xe39da1a8ca2c40a5ac4f6c065fc1191517d1faca37ee935de47f3d8d631d8953fe1cbe5d34cf5d3bd5dcd046af593b323ea374aeac8a19257a82bac73f70c2a154b42a57e40f60d249d1487904f742b4bf8690bc59cc45bb54371db3a9ef20208c2d95e320cd78d4fce7e9f061e738ea551e874f417a957701a5675ef79f96163ec468b79,0xb18449756488ce356d0c273f127ff1d131457b348b80dc50df6d8e4fa598375c95dc73a968ac5518a2e5418a3ab22a8b535ddbac4dea0871009db9b64871c68fefeb6ddd5bc8b2b450065b3ad1f26d17ec6c76304f377bd527084e023494e5c1123afb5e503742e8d28c258adabedace975188c2a42a3884bc99e09,549755813888,18889465931478580854784⟩
def code3125 : Mask := ⟨4101,4123,0x850a01344440390c849ec1c1200428310d83db0103023f0d965da2308647f6421031ee0e9c408681196b04f6e5220205f0543946a2362a5ef4412195820d0100110076280883e10860d8e3f18a0006383c8e038926f02004098ddc4acd8259082f90adddc76b781f8203520784a80cd8997800bccc81160c1447d13805e3bb397b281f23340000bf66ef7290766dc7b5b0b960946424a67038aa9400e7c32c310e26a00191b288d0992a28319a0fb39402208a4610b164560816f24347b9f07d8292a03729ed8d9f845a3b01364801dc602aa8d2038491860c4b20ae2a8fb411cd04360efb83328a30bd0075a902403a05281880800cc06005004020b1de45001eb91d8d4e20646345f1c0540b7804ae984c208204160c811a83828c2930a9b4065610b0792136952cb303284c2a2c1651b03443a92109f8843c719a9700ac0600e156401a2787c0c552008b6d5827261ce501c59883c11183b486c7460e87a27e0090a7c2221ed9889839ed0082c4807520994c22d17536532708b425268d5e8005087491254244c80a80c8ad4a43bc310386107d875e00804459bc8049a286210641107400f12201f958d256c7345632a46980742403c6029743e5b348009e424cb09a56652c04a02d80670419029aa8b48890241d0e5207500611c19c102c08c92c724e15900a4695866517c8cc1074462628c191ac48a20060d4180138d34,0x400000000000000000000000000000000000000000000000000000000000010000000000000000000000000008000000000000000000000000000200000000000000000000000000000000000000000020000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000500000000000000000000000000000002000000000000000000000000000000000000000020000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000008000000000000000000000800004000000000000000000000000000000000000800010000000000000400000080000000002000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000200004000008000000000000000000000000000000000000000000000040000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000800000000000000000⟩
def part3125_0 : List Block := expand base3125 ⟨6610082551738499722293,6055118765456225507403,2⟩ 22 0x3fe50c11ddc8160154d5940cc2e07331d2174737865b2bd0e903bd7de1f4ffcf9b0d6c6da6b8459942884d472d800412d84e39c91fef7c410452b2b3fe47a16340f8424c297e8ac4467f8d489dd1db7b2259dc4daeab7dd20ecffd127e03868469ae25781a0db529cb4aa7f0cee557496bb0415e9be8a93ff2d0b6ac78bed34230c4fa042dc72eccfb1cda89e875a9bf16ceef3398ff540d9ea83051c38b03b13c1ee220fc93cf2e49579a03d26493aaa05ce3ff0948c5bb7eee0794385330bcd2e8c6b2a822d455d189cff3bac6814d0ffd0745cc0b2bb757bf351ef2373f0d2ef81c24d7e130cf0ecba40a350e3ff3ba29ac24e14956d35459e8cae854eb7ccbb5a087bd8396ff06fbe538ff13745a692a6fe4f5abd049e16c85583b4707c66ef639dfabbb9b29a8f3fe4dae0e079b312efdf382b3fe470ac235f58617dbd40f3150fb49c097cff540766b5a7a0fc1dbf30bbd49fdc548215c64ad90deca6737f88914a63fe37520c566405c53798c728e346263d9c7b69fb835dd5894e8b8e01684ff53b5437f76d849574820369a5127473370e86e134eac9e3c109fdd0833ff3391822d3296b11832172d7997cf06e501dd3785e72a2f32152a6cc0cffd285e0a9995480e37f3484de1b74198d8bd379ffb597f4bc5f6e480fe3fa5203f784188b2db1abc0602dc090bc4aade42798ccebcdb04f9c4df78ff14683a8f23bf43a300e064cc9feafd7974c755ebd8aadde41aef716e73fd51c1db65770705ee8400de9924467807c570f86442e4d1300f1cdf7f8ffcad6ff765c229dd4adf6ef3a4dea37086493ec9351dd2aad6f39966cd3fd3c8591c23a3cd9e930461f9dd1ae8a980362eda3d2af4a8c93dca5f88ff1377a161e6688dbe227049ef517af9b8b4de960180803acc0b1a9126c
def data3125 : List Block := part3125_0
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done3125 : checked 2830402022303513637 12953800546659046080284135 6055118765456225507404 43008 1024 code3125 data3125 = true := by
  decide +kernel

def base6116 : Basis := ⟨42939184693047805765452028526983781925134355,0x3675c98ed9780bc88d8f758c943fa197cc4ede30441c672210f9f5ed0a38b6c37938a08f063ef93eb0bb2602276967ff0aaceaa85543bb3af3cf7cf36a08b1924faa8fdff4ae544aa5f4276f15083093dce426b1a9ce7a69d3dafb8e33218cfcacb2308df3c9420c98ad0a701218cbbbcb248c1913495edb8629cd40f123bb82baf4b7b159,0x273f57e723a7191d082fd670bf622194da866e0fce653b3db97d4fd3bc2d7f9c060a7d3de8bf79fbc401c57656047b0fa81f9235c597d0faebf97f95db6a5465a29835b2386b427fe41513012f64bb4a58b96f569f0fc43bed17adb662178d17d1b5e0ed77e8121616f1a102395acdbf8a4353f420ab2bb99c2f45d4,0x2211e0fb58fd8ad14f2f06b7556e0de516c6326bafe03144359c076d7dde926bfc337c49c5424a2e66746dcd246f998591db6ffd6222d37bacc060025d5c616c436c63a5a0c4dfd84e530c4b34d01b72b6cc0445cc806c9b28fe2e7cd9c697b7442e151981a6bb7cd0ba6360a25d9d2b7209e1731abd959336f1368d3a5e5dd3db7803246,0x188d8b263bf90895b6c53281e708dcf91b293d168af841bc805b1ae103870e518d414a14b9f428598769f4ac8d5574a82c6eb67bdfb99de8edfa2d231cfbc8ce9bf61f0a5b77199b9e3af740b9d6fd8eab13011d90c0e1349ac143ec4f32bf9974a97dc7cd0080ffc80364d7594a2b74b65a0d349feff40cc5bcfa1,549755813888,18889465931478580854784⟩
def code6116 : Mask := ⟨4107,4133,0x68370058100198c08a9a1d02164450cf309004817881153439d4048921d281640d0cf30b284816081810031c800092040e044440a0701006867985941419d80c80a1de6065410ee60b002041b85852422082c8901d2816408042503284876b85013039542ca1219ea0654d06c20b22600730590242a442c0821c86124410ec60b22284788495001ad4240801c061654d00f10822083718490141b1c2008a1d8a12104067501220811385813031842888a1ce00440d04c201006861a018014231c24a90116e0604c061402020073984802412c80c8081d4e1604d04d309026875905003429c028a1004ca145490a770302605638510341188240981c4c1644404e70b2a6867b840104311c2488a1d8c065480aa70b00286588585300bd008812096c1444906120902603228511342a4c08a0a15861600c0075010a20438859124034c00898006e06448047309206831301903429940c89a0dea1240904b7030a281630111042bd80c018152c144010cd70a0a40169840014319c0801a0dcc104440af30b006067185903413180881218e61210d04d601204057a80113429082088a08e016540005708020834b848110329c2828205ee000450617012068550859430294424292090a0600c00760b20204590491341b4020010186e121050a73020260229818100329c2ca9005e8164400ed60b220075085940431dc208981de0124,0x100040000000000000000000000000000000000000000000000000400080000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000110000000000000000000000010000020000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000800000000800000000000000000⟩
def part6116_0 : List Block := expand base6116 ⟨4150750592335954994077,6552799759877285138149,2⟩ 22 0x3ff250f8fbf7030b5e49ececf0af418e2949d9b371cf05125910acbaacccffd4d25c21b74f30e094d2902a8ed3acb50156ba62cb5950cc4c67cad833ff511f115adda1f4ca77451e11a3c3f637af85e8451d2457110b53422f8fd16337c68170c22fef81000a14cbfcaecd10fe7cccb6cd4f3dbff551793fe49aa87a76f2117834984deecb20536ef2c76da2f8464d0b07dd8fb710ff8fac8fa86269738ccdc26bc77b392557f1b8c6103d95f7c4223f5c8f73fe58c851223d0439c87f0046bbbe46a4085e0bd7fcdf409ef0756b368f8ffd49585b80fafc3e71bb1e601bdb5b4629b796a86cbd934b45d710c9f43fe4d341a7ec43fe106ba43489f4b26956a43f776c96bdeec50bc051e58cffce1c90b4566d102ddbb34f6aa267083bcb52f978219dd9fc6453029493fb57362033493e29e4b240d2197cc08c1d81b12c09165e8cefbcc1b6de4fed5a2dff583148f2c195044c77d9ac325e2e7a945bab82b1413287bca43ff442bf14648e5d9b1904bb36e86d600f2ef141d26c1d474b0a0d8948a0ff11a0f183a13d55b75d812795dacdb7949b61172484e389abf618d7de23ff46c91b45200c25cca00a23dd2aade2106375d9fe8e981d90aeba7a28cffd20d448d1da11b7ed612fcefa5940b45f0f31aa324bd156c3211f0e8f3ff142abbe86e9f4fefae9a3db8b5f7e8ac4cdc934772c6f551d7cfd67a4ffccc3e8c75d94ccf7abb363658e97624c97224a863b1a1d9c37f5aa65b3fc55850415756ac11a1002a711d31eb0a31e967c070c2ecdefe20c8b438ffcac5becb7355191962e38c8098798c338ad28dbe740cb73c6c94f28fb3ff46cbde98f305af7567cece817eb5cebcb00258da68041e90c0b9c4984ffd3b0383e14b1800bdbd7021132f085d915593a0a83f55f345ff2f55d8
def data6116 : List Block := part6116_0
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done6116 : checked 2830402022303513637 15170701672302328126675415 6552799759877285138149 43008 1024 code6116 data6116 = true := by
  decide +kernel

def base5131 : Basis := ⟨62744232056260804782313383923080629864195,0xdfcd95328526b301808aa66bbfc5d8b961704ec431e548c232ab026259f00bdff95259fd75f55bb19476e909a4053b0542d08a282e805d95c8bf5f1fe5fa32f93421c4ddf2a5b14b70d268f571cf2bd5d98a28fb59462903fd6839751416709a60425f5a37ea813461f48d32e16bcc0eb53d61ce877936e9ddec918e8463136e2778fbc09,0x107b48ce4ed2d65e77cdf673516a12744761a633e0f1397d1440db30f97c59fc29ec2d0e1adb2139ba084d4a4d248adc474c948afd10d3f1ba79f0ecf5763372014de9da30905b09eb03b69242e1b206424e12399562c6aa5c4f1117533ba8ca3129b43a947e9246a3af7cc0bef43a7398eb580bc6db595c26f930766,0x9eef6491353922a360924287d9cd14d94a5355a0079ef068e2d2843b7336d930eee26fafd7eff2c8c341fd97847859554439708355141fc223cba4bd0c75a2dc52afd306e958a9967468c9ef4713d0b6da0383099671bc1be9abe741407f243da2b7152e499ddc9fd1d8c31d2d954ec22a3898cc579faf00be4aba104cfea9d3597f60ec,0xbb459d87d1d50bc6962c353526229729aedfbd00ab60c43a76dd70543ca85eb29543996b3143602b20d5269d4d000ab8d012a5a5af56ad33bc12b24cf735d9ab2066d69c39d169556fc7907ac08c53c49f73e14749bb5bc443ba9eecc4003952de70921084ed3c13655f4db06dd193c156334a1d3a97c5c5f622601,137438953472,590295810358705651712⟩
def code5131 : Mask := ⟨4101,4123,0x12931c41a714eb4bd6982310a86841188200211b24c000923202c736ec03c28c89d983b0c04a6628a21228c6561ad0911321233ba3130b28b14dd8245d65f6016783d92297140c11f46e280f15a38642b8e548be9260824a076234658094854224cf831180048d85200acf4668508268159206a17517c233b89ce80ac210f91134cdcc602516577a525281786003b80e9c00815acdcb007b129a04e913087f1704cd98e6508c6446c1233ab53486604041c4f7fd730802029582af235fa4b6725b209081b0c0b3442e9f093360f186822380436beda5252181510e10804980804d0c4dbf1689020335055b447416e958b2c4a9006c048d4922059c120b2192884e87412dc61ac00d85144558c5461ef5161248c20a8538210960580833426f70883b905a0c0e117492f12c460e9b91943d313a4f944a632a5c94a0520c0b696521434eb42b0042760390f05b4157198252000034a2110a6994db41c051c0be1c10204ad06da01173130800590c0cd9825551014d0202726b4c042c4d8108003d5ab0a0c078c1180c1440022a34800e9b2410a061014448226c00040500490f0d588cc1c6e85e022f7986d3ea12d5058042089010b54400e0048610d2804cb60a204c2244469380a2d721a86b4920345397ab67c0a425909560c41ab0d0e7a51f041228936ea0054562826302124455b835ca5f09a60050a86f3f6c8b9c814ec982,0x40000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000800000000020000000000000000008000000000000000000000000200000400000000000000000000000000020000000000000000000000000000000000010000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000800000004000000000000000000000000400000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000002000000000000000000000000000⟩
def part5131_0 : List Block := expand base5131 ⟨484234688544203445453,250487987848241546733,2⟩ 11 0x3fe503d2879d1b8906761a8bbe97417d30d8e6d945095fb00f77261e3fe4f5921f4e4df1a3a323ef387441b947a667334fc5c8f004eea07c3ff1752d2e1c4119916238bdf473bb62b33324bffc0579314eb85ddb3fe5024882fc35eb4ec192e0075b0a5ec2a53cd670416bb0e190234c3f66c5cb6f2d46a081bd0023bf6df3bc6dcab5c4d472eef0156db48e3ff6676cdf0c579241a1a2934a34a7e03553098bb97b3030c11babd53ff4110e97b04c3ce73c3cfb692bafb5446b96dedaf500f0798eaee63f46c9d74ce44384b7430006ab0ad64ff550b753550036af8797f5cd3fd5fa38edfe202149838b92d712f364039fe515c720b6308175d3be3fe59e3cc503fe1b42fe92508ed0624a547eebae2aab53cfaa3695783fb6966870a883782b6d821bfe5071a3c0596e012e662c300a2e3de3
def data5131 : List Block := part5131_0
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done5131 : checked 1956024223887573 32077430989866500812932215 250487987848241546734 21504 1024 code5131 data5131 = true := by
  decide +kernel

def base6519 : Basis := ⟨4269310112027029317474305304192391833010677075,0x8007dac048f4db9a9feea0704e46b8c2b6253b370c21a44405fee8d08e3dc2577be274d80d281b2375d528f8362f3dbcea7c9f7a8b8721fed170d6299d0ea9a355dcd53ef45b286454744db05e5b79e789639827941cfd911f9196df40da77131c068746813908629ffdacd1bcd8a647595e9db7be4729be5d4977226a387010a5c2175911f,0x940d5d3ea0ad66215a9c9dd4157bcd77129803fe87208e4e0be4ea78a96027baac7069448729217ae15f58f7a54c9d4c5f2ae7aadc09bf2b90278a2ae7b01b55b0205d6956b901e2077ef00504fda1cfda4bcab1cfadbfef3bf75f39f3013397b401501807a4f794cf96d4b463f7407129e81456aa0a4efc41d4478e,0x3531d78b6a6c9e9ad2e523005738d1d4d7ef37dc400124f913c9a8752a1d39500eebf717fa448e061ef9832167351d0516ffd4f248c90739274730bd0c35d803b3659df939508b4cfe7fb09cc6f71434022e9d9c8eac4d1d881e61f9c4a38c6d25fe10a725a30a5819f318d2bdee13d367017c1a748b62d38d1667fc9358ab9e6c8c784e6,0x3d8368b96410922765650ac6f1b98765a22e2d6a322c414705ff8c8a3ef2d0f068b5a6f6d4d180981f31a0551c49d3aaf11cc4c204b0c7ebebf89c06969f50eae58e7abfb04fa6ee7ba93ba721773b98fc8a58fe13b9b1eb42576e339e9c52013b44df012798105628c160c01fcce3c0600d95f21403591706d2cb,35184372088832,151115727451828646838272⟩
def code6519 : Mask := ⟨4101,4123,0x86d84e30597eb4d665465e64191d01078bac200f105219401c56ce23c50012322846e261b67b879e809f28540480226634ebc0090100da32a4d7366c0028915652333c10c9c283d58ec81de65651aaa3106654072644a83349ca156767d36512e040a8be59ab07f2c595bf02e001ba3b4de00e09a02c8a675789a8d20494634cc3e234192408c4a1cb24191e8451016106c8a528552d7c8de901494e9031bc06330802ea3d7192c0be5771502548c01f54c73e266813e80a0f0492039a68189501050810600d882a8f133095527c4494232a8020230142db64301cf29d7a1080d02b00530bcc4792894c485a4026b90870c304140026858949be0c3d128c9006020400104123480bb2003a578018e05d478194000c2188f200215041505402f508c00b7610ab800a9430903126f12553496d13020c71194112052d31073022c07ae62144048b32ccc07710b170739046114e049ab81de048422c09a90282a422885c5b854190a00012f3aed0dca105c02d695e0c04f249144819d06b8214e5a7a8912ea0800080010038054e2216e9a010ac8d437d581a0cbe1118b793087e5b91270a32c0cfa592884710a800bd6d0a918bd70c0185571c5828c314a0b72b66d3682783038063810d020524d1473399224601cba6f0c0804488302204130e194cbf4137f5204f4034b8c35ba404bbda9a4498d248946106a31a91a810602091f,0x20000000000000000000000000000080000000000080000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000020000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000008000000000000000000000000000000000000000000002000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000⟩
def part6519_0 : List Block := expand base6519 ⟨22691163972031617736525,65339958004478617184405,2⟩ 11 0x3ff5f77db872836f044c41afddb9f1b1825effb33980e39706159002b7dccd823fc6a10f764498b45a743886616a31dea485e5eddf316c0d2f352ffc2d5c9daa3ff593a00bf8da7eeb42700b58aa5c3b348179f09e2b8e392467f0008766b2bc3ff1bb2464b686a6cabf62318792b518d4d6d8d60e7c8479a5ea6fff57a20de33ff2ea40529803eb8eb086cb94ae2fb9c6b911cc2c81811c4c79b0063a339adb3fe59c3c9b6455f18d0f008bdf1264ccae5c9659c5c53f02631030017b6241193ff5e38b1a36753b4c531c911c0fc7f116e16792edef21566d40d00140fe56f93fd6856877808b3d4ebcaa180750c9fcb6d7d24ee72d126f57080ffc85310f673fe4a52998abb22e26b6ef169a00dd1ce245bd1ad5f274b89c697000b8691c103ff6b6fe1cc3354d753924271fd4047896a577663e3a30d4ed10d000b6eac1233ff4e95a9ed5f3436fd48a325abdb46388ebe8018e002893e3c87001774af6f3
def data6519 : List Block := part6519_0
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done6519 : checked 35524037265407397 120180881472737301693204845975 65339958004478617184405 22016 1024 code6519 data6519 = true := by
  decide +kernel

def base8581 : Basis := ⟨59895890228321399711838579697152825284115,0x430223b51c82db326e2b13386c21c00592b3b8199df0a1615cbce77b75797f7a6e2332ceda2614e2388e032003df9e23d017c9b9089ed21c9d7ca819e4f57cec4e438d5f03ddf023166161d47abdbd772402ee2e626753b408473f06c9d7b95e30d228b755c4eeb7f17a48d72c8e90b24bc53291e7e38ace6084d003f48f3e76d7da432f3,0x50cf99d710bf16fbcd100b2d684d92387ad9666620a425a34bce58578bb30927b125d51d368ddc6a4baee81f13c4e9c3defa1bf8381f2ea456e8b768360116a8a543d1c2ce78469540588f8b60bd26dbaf9002e5d2b47fb93f403e70976b0e21fd3da59397684f4f28363022fcfea4014e459c654b67acb9625e1c6c,0x12b0f9214242d9d1378ae8d9233f560bc85e5faa3516ded2747a6ea0c9bc14a3ce3150ddf400702143dae795f9966101abac3ac5a851c73b36e539ab486a545fb75cedc9d34b85c6e8bcabf3b677183fdd4009ae927a6ea26a2e9d1e91331b9123519abf991bdf0a31eddf91723fbb7b9f74107d459cb7c47e20c9edb419c7c7c32f13b96,0x168a98acc90e66647cac8cf344bd377e6c9070f8543ea4bedaa45c5e85e1e4dc74e33480016f0c7c63352ec9e67458a41524d5668174e805b55263b4159f6c819a4729cddfe451f3b5883e1ff0eb07dc29eb3d2f97079ac8d5193ca877a1f8bf7ed3565cb1881e646122af72f7ef7c568bf62184ab8c5df0e915135d,68719476736,590295810358705651712⟩
def code8581 : Mask := ⟨4101,4123,0x120190901496a2d101107000810e61840180510dcdeee43220e3841754568038701954425f4450118305112113824140000d4041271211ea30c9ad10fcb9b01c40181200d51500d148f311ce182013700900509cf8eb0c0505aa5289c20005c5011a0598cb44f039c6e351aab16f5b8dd3a003ac010f3fc55600110c0408a08410825216603a24b43d1148945a4009035820e198841d4235c190502600639ab80035d52c80734eb40110bcf202143123c2578a1208ca21c5a2b15572814f016102619c040a05942a0941587680c01533a063459005721580f44c8719471442050b1184a24350020145fca01d12b04c148b2d40d857b0018aa8f14807c220863f02fc1007b2c610ba0050a6c3380e910240f6039e932a206cc412007061563d00e02c8200a91000e5a5b06016283008c44404706e9c016d85c7cd90048828279062a200e095d524902302544aea51c71c286c92010010c17893a991130b72d89008300140261c1506d939912a3c18d8052609068c5128808720bc50086355ac9c8151144017b8c280ae010028419410ac28841e829882201038334c0ebf92d840901040818881328cf23c94357a1905404bcc840150e61222b2050caa20c504a0446e2604201b00c10782d20d37a21a300b1c4904a23710808e20e0699f3b6924895444e90f908a805240c440d86a1080442b2229004607635c6d1601819eba1450,0x20000000000000000000000000000000000000100000000000000000000000000000000000000000100000000080000100000002000000000000000000000000400000000000000000000000000000000000800000000000000000000000000100000000000000200000000000000100000000008002000000000200000400000000000000000000000800000000000002100200108000000200000008000000000000000000000000000000000000401000000030000000000000004010000000000004000000000000000008000000000004001200000000000000000000880000000000001000000020000000010000000000000200000200000000200000000000004000000000000000000004000000000000000200000004000002200002000000000000100400000080000000400804000000000040000029100000808000000000000000000001008000000000000000000810000020201000100000000000040000000001000000c0012000000000000000000000000020000000000008000000000000004000030002000000000000000000000000420000000040800040000880008000000000000000000000000000000004000800000000000420000000002000000000000080000000000020000040000110000200000000080000000000200000002000000100000040000144000001000000⟩
def part8581_0 : List Block := expand base8581 ⟨391520779253226674617,244736368830464998609,2⟩ 40 0x3fd4155342c256ba243f953130aba6edbd9779fb848cbe22b03cf498ffd9e940da45fbff7dae6c237219eb8f09b717f6787a4ca488b6dc13ff691bab1f6b838212f01686bb7593e41412657e6e817aaa1d66884ffd22b59a4fe7a750b2f0edd5f8267171ced67131f28dab4d7d3cc03fb674f9aa274a63e6aa8355f0ed7a94a87545c8e54d996163819130ff99f17ce453d3dc0b4628093c6fd7a914f768264c990097602d77a3ff624a094da493a20e98ba1ec54c57e0a31a6323204916777744b44ffd96ec27171765dc0664526892c1607795597f8785f49afb337d9d3fd660145203ca466728821c3a91843fad36b62fdcc36a6201e860ccffd7214daae75902fd862ceaa155123868e6f9761f2d6c9f7c7c9bb3ff65668f01e9e16a60d0766a20cd1836659463800eda96803d60a60ff585d4f7a3472cf057e56c6644fcfeab03ae2732d254fa5022f0673fe47d82ae4ac773ce711145cc1b0fac2e8c6582b2ecaae876d49508ffda4241cb337f81d514024055f2028c5d01d8e8458d9a9bdb5c63f3ff659f409ddf87317ec11273a139569a5c59654356f4fe8d1212930ff1a800abf414e60b86e03665b2cf2db7aa5a7824addec8619c66ee3fc6938e5d5e2c0c027d80a82594159e394dedf0fbb8ada142f3e884ff585265af803557fc521fe2e80ababce89c261713a688939b8e7fa3fd5cd32f755c71f00ee880e0f238845e00feda3bbed7be3dee3e6d0ff94af20905ebe81eb8857250f18f79a518c76d46a4351974198f953fe467c28ecc65e8a527aa74f1a922315453cecf28d1f661d6f28488ffd972a90b7989d7ac06196689b0419b6fa669ba8701d0a7e4149963ff51ea5b8f0fed7a7c38fd82440878953d74e591dcd5e67d4ff2868ffd7289735a0abd06ca287e3b0b14887fff7e518c00ddea889ad9903fd6464eae8bd7a3fcc583b99f3b82317b52d64301ce75e0d992f5a4ffd27e01bb46946c950e7b9cb12c0aab12d1f91097a0b3a6349f83f3fc69b2cd2e609c00a2483bad2c89dc638c3ad5491e18ee3e62e5a28ff98a3ad3df69ebf3dd81584543dffe31258b7876b3a0193aea6c6a3fb696ebe78f02ac12ac8070c6bbc509f7c589f3e5c8e5609c9fa26cff19a612e4649d8ca70e2090241bc0de30f2a36ce058d599f8076f93fc66c8782a185bd49a7820b8c020545ddd38a348b53bb60826faee4ff995541b70e36d47e601480decf2bdf5bfc98ac3f4f2a94279089f3fe6a041855eae95c8b386f66e6ce8d50b892a703b5d01a2a5e0f3d0ff586532221c51353d42144738fe100b13e61770b98cdc8a2695f0f3ff46a57c201145d94cdb23d043000b66655da5a5af85c6a863ce764ff5a848761ca554240f819803dbfe5cb242cf87e43e985890f4e1133fd68e4bfd7620e9465e883f2dd892ade3b506212f57ac611705f310ffd9cc012b724af8795857fc0ad58d5fd6ffb971d3af29a60407b343fb6935b962352e83c8e8573f053f692adbe793b601c8b643648ed74ff97d2b0901526b226162d42b89ba25c7bb668a322c3fa9357cd84c
def part8581_40 : List Block := expand base8581 ⟨97731536797020677598,150647243190295611519,380647839650255094023⟩ 40 0x3fd667367b22573380ea05cd66f18d5b7affe5b3fcdbd3a3b5e9ce34ff96cfdce66943defea22e1411d14476deed6a6bc9183783284bafd3ff5c5eb80046963de4f0a8449072526f6486e3aed2d84a675e672c4ff5a6150af2bfeb4e1301c931705541b4291db3abf2f667a0ba9f053fc61adc6aec9039c11a0497daf6d593aaf20ecc0ae230dd6e008bc8ff57f2fa11c188bfc04c1dc7979069435a40153aa2a5b29565be6573fe68aced6331998d97180ca3d61d65debaa7a1df41090639244570cffda503e2ec94c91d15a9565bf386639342e6a47f966f6a57b5d9083fd5ef7d65b9a72226c1922e2600753c4b01bf997dadf39b72d279a4ff59a97d9e87ae1c62ae07e78f9b439c2b32688863840c87e45129a3fe5f068b7d47b3d0eb6910a96dda9a55626add63c2157a4ccf90614ffd637d9a2fe47cd948a76771b788ec8cd2eabbdce7b759fe521ec73fb68f8913929fd1907d009a539131aace48f5eedc657620d0d1b84cff5868ef9f93ba472b403a2807142d54f8339a89a5c24b81585c2923fe5110464e5ead3bc3817581e84e88e0e905dd63426b7e51d7f95bcff98df5a49fdd51efb6a3b3c8845c5743edd36af1e90cf9e5f157b83ff59f30c2e4db384ab308f3a5f254621c1f6e5eaf019ca6f3845eacffd3b5e2d74ba796d68264ca03db88d75f0deb1fbbab618c98048233ff428c01fb26229c0e399e5a290660dda7f4a6b82ca3d6a64f38a94ff5a7cb7f4aa9ae7149c02f1e0e2faefc7d5980c2eed10867919e873ff31da3ab9cd945e3e2bf12bc21dd02e95c99801e4b20ac87655ee0ffd7892cec09895d3c622b90efe116a4f61ad87b079724a57afcc653ff4dd6d451ca1c12fcd14814f0beaa1d6efb69678ea80e9ffe738f4ffd2e64f9cee0e99f43a5e48c7721e717aa8ba1f95ba5d928b0bb8f3ff437e2de04e32e193da854e4bd7c1e398fe72d23071d619c781de8ff996640b6b3dacbfcaa0d55953b8e9df76f28940d272c93e2f24723fe64ab2dacc55952bb2979aa59994c623e97dbf514888e5276cb430ff951e979960709459d29aca101175d71d242d8f9c7fa37ffd98aa93fd6015b24880033c18786296c011bcbba9b3a4fa6d44fe05f120924ffce4999bb208f4a9936fd220f665e1a924727b66fbe19a8991690f3ff688ed18108a08e6340390237a6f6c7e6b5e34f4bd2ce5ae7eb14cffd7f3933f8999645dde9a84a28b28c23ac018d145a897abe402c9a3fe675572e46692f5e1f0834b88e9952f2de3652b8dab6e3a5f9fe70ffd8b8896e62df89c7dc1feae6f788c43539391f24d0dca6edde1493fd65843b767a2e5e42a8bb55f9cae8ab7ac09144168dfe5e4215b4cff58094547d6299069dc20324b8e023d4181ba150d469180f9f97ee3ff124b70b8191f00b572d2987dceb3f12b145c3e30411e7bad45074ff96ea9f52332630d7ba6acb4d3cadbd40bc5ad1992f8b8593ce9d53fe63f2666d870dfbfc987b196f47647aaf94dfb00bf9a644befd360ffd5aa2e9bb9793851aa732120ea890ab1e82bb6b2af6f8f7b86cef
def part8581_80 : List Block := expand base8581 ⟨26758625795843735545,236235463328656720340,152799180548776888667⟩ 40 0x3fd68f066a38758427b48519db9548aa1c576e13fc453ce2780eae98ff9a8307d5ee1801e58e1c97fbdfd8291c532917332a1c8a2d57c2a3ff42473d303a4b97ad5aeb831e94cc5792e26101e320e6932535890ffd7af4c84901fe9ca947f0d14297915b60b15aa95d1c5a43e25b453fe49b6a7557501fe61b95f8609d4e16da978573af4bad6793c4d360ffcdbfc37c90a98afc2a7780b1e2e90be4b86a81e7fe7fa175433113ff1dea68ad072cdf36bb55de1ffb4572296c8de728c752c74b8b848ff97d4ba26d10409578a1b821278a07ce23ef987e71df98ee5df5fc3fe42cb08694c817fb71965fabea2eb164e79af301a0dddf6a30082cffc7403f8d9a20fc4c24b22e1ded4f03d4b8f81c71da12a040e462f3fe60d3a997985fc53721d31ee9c1623e0b8dd31e92ffae816715c1cffcb9c943abd299d1f82952b9b2f82a7677fbc6f44de0f9926f84ef3ff62c6e7f40ad88118683c02c12eecf63f5c64e8e900b67f6222960ffccf0d8ccc0e2589196d12db09dc07254e7aaa097ec23a5b2449f73fe5c72c5e579d1e38939670240f48c855543aa1e7c134629b6f7a3cffcf36011be3ff70103a9a7fb3de5f6a45bd29ae83c7309a23aea1a3fe63edd7246961324f09357ffd163059be2461c61763423a9d5070cffda7351649c27a14b785af8fc7753f63e3cd8036a38089a2f2888b3ff5a9b0f0a22980193121b2869f1599c7b4b6b802a0dd655386ad1cffd00bcc2f56dfc4778e8c4cdf0c7220de3ab603ef425fa2458699b3ff0dd457ffa030d5542b50bddcfd24572038e3c39edca2826ab9e6cffda129da0063f442eccb5e55423268aa8743bf191f4158a0e1a4f53fb6a18e259101812680800ac3d0f89eb1bbd6062ee57820a279dedcff1a10bf537a835afc56129dc4505e63688925699844f08f998b0b63fe5518b590765ccda16901b1496d8668c99ce549d302522fc1b4afcfe9a5b08ddb2a9d35ce6065b549e52a6f90ceafc0a01257420d83df3fd641b2d26266b6ddad045e9fda282bcd325db05472e3633b51965cff903cddd7f29ff4e96e6c1504875a992d4875c492b9d1a1b1d697f3ff52a26e4b04fbcc6fb90556d9190724370ee4728deb0e7306d6020ffd9b8d60911eed452ea56775a586336117be9ded2e6a19d4a2c5033fd5f5e560f3df21f8e98ee01388563ee974ead1e193a11ed5926928ff1a0fefaf6b698d751a077646cda038fda457c62f7339856210ba03ff564e1bd2a90db93632b9eba349170e7a435cb858879a8f56458e4ffda5d83aa9b58340dd004313f9a8d976fd6595c2aa7d4a7b1b5efd3ff021a4a01b58e51b0bb54743ac95955d09298a797847eb28709d24ffc9461c0253fe8bea30bd091ec9fa6351bcb86c7419c5adc1779d43fd5e5d328ce832b407617590a753a4700d3bd03dabc62677dec012cffced710508c7a842486800d45f06a54e5003a5d58318d9d06d098e3ff395cb045d4c1dfc20b17ec5334d78b55f3af77c005b681b024d64ff943abb8a6f2553971c489756c246e093fdb9e5addbc1872ff3cb8
def part8581_120 : List Block := expand base8581 ⟨23524241844679939547,241973012060527153001,57173007808604234662⟩ 40 0x3ff62a2943cf4b63b2f28d3cdd8aa24191f57626edeab7a92aaaaaa4ff58d76d8678bd0ab32821b7a76b9b6a656a570f6f67de8e6d652833fe5e9dcf72620ce63f48e8cee0c17cfdec5ba6f6afec5e2b3e8a89cff99bea586ec86d61d641025b5b596dc1cd1f96e7b96848716245933fd614b8628676e417a984dc5367944211d059c03ac7f5a2db708d00ffce7372a968ce6b3ff2adb210211398a6475644447427b93f9746e3fc6a065c06cc170e8cb8010055b9843f0c07a08daa879e0ddde8334ffd5a9b9e9db4107f316671882fa3a0736a7ab3e8a6e3e97401826c3fd531157799c8765e218d009976653da559b71eaec7379d7c65ffe4ffd54f2d7fb1b7ed49802f0912536c481c4fb94d3b62d09a8dee5413ff65ef0aaa35d88705b080bbe73eee4ea5cf66407e987669d7b6558ffd11ee3b7ba7290b56a62f2a25676ea72c7ab221aa3ec8d6a80cda3fb6190b99db9ba14d198654a0ab804e1c28174634b8551b143859dcffc72cfaf17f3135ce4ca251709cf86b2c733a22fdc292944cd15233ff5a0a32a9bff1e65e01f9f2526504e630ab5ef7c93ac2bee3785fcffc6914f04418263da28a99902cca77c1ebc1a7e51fcb1a5538c88e3ff28d312a48390e0bccc7d3708ef50a9420e9f6ebcf8d6a02aaeef4ff999dcc97e66534e6dc294e413cf0fd7f1eb7e46012b18f59d4d743fc68d3d77c4a180b6e603614c51fe95c7de5e5761022cdf974a1968ffd891af703664fbfda8251e120aa06849bb992e9303fea1d8be76d3fd697661b63d9e8a57e0579eb6282d25530de4f5c708fe12c164754ff18a5cf5f536e59ae5220f52351b884b75796e3a7e314897996f253ff657bf5285096d3a868d61f8db59d0c7e619c4f2efb6679ababe34ff9171613440f5bbd91c491b92108d12e12d95f289c6f4982b73c8d3ff626c8a73d9d0cb6668749f87c2a63e9919a37e5d8332738bcbc88ffd8d1f8fbb82c03a872acfb931edc501ea9954a30ad17b149644b53ff5a63aed6bd15142b088f95042a9ec8ceba63c4473ea291365c81cff59157388e298c174842d1d56b47b0cace5188aa69b2b891649f113ff6653f054083cc4b63a2bc7e2577a64c207ee6963c75666b43ec08ff8dfe5e33bd2c8432126a11b3be6238499b67051dc34695c91be843ff440f4d9f6c20b3a28c04dc484b46077e9c703ca2341668ef13b6cff8e9564179e00c9509e9a3d3c4b3ed6578d34c4f01659a408191523fd5e7882bdca1e196240a36f6d858fd9e92aeacbad0d2dee040e070ff9347590e545318b7f26d440dcefbb990a56ef4b3fe3d6f89645773fa6802d5e6173caf73f0134e288f358aa316dcc8c2e2de14936bda4ffd89061a3aea9f452e2377a2522c58f908679d034b0db9a72179e23fb65024dbfffeb9b9f304e4d01286797180f52cee69232472953624ffc4b0e448979df7c6cec1854ee8ae5e1c5f6c8f38cc618849aa4853ff56e640cb78e0278080fd1753ebd0136a68e316c9da967a2108474feda72a9a972f29929ca065068c26aca6b79f7b6ab9ba18366ba5c7
def part8581_160 : List Block := expand base8581 ⟨61048371749960580445,227436996846995072485,133800500478485366402⟩ 25 0xffd84d0b000fa8d38b9a67c197578b92afebea714290a59278b4ef73ff640357e222ca7dfaf869211be289d34950a58fd29efe8ad0a4a14ffc96420c51395e200bb14d3feb7c07a017f64f8e05513b56a807873ff640a6e8501fde4e4304ebd815b2ad8e7f86215a493c26ab47dd24fdda7b50692dda6f924c00ea8fa4297cbb1a9be73b9eb56ec6eb73c3fb6879ee29d6a6bcd3b80fb3e9012747e6fc9f38f055d20d95d10f8fe5a6e1b67d5f8d695f604d7059fa1bb6d98fa173f9c57774cfcac93ff4f3dee1ada9c87effab624bf8da6a1e96161393afb12992a3a13cff981f68cb425aace31060bc292ded8edf5296406c32aa9bcf2c35f3ff0e2c782c46669108bb63efbbb94fdfc205afca6590f673e62f60cffcc1e0bf4573deca86095eb3c9b17654f87b61f7b1941a699928983fe587123d974931b8978ea7d1216a2404832aecc07b76df99c76724ffd1f1f91340aceb86dc4536ebe1fee5146cd942ecab199e04a0d4c3fe6735bb906aacfd2240bcc892563703ccefe386a782fe49e38589cff59b22c2ca48680f2323a6f07b4c08ac27414aeedf89b962dd3e153fe55df6a2fdbb3f4f499493587a9c7bddaa65f7dd8c32640576af7cff5a3b680d539e0303ce1643f0d4dd4e561fd92951eab38244f1bf33ff5bcba1faafab4e12d95162628d94549e75e0bd20030e9a867afc8ff984e819d726f536634267aa173391d699e366cf24fe396663dfb63ff5058634a53f29bd8e0e11144f20e7c9818e39116b8a27029d8964ffda6a874dc328a4b1ee3b3eb541031b3f2aaa28e32eeca403cf9163ff49acf9b4d3c4f30f09507470c5719278bc67b771f17e7215edc80ffd710cb9f0817cc60bc441b3df5fbb352e178ff31ada0a6cf4c54f3ff672fe190843deaca789532b9b64c77cb74a4327b094e8a1545e54ffd680efe540f5861c377199b211e41b86142b781ec0f8a184ec83a
def data8581 : List Block := part8581_0 ++ part8581_40 ++ part8581_80 ++ part8581_120 ++ part8581_160
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done8581 : checked 190885054729846293 313779883464895658866055 244736368830464998610 376832 1024 code8581 data8581 = true := by
  decide +kernel

def base5150 : Basis := ⟨11006108554244445597856168286015043521475,0x44690423693942407ad881adaf20fa1da9655cbe7de9130f8d3be5b4976fcb2b2f95015169e2b44cc1a08ba83d813c5881e27cc64b53231d57e11cb032c13c10365db890077fc2a2eab8664f243666d93e4d46c358d5129c6c0dba565e016957092a201fa5570b3ef1ae3f3a4c873e03ac5b36e28fad67baa5c9fe23751c3671cad7af62dddce8eb33dac184dbd94e7aae89264b48afe9a425954e8a35ece3a0404e3efb4139b2c7f951bbdc615aa8542a254ca34327f17ea7b8435d024adbd922b276bcc72ce1daf43f14be2af5557b915d8badf928648a27639cb032c290bb8dfea9234364587ad10195ec4298cf923f2e1ea056d6c7457e18addf73695a6e6137bbca1,0xc07622b7ff71346166aaf5b7bfe87c1e3f3aa55fcde1a9b813e73c29458fed5684358a45da9f3435f60f060dd4dc6b88548812fcc8a4507b2994ce1fd40c24d364c5f60384c8aa95b54735faf0a8572351b03673620e70c4e336232f15d9f5b45612ec7f924ac435874960ed7f4c8b56c6732a486af95140cd5a64e08dd96b18b445a3adb6d5eef9843669ee1e209bc152a5439d29ca59897de855217f9a94995729c7125b9ad6529fb39b710e458c59aab52b388ab5bf1d138f763e2d783988cb4e59aa0c34ec231c860f54480a682e06eea8803b671a4119aa4801d287330d9b38c96f63d32b188e9e6f2cc2fabbacca102c9af482266d62b57f3b,0x44828a6b0229060717b22cac546e8553e7cbd42bb258ccbffc4b1ee1c46b22d381a18a92a0a264a8bf1a33887b455856dc5505b11c640ea36474f0cafc840c50f0fbc218f35e819187e35e15351721484891c16eaa914281366849c961afb3000703c7362e7a55960305cf8bc76f4665989b2c685ae64687c85d4277bbdf25177b19e5c01cb37e1d58c81681ffd93aae682bae30cf1a748ea42693a2d1c0b085fa86f14b1fd59eec50eab07aff4e8960658ae5f810275f7064b785ebd8d2a7e6c2e1627b2358f3dcbcd71c86ec31cdbb7beda0966472545a2310523865b590942b0f78f1908a594947f81764ffb7b5f47a44e7a72889350b0a1262b63fbc7ca7f978f50b,0xc0bdf1e4deb958a72bea2f11478838f16814a7d231d6138ec6282ec1f2418928bbe259239a9aa9ec4706cd393dc8a97b3e2a195c4539eb82488f4433ff60356f72230ea07633cff1f624212e45a5a298d8cf8cf5d76831dbb39b8e14e71211502e5be715180db2ea1a47d36837809ed8967b87799bdf102562827b2e30e9e2af6503362fe48be87174d0e12cc27d7ed1e408b5ed66435b9c1e5c49cfa440c550c82a514842b952825f3bf3542e3d8aa616241d67d145f10a6db9786eec178774e78166cace240d080962730b8257e4de1db69b6654e12127064726661376b86c4669585a99d3c2763bd129912037b469614fc16abe8e617fe101988,68719476736,295147905179352825856⟩
def code5150 : Mask := ⟨8191,8209,0x447b4693401b014705504a0009610fd6347604597a63abfea64435ce5ab219d5836092d858e03144801b44429640008c8012e8d3a900432705e29a19d01629ee1001c0d84b83565628a04d4916094c688a180e04374c310b08b811b532d93c0aa7f01809b512c4a00494560508000dce16c980a6b80942c4a81233d84c67aa1291d15081d533a14838816831003564e0a6db12000694b54644a1bc20542377464400a44713ea5806536c50a0aef8aa4e39670064a2390e0d0ca66015b02d4cc1274aa82b93c41932c400830f0b460c948c982be0f3801d9c0250120dc03d812aeda003604a050122b00a28400685006884e39c271466561c78481d9f03e514c9b06f8b33df521d243121a49a0e0e5241a4e80902c306b5b8a503ca21449b2158189c55e820a644d334809a76a4a11c5c07d210144b1c612817063a4ca4c1328842d23a8d1332d4b0a8c1f2e60045165345ec57694423666b8dd0a370e412803c408448118f38499d1951680238c91dc289125213d06ca08a102478aa1035027680851000618946b6c995823ef08e3d2182a22ac4ba023320a910a8208c908d689fa1304177020250db20840b5543cc29400225c0352d10e2893276a2a65a422f204861d241881c360a8e40012171f073a562d6011a8c9200b1436258473332e94d549e80438a361269882000565ce04f5451a5af88840081416c290e824178692492c84b6b1930b650e959089a5a600b021a02f400d8ba2b0008c80545117988090096503d035c81108360038877cc03270027f0002171319e806c77a007741ce88858aa01142408160b614b161faf820b343bac60940621d0cc888a533954652961c0c198762a529c00d238402684dc6843531a0634808bcaf38c2a3a97054928002102c706786312f0313994c0a8036cceb0b2242cb2832334212a440e80d853c903812a137288202108b83480d5e556d24b02304168fd1ed7c06a0543e5ea803181b4812491a02062648c4b1022a28693818b9170825fc71f895c02910e97b0b3201808130399cba412f08f210a88ea027341ebb268002cb4443d0e8ea7593834b201c1468ae680e600370c50a7089703695b88b47bae0048f00d78688809d3f4f8c4aa6aa8b4804883021ae210229400051382261614d80051140929f36a07ca9f208d0b74e5c08a8c913190a0b0c8492c3342511919cc65248c42c6c1454382118e418c06882009040b2b3042039f0532c066c17a0010691165505843992b148c2089bc0420b9752ab0430758c42f0ad04aa7df2030060f7c1eb343c2a2525936823ea84d9692003ef4604a3b489274b5088872881870d9093f37c02bcb0c7095aca93be4624535d8381161ccf71723946d546a88a1f54346b8030401992128cb8a2e1c025c453297c2c20108382842b03e6a008821200fb1a13a1a7f09,0x8000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000002000000000000000000000400000000000000080000000000000000000000000002040000010000000080000000000000000000004010000000000000000000080000000000000000000000000002000000000000000000000000000000000000002000000000000000000000000000000000000000000000000010000000000000000000000000000000120000000000000000000000000002000200000000000000000000000000000000400000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000800000100000000000000000000000000000000000000000000000000000000000008000000000000040000000000000080000000000000000000000000000002000000000000000080000000000000000000000080000000000020000000000000000000000000000006000000000000000010000040000000000000000000000240000000000000000000000000000800000000000002000000000000000000000000000000000000000000000000000000000044000000000000800000000000002000000000000000000108001002000000000000000a00400020480000000000000000000000000000400000000000000000000000000000000000000000000040000100000000000000000000000000810020000000000008000041000008000000008000010400000000008000000000100000000000028000000000000000008200000000000000000000100000004000000000000000000000000000000000000000000000800050000000000000000000000000000200000000000000000000002000000000100000000008000000000000004400000000000000000000000000000208000000000000000000000000100002000000000000000000008000001000020000000000000040000000200048004000401000000000000000010000000000000008000000000200900000000040000000000000010000000000000000000000000000000000000010000800000002000000001000000000000000200000004000800082000000100000000080000000000000000100084080000040000000040000000000010000000000004000000040000000000000020000000040000000000000000000002000400000000000000000000000000000000001000000⟩
def part5150_0 : List Block := expand base5150 ⟨90911207252417471197,104910002164924415741,2⟩ 40 0x7fe56ce505e8684b8570079121330b46501f58b12724258820cc7887fe388c53f4443f01f0b3d6f3fcd34b3f1e52665370b368aa1e05d17fe4a16f29bf80fdf992368baf661a51900f77392212da8aa409a597fd5aa9c929dc1495a9901a493d8384b4b9737b4fac72f82f5aa3ec7ff2e3a2302ef8b5b80a361e3b4b0af5d8b4373f2cbdb49125702477fd55696a9ad4c6e0d170d9799036df02abf3aa091f88981ce08c307fe44dab44c934bf8f601812aca5f60c1f4f16617063da88c6d412b7fe56292b7bb207f3641087df696a4711ccb181d1d3dfd89aa8ad1e7fe517f6983af48860d223570209aaac04a8582d11dde7879b33c147ff5a31553d55dfcc3502819801da9f883a615a3022ae18f6987d6f7ff56138450a2ca9ff12053c313ca0d06d4998b472cd6990d961f0f7ff1ecdc2b5ec522253f73cbca46ac7dfd5a2cafd8581a8c272aa3d7ff3ebb582db525821a127ed15799cb491f26a08c0122e908067a4d7fb55c3172e3de54e74d07d26a5a735c75862517cd459684229f1207ff3683153b39f6a72c13f36503bad5eb3abf5c47026538ddc55f987fe4c2e2476f3f91b3161c2112713f51a6e2f62884d7ea8940ddd1d7ff4678416fe8bccc39f20fea1c5a59c60d038257f46879064e06927fb58f1641eb39c8a62509a333fe384c637fa3b216f044858a65b5f7f95acb5c2fb77c08e92005c72c85f572c28b7e36c1b6a8049c2a1f7ff57625b75a18a9fb8b3d98a065019feead76181d48d795616444c7fd494737941246a5e7d13aa191d9fefe648aa7185789a807a9cabf7ff520c763c676562a4f1865be59611efd3f670aaf73288e91077e97fd594a88ec163227bf0021ffa9a01d4d4fa57a698c1bd8348845c97fd4b4c3032fb719c665171abc4c5d9bb3e36845e1f404848fa12d37fa5aefc09700ceb0d210298b8a98ab534d4a550d3fc828342f1ec47ff1bd1d50f265e4758f45157d5f326132b27ba46b481887fdcf2ad7fa58d7c518a9e8d2f3303e434c3e3fdecde1c83d6275c7c1ee5a817ff4f765e8d9bd76fb2d0e9109eba9052909b93e1a984c8b8a822237ff57af217c8a3663fd5049a0c52b7bcb5c6186e1416c89079bcf8b7fd4b9cd46e8954e39a519bd3c3bf5ee75d816bb31086884c15cd217fd5a71e58394afd589302eaf9a9776a56a2178bf79362844fd1c557fe495f21bbf9fc181c51490e4f012d50a6a9ac8a62f2a83ff590e77fe53507ddbde290f0c108bd2b59b84afbbb77f5284d0b8a8667cb77fe58a1bf07fe3169d9404d8642ccf8da957f888cc6202897487efd7fe3ce7daaf77f6b57d53f599ad0a9a67ad79913281f158910348f57ff5a1d618a73ad75991078559712349f895a8fd2efd8e942f9cccc7fe37c8ea3bbc740a40f26393ca13b9942121876c71135871b932bf7fb5afe8ef6f4a88d0f800037d894ab71932b8094b06df8132b23487fe55905cf788a1495a109c086b1d92a577da7377713ea8668ae8ca7ff47daa91ebb1833bb91e6df072af6feec77880d2a0ee8e3108701
def part5150_40 : List Block := expand base5150 ⟨8724056528075948533,100080404790051046768,113481741907318636247⟩ 40 0x7ff2eac1ab0211e1e72b39f47f3b6e1ac379da05b72a9f8c65a527d7fe528e9865f814ff1fe1527bc6da9e8250538f8a5bb8688bd652bf7ff471c0a7a7023483cb3c67b58b0a1efdc1d7952fc3ff8c60ac84f7fe54590cc9375f9fd1b271f84ee54d811c06956cb629084790bcbb7fd58c6afde34d95982d0cf02bd002a3090ba9e645b55e81fce18d37ff2da783c8b857aaca1401b19cad1f19b2de96e33312a920ef88547ff5037cbae407a37da72bb3b10275569180b9d96f0c4f935b4ab097fe47000207077b3a56f20a77b19562154f6686bbbe9f288335fdf47fb5af35e916ab6fbed3015598e5cf85838438863cc317806e0d97f7fe50c4e41354bfa8ff41b6d48eaf31b3ae15c9c489cfd80cc35e137fe46197f3dad57874ca152be0e5d10ebeb1b6a356cea58bdca27637fd431b8ea4b40614d32184fc8fb5b9d235aba6d1fa32c8160da7dd7fe557744ed7a9e28a190ee855122e2b50fcd75e0e9a458711b9e5f7fb5a5711cd0bd726e1001c597149020542b17aa93578d81786e0ff7ff47ce2607358b0522947d7bf226aa9a61fea4d8b6c428f4009f357ff3de5255109e4e531f3ac9661151611e60a687009372941aa8c597fe4642f0a5b679fadee1b77c00c75d43783760f2f75978a29a07607fc55f6925adf8e6f21d075bb4b9bbca965faa9c12a6ba7f22d4e787f85adca51e9e143624f0038220ea0140f4e59466ebd6f7ed8166027fd57e94371a3a7ca89e0451ca2a65fad12bf827ec204f84f4380387ff594d46a6287aa33194a77b50b62bb8cb425a5dc24c4905199b2f7ff3c480e09d3ada205d301b71b0b77d40dea9db295f8690adefae27ff4335257204ee5366f2befe441eb2b2a5fda113085668ed32ae277fe4ec6bee9aa1a7400913e99ebea5758cb5f68c8b948588522753f7fe33dd0fa97ee87f45434d1c12ae4d94781b9b173f35b871e876557fe59fdbd66e413e03db044c8cceee5d679ee818c00bee864b573b57fe509d7572c76eca8f035e4211ef1cbb1eaddc600d37582148e82b7fe539cb5edfe094e5bb08d2266d7ab8689228e129e40e856c0bc617ff5851db71c5fb69c30058ed200c9c1b038586ea28e5e8def22ad77ff525c493838e30342135361a953502c2679b44427b458d9e9ed067fe4ee26f3f49f738c4a0d3f5907759d4d3139739ffb0986cf486b87ff4159b861434e9e8b81e38696236bdd52e1a0d3696f38abc2bb7b7fd595afada2a140ac4f02610eaca009022ea7c22449b88358171397ff30a3821534adbd1c647a670e25bee51997a88f2bccd8f09b0df77fe543f86b61c6d42a7b0db338e1c437bf07697e809dc884d88117b7fe4f2bac2c876571b0a12b3f4f1e7ba9748f7c89ce6f78805df9437fe4fba86c13e8c966e6345aa3aa76e8ecb2b3fa6e77c28c80805077f75aeab7613b81ff669001c9e90cd71994cb8b13db58b7f603bb1b7fe37d7c2f0eb1d3b7c74257e3028037fd69e3275d74fe8f7da32a17ff55b2ce6fdf940cdeb0627b82ffc092a34687a015200928cc87a1
def part5150_80 : List Block := expand base5150 ⟨66817642363301410717,53809477848177698603,121384837313648938898⟩ 40 0x7ff4f5e3e12ef9f412480c1da3bf542945b23843ef41938cde07ed27ff59e99e7e382113a18056265fcbd77f61e384d0a1a388ea7d20697f85afe8b08548a2b6b100004472bbdac775f801f849298017fb97f7fd559061aef11c4ae5d0cda461f6c204e49667cb0029485c5def8d7ff55c39e8034de8c23f093edab42778ec3468954177668aa0984de7fe554ad5ebf99d3dd6b16e07237365a6cca37a4042e7f87fc7b5687fe5295d146263ad786626c752727f307b0abacd0194ef87202a6547fe38da5b78cf65ccc542c04031da3157d251b9b8e859082f4c83bf7ff402e38218973e009b2d49b83871947df8f9c65cc18190ef43e207fe343777e9e13c7be3b411f473276d09cfa66105508548b6d173db7ff5a9e3939d087cf99901244841be7f171168b1068a9c93dce5ea37ff498bd56c19326446246d9bcfcce256c20dca8baa6e18a0096da77ff4688c1307d8a8e9f4151a31ad172cae5cf72238686c8dd3ee89b7fe3cf9602b13a5e5e2d1f27ce41101d8746bc455fb3db8187ea3627fe4883077a8184ab56e15dfec5cf3176e60977018a28189febe8f47fc57ff3e0181776511907b9c5d40a90841be94ee7a75280d014c297fc57926c14bf0c9040109e47355267d87b2a6867fa37c83b15d8657fc5897b535574aa7a1106d3355b26fb43e2a85558057281a115d797fe5ab5d50fdbd76334d03b65bb6aa9d380f68b4b6572c89954b7d17f95ac5536d0e84efd56003a795818eeb3e73860e54f677fec5e4dd7ff570af06e2492c853d07ef0672d90fcf6ae8204b3c9c8c1c4f0b57ff27b3111f8d6258afe518becdbaf14f73996fc5fdbf590c5e4dc27ff48c1dc83fe170ac8f36a8691a49d48d7169cfc5bd2692e96c3117ff267c31a15d1af2734596948b634d2c1fffd0f4eff018efeb66c77fa5a346f43dc87e196000cd404c335d608e576f82159f80f6911f57fd58af1fa62c91bdec807f3ebe678fdf7511938a39b1781b1fb57c7ff5842e39638e261cf8068b3bc9de24015338c3d8978991cc29c387ff1bb73b1f52f232304707c744679f49f65174a41eab5932e9d4487ff5acf3f8a3935a382000d70ab1c1aec09ed8a846a13a935d592057ff4ba932e411e0e7f1714ce84b973dff6db1776c890b28b98c22077ff4fddc5841ee56ab2d157cf6402a4d4d955711c2f5c48edadcf177fb598a05d0d9287994301956a7d20f3c9b096c3c3bc0c81fcd81517ff5a7eb7c8d35e7a56700d58da146ab76459853183ae18ab486eea7ff2cd467f61d8edbb20310e3bd25fc64b6c9b9ea898d98ad26c8717fc585347e88c2dfaa2c02dbae9dd505f061f8331bbd4581ddd049c7ff555f750fe40da327a3a78901f2f0d76e499a015a97b92d6301d57fc5ac00feb9ab7bb4dc00c14f20b7914b16b837fe6755817de655e7fe4fc67c4cf489cdbfe1d04248701fed0a29ab63a5b5184702f5d47fc4ece4b7e0582e5e3412b2dcd7317a9d61bb8881ffd07f173c7eb7ff12808613c6a288ddb5a176307c83274aed5c66d285a948285301
def part5150_120 : List Block := expand base5150 ⟨13968543118813059875,91505229245722137160,188487915492507535393⟩ 40 0x7ff486247dc601f6641425416c8ffadbffe11970633c56908360c277fe386e54d36a219b1ad467dbfdf5a3635687bee8d548a851c7ab997ff189b6ada40bd9126f5ab2f41b1beb1d175779c92625905ffe8ca7ff4bc5d5e6728f437b34ace9b9eaaa6b02a68725964788a90a27817fa5afa99af1181477ce01902f1a56740ff2f6d74e4cb681924b2cf7fe58b271fbac49fbf65075c2962305a4111f90859f68d84cc835f07ff3a07b85cd5155325e28e4f2f5a34e0cc617f88840538bc54b0fa7ff51cedb8b02696b8c446741df309a9da8e19b4a83f858d3087bd67ff52b014b0979db1a921f5c1b3aaaf2d9e8b7985ff13b8cfa18a7c7fd5834baefe0fee3bb10833909739951763a770d74e9e8405848cc7fd5a334313d903afc9902c415fa132c3b40788b0fb90f84747aa167ff3fe8a80034cba06d62249d5ab7fe37165d78b77e3ed8f55694a47ff4285875278e2b4d1a329b51763354c34a5a09dbf1158c10430ed7fd4dc5edfa04c1c4e6f1c47e4d5b964ba4b24cc2cf5aa873e5b2097fb56c58094e29e5053e08a6f5bfd02faaf9b6ec6db04c8256105a17f35afda6b943c4fa445000671125f3fd59af34d712f6d84b53c70f7ff2281a9f5f5fb56be839b6e42042b88ca7b77eaadcfc8d4fdd4b97ff597f158053732e3f90718e8868d09bd06b88d86b6538bd47cb6e7ff56d5777762a5d023a12181380806480c418dbca850d8b1fcdc7f7fe5342723690ff91c3f18f36c7e7b15307b29b450f426858f258c07fe36f82429069ec9bcd442ab1b0d701171a5a2454c4fe877a0a9ff7ff34621d7604fc58f4f76e83dafb6abed6b73cd3c04cf95d18c6687fe53483087e7b270eba0a626f19e0250f67f9570916ed8642450ae7fe39f0fa7e599f8eb51223a914cbe504a636aea9e46be83f4de85a7fe4664af0a1c624db4921ea957b9c8f6529385c1ce6cf89bb252d47ff5ae3f4da91af893d3189bceac5ab556a2e92fd48e8293cae70497fe5778068ba737b187808a89c851feda62a77d2d220dd876ea09ed7ff2657d70095b0b84476917654201412176ae1889a0ba8873805877ff586041bb06b68206c035454221a559b96189a90e1dd9136b50897ff57fc11de3b649df3f56c0bdc3c5645f6c6c15fce2328a8e0f6a87fb592b68adb68a651c702fc70041a0f8d93b97913d55a7f5916a9b7ff41dcedc15a4bbd77f366435cdd7ec6c9c5a669f40048d1ffb1537fe4d5f7227f57f47009179da0c0e77f9f0a3943eaeeb786f8c592c7fe507be96b0104c8cb61cdfa70556e4e0add9ec389c9785bb6865f7ff1251f71b6c8206fc1631fdbe6c29c501d29b1e79dbe92c59a8267ff4c02d3a77c99b74bb42fcceb639f3ecdb1a0c8191b78a3d7d5be7ff581f16b3355864a620977a4a3e936f974b897750eee8a5de99ef7ff444834af1a64f5bd94f5ef5e42a92aa661a150d5655909f5ea0c7ff2fee80046c141f84f60bed8ed2a15a3eb2931324b1e937b18a107ff5765a7ba990814cdd2214f3b0f2bc473ada3987a07391900301a
def part5150_160 : List Block := expand base5150 ⟨42952739496549940753,83452965284472054804,94096702255691673603⟩ 40 0x7ff3119b6e764137b8db30e52db551de6ce36793452c1a94f89f32a7ff441bebf69c18d76912a33a288847e4adc98057ec544934e72ddb7fe55d03dd8d5251b3711129fbc274b8030297ae5ec07e85a7e5ad97ff4d6cff52e24a9a5ff5084f9ae3f5ace351d5f79331f8a9ee293d7fb553bc8dc7dc13c57005d17f865a5b86d635ea2068408312984f37fe502925cb2a738f6d51c6d141f61624b94b5f41dff1a899b413237ff3318f80b565d4e24732d4a2282bde0128369ac3e6248c488f9637fe499efd4657e426a0d297fedca785b962a78b501131b85c3e41647ff57ecaf2175b07182d27de7ebf0ff1c3966b365627a6888ad344a7fe4418e3369314294031827b7a0f513eaf675684cd4628a483bc037fe4fd7a6c45593ef5630b857e6fd7e0b37d384d0a6130850bfe43f7ff54930b9949a4afa0f7145609f8d6027b0955db8372097e49c89d7fe3d287d54638056327278b12e1263acca956940d865388015fbd27fb59cc4abe4791b47db04565f95cb89bb96679b4e9d46816613bd77ff567465b6c8ca3db1f2cacbc9a539daa6ce6305cb6768d11b1cdd7ff0c954f2c94791abd050a4da51f36bcada59dcfcd64c8ed1a7eef7ff5957a35be6831175506206bc404bc484e783e5fa1188c7fa06197fd4d357a5bbdf4377b91fcaf0b97c6cda77bad75eb57d82230d7577fe4afaa9afac53977fe22e6224c7cfda5a6d72d77a9228aca340f17ff46f3c80151bff8e6f35ab93a11acf60c3179198dbdd953dac2547ff2c24c22698a5003da4e72849084beb7e193ed106a9593ca434347fd538d1e95c5ad1fe8e07bad044e7d3ec7f177c0783f384a4a9f717ff529563d85fb6e84b716e07fe3a1631e9fea49d3f1568871073f67ff55fae3f04a421c6b505694818dfe39bae789cdfd16f8e81f01617fc56767731970d3147d10a5d23861223a2e649c38eb9685b8b8d417fe51f42e9d9f6f61c9411b7cea63cb24dc299057bed678787eae0a7fa5ad2ba1f8a2dfcda1007ce8751efc1556a703770eac81575bdb77fd5ab69fd0c0d828d690063842f6d92e0aba821c8dac68457b56ce7fe4e5591bf8db77f9eb3023eff534313c7f36df40c88b8a7280d9e7ff2c1f8292db5a2cb2f7c415a8f9d3ee0bf24b09f61ce987c746167ff5226fa787c29d5d770c3ca7e0d1cdca37b85b69dceb8f7a4b08a7fb59eec993db2c619d8046831ff1a1b5955b52a72a55883a47323d7ff4112156f3263eb5ef2a942cf1e065cc7cf99fac01bd8ea25731b7fc56ab163aff14e9db60a5dd321fc4d4f8b198bff98ad80a113d0c7ff28b34dba51719414b75a45df515c685a1aadcfe06b28da833e287ff47caae15bf0c1a1af353a702edb3f7939db540581bd8767c8b0d7ff3d7408b3369579b95296ed68323f6a834a74742742690280baab7ff2075d2d60e003a5205544f53bca185b9b3a5888643c921ae5db37fc55a220f2cec000d0d0d2f0b499446fa321b9850e8d07e077a54d7ff166c2e606855060c161b2687f54bc263abb9c4cbf5d8a602dc20
def part5150_200 : List Block := expand base5150 ⟨56372360644370288182,56608961395342948571,138392892453123291887⟩ 40 0x7fe584cd7283c15deb03104d10a51201c8f4f8945429e6865f0ca7f7ff5684b956ce6594a471dfe5f3f8ae866e5594381d57791ac205547ff3e599b3beabf9105a3e22ba50657710b3b68af97ceb95cba59d87fb58f3d019f80c9ca0602dd8d92830cac1bb8607b08c880a3dccef7fd5a9b3d5b9a31072df033126962578e5da987792bc378362efcec7ff286790d031d9dd86d5a45fec76ef89ac2a8daed77568e28ad1bc7fc5ae13d6b3c282324f02070b69959174741890a4dc1881465d77f7fe52b8b54c9e64fafeb11542c54d671e5aa76a083f15f87b32e2a27ff34ac541112ab37a543424776551f6d6dbfa5a8337378e8afec827ff4e95981510a317735141a56c02ea47d81e8f912617a917c0d4957ff33c6d38ca215dd3d0624db3f4d804c81e77ab5472bd905b721b27fd575717cc22d554a3318fa28f0aa25389e2cc7ed06427f38b94117fe3257cc7d151fb5e6d2a5a62991dd99839e560c138e48a4427fd77fe2d7c87f2e8a731952419b18a1e03bf00397d759b6998836f02977ff59176bb23b37b1449234b236d6c48f9f8e77a1906fa8d6b9b6b37ff40838e73d1a00205c403161e253b867865a4c97c4fd8d06a330f7ff5592a53de0a73ca6f0c6a916afd5d069da8b703cb0a943fd1e967fd5ae49099d71d014091419e74d7abd6e75bb75609f13808bd54d77ff4030a53e85a2626ad228018bc4355bfdc671da7f748946030c537fe5ad18570ed437578600337e4414a63bf9983a82f9ff8639ce15d7ff42fb89d468bf202b156362ec802e638d3262428746895e46147d7ff4d9e3db54893c415214f6530ef198dd04b95b9ba8b78a77050f37ff4be97f7409d93e97719bbb136429c2ecbe7610bf0f88d02d01e57fc5a4751028792a4301016b02c34890a54c682d463afa8151082897ff533f3bb170338735c3805e0fefc05c056b634aa67568ed9071517fb586ba34b7cbb81fe504dc7c65c2472ef67376224776854efac417fe553758e1dd0a343bf07ce55f880dad88a781255abd6890aea43b7fd567a4b3abb85448e90fb0344a27dbd95039d6cf4e538142dabf97ff350a64564db9a4f9557a51c707a3b8b34e7ad1f53a0929d4799f7fd55a14735a86e31bb61a4328a6cf9d0a5258e56267bb83ed49b477ff5123f04c604b6f5ff456de23b99a1a78e2253081ace90615a9e47fa567d5cb717a5015b904b85f4eb0c7e7a4bc9b058d4a7c0cb95b17fe2abfc365da70c8aab372a7b638194572d59aa2fb778875a0d86d7ff3b0181e102451dbf576efc40e9f3f873cbc0e0cd42e8d6fdc9117fe439b25006cdf64e5b2817b2bb927d4e1b1b98569f7a8340bbcd17ff0f223296ce8227f394d0457735dade9a0b67cdce9e093828ab8f7fe4a9401c2960e940e31e0839a8f60e061f3689a3a3ba87139a23d7ff490bfc7129b2355eb34536004b39232b83774c9dcd98c3cc41517ff598000baf34478b190706eb7242d8c74e27feba1dea8c29118a67fd4f9e4ba34e2261b3d0ea352a22ab12aee3a3a71a8f3826fa60aa
def part5150_240 : List Block := expand base5150 ⟨18793814063541161807,101803151061990370051,34172254015213190182⟩ 17 0x7ff592dfea6b8e2020b91e9b49480e1a2b67273ea7c27e8f011f16b7fc4f7395f5111f08f0612ae7c07affe2ab43decd116617c6d59ffb7fe4f244b9a6085189fe0f00fa39d32d9265d886400924892319d857fe599d876511ebd94050afbf192af806379791524389386648a0257fe3fcd94ef057436e83291bc3f51ddf8367685a065a1a87d61eb267fe5ad1352031f5f66370c81ca17eeefd3df3895ec2aa386cd357817fd56d05aa0369e20a7014c9eb917be48d5913dfafd561881255fc77fd5182ddc8f4ee7165c0b220c8b7657a86c58a766abdb83d4e23b27ff4eedac287c0a0c1f737e2281bc93012fa28be46136c9488601f17ff5a8ef98f15d49bd594df0cfd1fbae7a27e401b002108f0e43bb37ff3782334db82f72cbf2e0f7349c10e06a567aa360458952f849bb7ff456854ed14cb137c42810f101b2d0d80fda310129ad8ca3788fc7ff517ddbf0103a02fbd0e73974e76621a6428858d46be92746cebb7fc583b7c664f288ec3e102ae33658ed5f9db75af41e2782cd3ef047fb5a7cf3a52fc8d1e8d0546403413f8d03625cc475b1a832192c3a7ff53b61151cb0d70b7f11d4e747d4b5b52fb8a5abca0f8e32e338b7fd5a32865c48209ae7506df903a677f82da687e9c479e82509c250
def data5150 : List Block := part5150_0 ++ part5150_40 ++ part5150_80 ++ part5150_120 ++ part5150_160 ++ part5150_200 ++ part5150_240
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem see5150_0 : watchTo 104910002164924415741 code5150 ⟨10137915470532473622,96019321298387825739,176209645546352605007⟩ 512 ⟨16599953313610173,104895104988702683187,188283882155529205922⟩ = true := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem see5150_1 : watchTo 104910002164924415741 code5150 ⟨81604627635533670013,88736003228434171263,38380547476745843562⟩ 512 ⟨10137915470532473622,96019321298387825739,176209645546352605007⟩ = true := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem see5150_2 : watchTo 104910002164924415741 code5150 ⟨99647718485970792142,95942562307874116969,18075007831691765567⟩ 512 ⟨81604627635533670013,88736003228434171263,38380547476745843562⟩ = true := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem see5150_3 : watchTo 104910002164924415741 code5150 ⟨5689901996740121373,103360088730975787701,56732191864499184338⟩ 512 ⟨99647718485970792142,95942562307874116969,18075007831691765567⟩ = true := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem see5150_4 : watchTo 104910002164924415741 code5150 ⟨17015479230545265217,98963245824538640457,71251859185956632178⟩ 512 ⟨5689901996740121373,103360088730975787701,56732191864499184338⟩ = true := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem see5150_5 : watchTo 104910002164924415741 code5150 ⟨149708086878670134093,74033445449929342527,36906206099170894922⟩ 512 ⟨17015479230545265217,98963245824538640457,71251859185956632178⟩ = true := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem see5150_6 : watchTo 104910002164924415741 code5150 ⟨29057434256668017478,94354975887711233755,72382408608262792775⟩ 512 ⟨149708086878670134093,74033445449929342527,36906206099170894922⟩ = true := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem see5150_7 : watch 104910002164924415741 code5150 512 ⟨29057434256668017478,94354975887711233755,72382408608262792775⟩ = true := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem saw5150 : watch 104910002164924415741 code5150 4096 ⟨16599953313610173,104895104988702683187,188283882155529205922⟩ = true := by
  refine watchAppend 104910002164924415741 code5150 512 3584 ⟨16599953313610173,104895104988702683187,188283882155529205922⟩ ⟨10137915470532473622,96019321298387825739,176209645546352605007⟩ see5150_0 ?_
  refine watchAppend 104910002164924415741 code5150 512 3072 ⟨10137915470532473622,96019321298387825739,176209645546352605007⟩ ⟨81604627635533670013,88736003228434171263,38380547476745843562⟩ see5150_1 ?_
  refine watchAppend 104910002164924415741 code5150 512 2560 ⟨81604627635533670013,88736003228434171263,38380547476745843562⟩ ⟨99647718485970792142,95942562307874116969,18075007831691765567⟩ see5150_2 ?_
  refine watchAppend 104910002164924415741 code5150 512 2048 ⟨99647718485970792142,95942562307874116969,18075007831691765567⟩ ⟨5689901996740121373,103360088730975787701,56732191864499184338⟩ see5150_3 ?_
  refine watchAppend 104910002164924415741 code5150 512 1536 ⟨5689901996740121373,103360088730975787701,56732191864499184338⟩ ⟨17015479230545265217,98963245824538640457,71251859185956632178⟩ see5150_4 ?_
  refine watchAppend 104910002164924415741 code5150 512 1024 ⟨17015479230545265217,98963245824538640457,71251859185956632178⟩ ⟨149708086878670134093,74033445449929342527,36906206099170894922⟩ see5150_5 ?_
  refine watchAppend 104910002164924415741 code5150 512 512 ⟨149708086878670134093,74033445449929342527,36906206099170894922⟩ ⟨29057434256668017478,94354975887711233755,72382408608262792775⟩ see5150_6 ?_
  exact see5150_7
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem go5150_0 : scan 11006108554244445597856168286015043521475 104910002164924415741 2048 code5150 ⟨90911207252417471197,104910002164924415741,2⟩ part5150_0 = true := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem go5150_1 : scan 11006108554244445597856168286015043521475 104910002164924415741 2048 code5150 ⟨8724056528075948533,100080404790051046768,113481741907318636247⟩ part5150_40 = true := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem go5150_2 : scan 11006108554244445597856168286015043521475 104910002164924415741 2048 code5150 ⟨66817642363301410717,53809477848177698603,121384837313648938898⟩ part5150_80 = true := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem go5150_3 : scan 11006108554244445597856168286015043521475 104910002164924415741 2048 code5150 ⟨13968543118813059875,91505229245722137160,188487915492507535393⟩ part5150_120 = true := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem go5150_4 : scan 11006108554244445597856168286015043521475 104910002164924415741 2048 code5150 ⟨42952739496549940753,83452965284472054804,94096702255691673603⟩ part5150_160 = true := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem go5150_5 : scan 11006108554244445597856168286015043521475 104910002164924415741 2048 code5150 ⟨56372360644370288182,56608961395342948571,138392892453123291887⟩ part5150_200 = true := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem go5150_6 : scan 11006108554244445597856168286015043521475 104910002164924415741 2048 code5150 ⟨18793814063541161807,101803151061990370051,34172254015213190182⟩ part5150_240 = true := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem went5150 : scan 11006108554244445597856168286015043521475 104910002164924415741 2048 code5150 ⟨90911207252417471197,104910002164924415741,2⟩ data5150 = true := by
  refine scanAppend 11006108554244445597856168286015043521475 104910002164924415741 2048 code5150 ⟨90911207252417471197,104910002164924415741,2⟩ ⟨8724056528075948533,100080404790051046768,113481741907318636247⟩ part5150_0 _ go5150_0 (by rfl) ?_
  refine scanAppend 11006108554244445597856168286015043521475 104910002164924415741 2048 code5150 ⟨8724056528075948533,100080404790051046768,113481741907318636247⟩ ⟨66817642363301410717,53809477848177698603,121384837313648938898⟩ part5150_40 _ go5150_1 (by rfl) ?_
  refine scanAppend 11006108554244445597856168286015043521475 104910002164924415741 2048 code5150 ⟨66817642363301410717,53809477848177698603,121384837313648938898⟩ ⟨13968543118813059875,91505229245722137160,188487915492507535393⟩ part5150_80 _ go5150_2 (by rfl) ?_
  refine scanAppend 11006108554244445597856168286015043521475 104910002164924415741 2048 code5150 ⟨13968543118813059875,91505229245722137160,188487915492507535393⟩ ⟨42952739496549940753,83452965284472054804,94096702255691673603⟩ part5150_120 _ go5150_3 (by rfl) ?_
  refine scanAppend 11006108554244445597856168286015043521475 104910002164924415741 2048 code5150 ⟨42952739496549940753,83452965284472054804,94096702255691673603⟩ ⟨56372360644370288182,56608961395342948571,138392892453123291887⟩ part5150_160 _ go5150_4 (by rfl) ?_
  refine scanAppend 11006108554244445597856168286015043521475 104910002164924415741 2048 code5150 ⟨56372360644370288182,56608961395342948571,138392892453123291887⟩ ⟨18793814063541161807,101803151061990370051,34172254015213190182⟩ part5150_200 _ go5150_5 (by rfl) ?_
  exact go5150_6
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done5150 : checked 16599953313610173 663020452305767784264575 104910002164924415741 1048576 2048 code5150 data5150 = true := by
  exact assemble 16599953313610173 663020452305767784264575 104910002164924415741 1048576 2048 code5150 data5150 (by decide +kernel) (by decide +kernel)
    saw5150 went5150 (by decide +kernel)

def base5148 : Basis := ⟨7578248294244341013273161957724189192033075,0x116c4b95245f55c32fbe48b38c282a9edb6889f950c683fdaec9fc77a30f468a5c0457f1b3dc68331f66268c3dacaa82371e824ad94ffefcffb1757cc210fad87787906bbccf5f58f9c9b5552cda033f1b68539bffdcc47e306aabd5399908c9b81ec1e29c300bfec1d16ae2ae0fc73333ed00c213d87d52a51d3d1e46b6abd0b29e199f9e191a899f81055aa386ea7c7bbe2fda1973aa615e1e9b14d05f6cd44e4d13606bfdc20bd83ad2dc6d2a0d12748864803802e8964be053ec1b805ca8b41435c71457d6069c38158205d2bc6d52077df7d9496cc960e3d9298b894592513e5b134990d1a3c5634b8774860f8020b04f04a0849caf7d106b93e1a19cb15d2f6db183,0x1de35d425b81fd22e05935f408f43034b9cc09c8fa17367f23d1d4489f64ef251da162af04c1025b7d92d754076dad40588bfdfa1b0023821f12b3c7b515a1baa6dc9a078ee86ed26d64b039e9b8bb27cc2ea234d4e08465ff2c0d164b9c4a1f76350fc8fe4ce890cade1b0e2aa8aa33d2b63e90e2d8e28ad90183bc0460eab8e128797629dc05596a0458c27bf4f5dbf4be568cc23b1186d36ae5c3c9340495c686f4f24cd834884c0c747621995ad9e0e3dfe374c6d04c48a27740719106b8b62aae861c38cab7c521bb3635f3d0de3f24b6c83648af727026dc7841aa7bf1bb68a3979cec4e2faa534daa8faf610c1924b19bbd5b577c6c2595a2,0x50db8fe9adf84ca2707aeb9a9d8ac4fc86eb2db457dd02ba0fe9a3e8c784184f556a90d09a29aa3ea53cb6a327186d3a8d61dad70ed782c8f6acb13d6fc834b866c28b3b7358bbfc7cddf3650d12cbe95402fce2c1a8daf2f5838e419cd8b5af949801b3354627aa600cd7904600316ae34628a12f6b6c9ecb28a541a00316edd18b0fa0069406a85a25c2ff1debd687743f41dd7837d04cf6190c806ca487477b215c950c3c460ca04727f48e7548431f7b3b993cd8c6eb944455b603d0b24abeb9d356b94db1c0e409235cb5f0b5c39cf370eda111e543e6d863039f9e89c42fa41cd89283fee7a3a67750332cd3037c4927d03fd4e759ac39ca977b0aa8fedaec08c6f,0x8ab4d5ed6824339d1862779c4479bcc050054613348320642f814beb63d7d1ec846b94b598aa4ba1e4cf8b4d9683b328de17dd8cac8fabb1891a0850efec9054e0910f273a7c240d2304ace5446915f9cdda8e1011e2cd970c7469d5bc30b146af8c5b908ad79bc3b419bf2362e1a644d6a0f97744f9939914bd6194e49c55f2e522dae18d992f7f537c92bd6974155315a7a35cad5829b3ea44c74ed7cce8fae0c6a4ab90f93069b1b9744ed70ed31e43d18416c60f87211b447e5292bc9663331b49bfd5a46083a7b353b33658e899c040614a4b5ef6f0d013320ddfb6aa42f829412b4136fe9a13d2342e47a39fbab2404cc96aa0ba23bdeee3f,274877906944,9444732965739290427392⟩
def code5148 : Mask := ⟨8191,8209,0x3060994ea40c11860e952bcaf425d42c6387020fd4c1f8066eba191414c3a0f0d8a6d5904f59a47426892f65695c8c1038d804e863c9ec20630aca342845858129bc888509e667269368948905499408e80543a40952a8a68d4ffe5f03f9940044cc25920c445267ffa3084b5e601020119c881684858541505c04616016b27c990b5495880cc8a3ea6e4071926b1a0dc4d8c0002029800d080bde38c52040196588ac4bc0884a8a2bca31b9036013b65dc1a5404733972914dc86f04632820075d2866119c94acdb0861de01ee40663903911400d2110120402d606046d0d0e0cd88f7476143c80400404f274c41070b5bd0639af2d61854ea400e0450945468b49821a50208fe906205f406b64a271420314090a0e19948715d2ec825066c240602810cf30e364854a226a1190d0d09f217014c18c62411a05228344119b7542904540801b097816d68dc124d130d9303941e0a80668082513a0e3440bec3d0a0d791a0090b42534510a0d83db09740156864d0bfc111971153163760251dd340767130504c221d22f0c40e4a07905c751c0881f0824c8688612c486c028a0f7a0297e5d8d018058b118812acc456c20c89c904580374cb4482f1c851281df659406a8c0e7629090008a66f41040511c800304062be3e01688f04372cd3dc0600009b049f0bb21df7402fd98951b07de30c46d8712b016801ae617142009010901f2d28789a7ab81a3164b7043880832cbe1e6005a30820d0000f07d88132a1527c19119738a2d020551a203069605ff0037eb80185b0cc01c8a2f6262b6bac44298e13122c807503491822ced085081027a0d1626d21cfaace8ae88051fc7346028a29687ca02b938d68076be28f81242116a078b1dd604522180280068c2a2b3872a8a10e0970d419a8c0a51b8c240cc35ca1d80e67c0cc482c4286edd818a4a98a5dd0596f005437204a87fed2bc44b7884b1032488de08299ba17111f283220f4f0e23820fba8d53cd2aa51b1483c960b462f29409812408113c047301e8628434100441ed0271b43889063d372a524844050531718f68cda191eb93003410c4eb9b032891ae4c2408850210c8586a80421f606d5511410488a9d6489a7104351903423012061a308f85cc44460906025619058505228a8611a4a4009f674bc80e4f0ce6269721408747244800442033812dc60825202628e02097b8681ca96e480f581118eba330300d82a161630248e92412692c8c49064a9c1444112023046504333b96a8405b2482ccec1888c31a178db8d948526965d3b027e4a0312d4204aca5ad20e24c829fc28c297880ce034feac1568049e823088e7e4a0029b950f210ba8a05189c04a1249501221b6ed9b140d59955c02009f834455b31f08964a426260b38acd03880012200000b906d654250489934c29e235e442d82,0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000080000000000000000000001000000000024000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000002000000000000200000000000000000000000000000000000020000000000000000000000000000000000000000000000005000000000000000000000000000000000000051008100000000000200000000008100000000000000000000000000000008000200000000000000000000000000000002200000000000000000000000000000000000000004000001000000000000000000000000800000100000000000000001080000040000000000000000100000000000000000000000000000000000000200000000000000000000000000000000008001004000000000000000000000000002000000000080040000000000000000000000004000000000002000000000000000000000000000400000000000000000000080000000000000000000004000003020048040800000000000000000000000000040000000000000000000200000000000000000000000000000000008002100000000010000000002000000000000000000000000200000000000000000004000000000000000000000004000000400000000000000000040000000000000000000000000000400000000000000100200000000000000200000000080000000000000000000000000000000000000000000020000000000000004000000000000000000000000010000000000c000000000000000000000000000000020000000000000000800000000000000000000002010000000000000000000000000000000000000000c0000000050000000000080040000000040000000000080000000000000000000000000000000000040000020010000000004004000080000000000000000000000000000000000000000000404000000000000000800000002000040000000000000000000008000100000000000000000000001000800000204040010000000000004000000000000000000000000000201000000000000000000000100000000000000000000000000200000000000000800000000000000000000000000000000000003000000008000000000000000000000000000008500002000000040110010000000⟩
def part5148_0 : List Block := expand base5148 ⟨3218812613196901866225,2752861837115030553975,2⟩ 40 0x7fe47def526aeaa39feed892cb029cedcd0dbc0a43a11f4c48c12954369ffcc81f7992efb995667ac5c51c2e4ca106b55d76a2d2b0fe8ac9e482c7ff2eb901d2d9d7870335a887af84ff2b4a82bd5ffc1909b79e6094f1cdff91d37816a6dd40f7abc1fb6588ceee2fe1d558cbd9fcc361b39ee3db7ff422c119e5ec2ff1eee9c9e08fe35658515ee9e405208319d78173891ff51e51a73bf9a8b3f5ea117bf30746e637ef4a96ed74e30e004a5ea5c7ff3934513454e94be91410c65030339b3d8d8169fe5fd4c093ba00bac5ff51f2f28b6e6c3538b2a089c0a6d05396b7c4a88de8a5ffe15df9e7b67fe3fb8d21429044b1918144a96f907a2b470f06b7e1fe83d831497b1c9ff90545dc94860bb50fe625ba33e165386eaa33b0f9455cadf003120a27fe46b0206189c81b3a82829f572244f0b63ae56486b0c33d89918b89cdff11032f60798270958340ec9bb7d3ddf35dcc7af24f9c06dd8ec2e4577fe31f2e945bc276ddb740de3f205a0103d3d1352baf144d39bc006afb5ff1271ece2c71f838c10401fd5e4f53dd4b3d91868e535ede0550f94177fe2b2c7dba200c93d13919fccb3cde077d957fea66b5a70e831c862abdffcd52437cc3fc831e52279bd27d6b271f3e66e59c448a4cea093cd0767ff419c23644cbc9ea40c052b5db76f07ee6f856451f1b6cd8e354baf51ffc7dd85fc6c9727315eaa86aca16376b22e18b92276c26466e316c1847ff4a94921074cd4226ab824e7e77c1a236dc0be26952d57c9664411155ff8eed1737ddbf07ba7a420e341e731fcdd96cb97a12da8fa0f3b4ea197ff24da5e7a814e92c513a7b9b49e28a064e701adb3130815883e9c0419ffd04e22efddbb877e7522d44115db44446ad628e912001e66a72446207fe49db58aa99b875830502dd9435dcd1f7d37de34471667f8ca7f45861ff5193906d3b506da69f619973f9b0b69fa68457a7b7527f218f7142037fe45077725640c745c719d0471ad55bdfe76e1910af0e589a1ce94c1b1ff8cee52b60dd938e0f023f2caeefc2a0d9206e9b1cfc482e1735004a67ff3ffacb838da4005b7912f1a27720d30da285e24c2a26839607d47cc9fd52a6ffa0f3296c740060024173e554c7bfb975fa88e59da2598bd6a97fd481ccf92a36c8da13a04ab245794eabdf318e19d19ae95846751b189ff9292fed4f907138a14a0a9ef095fbc05b781191deb4489e29563f1727fe444f5727d9b9b273b783aeb64aca2a4f59f6de275f90618af3e2dcf9ffca54223bc49158dc83e6f5436ccdac16e1b97b6fa2b9e8e36781c4167ff3c5430d6bb6599a2a88a3b2ec8efa2a3819c6611ce033f9b1990c5f9ffcd00517c53afa3cedb69be2d2b7c9132c8e2b6bef463316912932e6e7ff2b9f095d2553b8b3f69ac9e255db514d2b9eee232443318ab5835bf1ffcc24c92dab3899651de4248bea018c7b38861976fd979fe5c2f40aaa7ff3054b79b840a7a4f2cbcad8ae8a07a83629aca152f66cfb7bc9512e5ff8f8e72282165b56483e1bb8ca1843b66847929d515591ba1e7770a1e7fe25a381b957534fe81d930dc2553c8d5c0a45537561f2229e8aa77c3dff8adacf542d96ba3d0083f6fe0c6c416ed05d987ad14f41e2cb20a220
def part5148_40 : List Block := expand base5148 ⟨676963265461602184962,2651569238021428739547,808653730789254077293⟩ 40 0x7fb49f11c5b8ec9f6176502fc7b1dca67631892caebe20c559a85e6b131ff927f156a47b9948e736015bb90ed0627e6b4387ec509d56312db1ac67fd4921536a0126372abc82834f0acd2521cd27e2c1c1044082d8fc4dadffcd71e570c04d213b34e7e16e732408d0edc863415b8edf2a4298cc227fe3429994b095dedd6fc8ba7229d62f4d194056250b26acc8aca68c4f5ffd2628655eb775cd6f464ccba0c6e13214bdba8820ddf2fe6bbeb86aa7fe4561cbdf75bda690430c3e437b1cec981dfbea420577947d208d42e5fe9240a18275609cba06007b16483ab40ab7af990db15a8d5f0445f18d7fe46a82540fe93aa9c2d8f37deae50f8b7428ea9977220b282667501e9ff9014fb7223673c9340a2d0ce20668859ddbe965d528f41648957eb1f7fd47d83294668abf0c8902e21c233b39feb03b6180f632378632d6b619ff126d5d569dcd95a42de1c9cc0404fbbf1d63bbafa927dedcc5fd64977ff14c4c896a2aa039fdc2126f450b21e2ea502787587088877f1e95b4dfe126dbb48bf12c1fd22e022bf18d830b7035ead3dd7a06d19fb5424d67fd466e2e393e74ac0f9a83587cbd0d8596da506203120c67857c02b2f1ff9222164324ec3d1b05a1f881f002535fcbabf92b8d42cb6228e8d6987fd4940255c89b5c19148824696971865d8bc486055c0e04e85a486b485ff929d3030f9ca07711d203a8ae34137b6e09ae83a5bfe2be289588c087fd3fc59a6438b6e98b54097bb6e43b4e5bd7ad4fcaaee4909790a2947dff8a47242844644e3b3b262134e194ff9ededce7e043b12fe3ca39727e7fd491e4d002cc3d5938887b7be6c9632992443a50cf02e5b7f4de141f9ffd1a164ab52c01ed6dac2c2deb5de31f6b59bf9e2fc577265c25d9f157fd3f1de102aa1dfb2ef489da67b373827dc80fa87acebbe77c86916be1ffcfa5e8cc70cfe4728b4485f29fc6befe434ef9a0a3be17a562e94bcf7ff277d6b4e610969ea03b9062d1762453cd687b5dfdfa6ca825def2959ffc7193f543e23e53dfaa7537efe2be128b1d0f91bd09ed6e74117b4c77ff48931a2effd84a3b0f1e32bc70a38c10d2ddf0df595b778bd03e4b3dff91d08da2212006f06000829f8956fcf639d558268aebe8e335a21f517fd49ea0b35857d6c556c00a18083938d3b63d562dab7c611811ed339c9ff92a64565deb6ba58a7a0009b57f14a5e2c67f882c54b1a62f85985fc7ff3d02ccb33f986d64b29b15f3b1e75964e174580d4e525da1c416b4cdff8b599026aa882176582486289db5f0338cc26a09224dce2124e4296e7fc4a083056846b71bccb80facfdd52aeff2299df9c3ac2fe82e477c58dffd1e902a36726692f5e432afed4813ec112a0f932a3dc76663260bd407fe4910c2fd391ff5811e8b8282f2ad3b2af0fb66cc3067a482cd082085ffce11b4570c213dbe43e693faa82b71b4f85a26b1867509a7e0a4428a7ff2ec5536d452d4a794a951f5cbe998146bed7e8b6728215909e15a20dffd0b8ecdf88f7a4e71b625ee36c386fc8a2e5e86e41d15ea657db2b127fe3b8f3e54495c9b045e9113e59648538ab717734ce92d2076d2793fadfe9296fdb5d88ad1fc422009c2af819d7a301627ecf80950604cbc8f36
def part5148_80 : List Block := expand base5148 ⟨220346624089070002763,2727972359024235261642,619093227355038800397⟩ 40 0x7ff4a5cdb7f8f0c7f8621838ff5acb885b4afdca64152b8fa9a2203ba69ff9064a0942238d2b2e0a13af7fea67bc8e12ed839f912c3623140cd4f7ff46556b5e3c57661a4821517a4959f6b0d1c369cb335fc786a7e90c09ff5250f4bb118a1ef55220afc76e0ae8a91c9ff71ea74266e2187fe08e7ff2e68666300220d8d929c466ba40b10c55a3ad80d8037259ad835bba1ff8e63f93b5e2928fc9b24a0f72ddc8864b68d3778d08e0f63ee21b5d97fe470a8ee07d8004be3409b4f9b14e06a34897e6ce0e16a88212a0b89dffc65907ff8b93bb0a6f2bf2a8923ec77b67b1699b08d9a2657b5160907fe49bfc2d8c649c681bc8510f2feb705762456a3c63d549a8b5f27e7f9fed24c86847279fddfa4a098977ace28a5e5aad677247f15a24f9114ad7ff45241671b6f9770ff3875c9787928dd12291a7279be7939910748a69ff91f23d92f698e323fe00840936195897a48138dc9ffafc61f5ede4e37fe3a9b955aed6067f8820b5f6c9a3c7e14cd195dd73da6208b403721adffcf1d50d55796f3d59989c4e9d8377faf32d6dbd700170d63a45aaeb17fe3948efe86dcf1ca31b0dca8d2ad93ca8ec66d9e4bb12af941595b829ffc715b098ffaed60deaa8806f2b0756108b3bba208cef3e65aca5425f7fe4675a952a8a1189b0808c7c22d9ff93f3a8f5a7cbe197b918d324ff1fed1f646814bf6469aba6099fdef604918efaa54278b89af64d70fa4007fd3ba0a2d8c39e4fed838afdbceeba054aef555792a60b739039334be9ff8f7c1a453c3e3a8bc7a43b157293aaf9ce14db6f64b00cdea84fb2347ff349a1877cda0d5976993a8273a9207f56bb0e63e6f38969614c367fdff91241e787529d0c12f63ced2e963ae607a1ae7543273b064c31a020a7ff1e302ff4a3a57a3fecb00bc0df2864e334abb7fb2f30398330b15bc1ffd1e4b5cb9b903f8903c0790079e149f62522f87cd33658e45bffaef87fd48db21836fffe5f86b8188a74cc2653c5885e28f694f448202741845fe12a4159128d0ae893aa0047e6783949c3929e77551b65260af6900907ff36acff8ac7f96af58e9375ec4f28972b94b1a81407a39b9018d1ef09ff8e6a2159628b05ce84652f216dec8e0c0495a6d01a49c7e564abfeae7f84a6f4d93834c18629900440fc92f7f37b4dedf5d6b2c7b80f934bd65ff12856a3aab7f74fa8201c7ba188c07c7558cbb4d43b8461d174ae3bb7ff139ec0bbbe780f7384aa513517528e60029f9683b800eda3171d3f99ffc2141ebc4381a4da598a027e0fde9ee42be61c37dcb94c212c6d94577ff14b558168124723f3aa1ec01e0572641d188a42532a9c99bcd287a61ff52908ed4fed511331c416a300154ad2e6738f52cf71be5a47ef1567f7ff3e3f671e5958e4434508c7b54fd221fad4f3df87952a439309722fc9ff12220b9bd3475d9b5460a03ca947b1ba9046fa33110d505e64a6c5b47fd38b7d5cdc30f3971188a1bd13d2b8c2cb5e94ee80955219bc12c7805ff50ec581a884579721b20eca0ccba90725f41679d05ecdde270dbfffa7fe47bca62e9ee9abd1f903e657add09c7e42d666d7b3fa438267b49699ff92a5259e48faff450aa0014c2f258607303db8536b935861e783c1d5
def part5148_120 : List Block := expand base5148 ⟨262854477785454526322,2743500286756525116483,195752688882109602813⟩ 40 0x7ff2fa210674af7284eb2290afa0ee6a4d04573d8ca2d9fb8a328db9465ffcdd8736065685fdb67c4a57dfcda41c571b6b92b92c560e72d96d53f7ff499112f762dc1404c315c028821d0e79afd0e38860ebc193fcc61999ff92a75b2b1c9b1b0fdf20087aeb5e4d1193dd188fc3537863220e378e7ff1f46590b106970be1c9b792bf0ceb41ce890ecc5995377863bad5a59ffc4d767f1fa1b6f4b21a94edc736c0e54eb0d162ae81cdf69178268817fe47cf71d3ffe0e6c3810299a39ab59f15856e63e559e0dc86dee98bcdffc57ccd278bb7fdae4746dec35e58dae10bc83a2fc8f80524d594577d7fe3859bdb738edf273459a6b3edf825abdd3a19617c5eb4a9a6b422cb9ffce937a97ee7a5dd67024454994ab5ff4f13395fd7f5b4e67196916117fe25c45d55d622ad58679276fdca883b3bb22fb24bb7b09a75e9eece29ffcd8013a7de1afcab0ca386d0b935a0a35e2cba3676421f64ee63ba947fe44461b3a481750b43b850407282acc8cdf8a5aa73677238ef58d5fb1ff5015fef9d96a65cab061a90b888f026f4974143f76de32e5a4cb2da87ff38390373e722f13bf88a8a55d2e32009834c5f7152cbf9927857c199ffd1c21e63210ee094946154848dda10853d4998947f0f6464b31218e17ff426c1e8a7c8f60229794416cd8c305461b67aa9dc8f393929f545789ffcf83cd9e5037e57d01026f35b38102ca2ae678cf9b41a36684b14f697ff4043a597513391404a9871d867c01e486fa699f236e7149ccc36fb99fe527e01b5880c0e5657602868bf1fa630acbc74d1ae9f4d23d1cb49997ff2bc38b69112ad4f41712ba2b7f53952be512e8237443a09823f3c0e5ff91a3daeb0d42a80304015268d1fb9aeadbd1574e3f0649e4363141217fd389eb26350ae8573948a644c61af24bf6397b329b6bcc96f0c17c671ffc5812fd8749b532ba9c7487df7764a676d04bca5feff3ce04a5f18f87ff2b61496f784b491c359081eb22f3f7611b825c0245e0979fd68c0fc9ff4e243725e9a39e06b92270ed1b6a4e9fbc2c5a2ef5edd15f90a37f057ff4909092568b2518a7101eee5b529d8be0bbce41d11787193c9f539b1ff8e730c89938e5eee78a3f0c29ca98580f989d46e05e621672f797b507ff444b369b58ff2e93ee83e9ffda0c8ad5c4c4619cfaa552932baa7195ffca888a635c145ccefd46c07b57dc8ec04f73998a73280123ca3099797ff439cb0df0ce498776595c7a889a80c0eada89c0b163de79c749ec399ffcb82496d4342c4bee7e5b82822bdfde1404725d25e6652e95af76f0a7fd46f6a189056bf624aa81e43e333463b7c9449f3146b17d8906bfd021ff107d664d4aec34b25501f09add57350101063879b2156620597e0d397fc4a8d1845b3f393a13000cfc9499b988fd58b6257a526538128683ed9ff529ee7e94b0e63b6b8600801838c856e1f36f8463632d5614678714d7fe2c6fe1c9e86c7d83d81483a614a3e158e18d6edfc9960b7f7079ce95ff111f308e1640f52d9ca1282f1a54a1445e18a489fa5d65a4a36ff7de7fe32baeffd1b600d3d0394fe274e72608653fcecbc92762b7fdd327d25ffcbe56514da5462325a85f745534632357f0ad8f857a359649de26229
def part5148_160 : List Block := expand base5148 ⟨3028429872361675757007,1757349837739584953700,1482606509405337359725⟩ 40 0x7ff4a6824e93bd250b67c81d5c4f4960e5b8d95a277d9753f9451175fd1ff4ff6cd62f5cb8e378da1db4bdb52bd6c9ae8694a8b40da601e08bbd47ff3e43dcc451a5d8bad698924cbc58de908466a57cd28ec791e3623b41ff9150d99565dee351bf053120cb59ff75e0d019c6aa471360e73af0177ff42809bfc8c63750b4d13e3a56335c5721c42df99423c079c4118d72dffce11503778b5b535aae541f61420c659fd3ea70af89791e6d84c26c27ff3d170b58d42278b2530caef106d92e4e7a13def65d023c9f6a8f0055ff8f4d4c88f5f213f5c3a1e8ffae1a41a9f14127c9aaab4a24484dfabe7ff1e7d21aee5be3a5448a539834689eb8a89e0f88502b0b37a84736205ff50699b6c7bc00204df01496f1354b91f5bb9db0bf7ff869dc0159bf57fc4a6f9431a28bfd361a00204e2d077dfe4f33e0cacf9f698296f4c4ddff4ff404d4f24b4d8596027ce4d5d1f164644c95e853c409a3f447f0417fc4a9b1d2a98b69d74440003cfa04f3a04d18f60807650ee82a583fa0dffc9104ade2c364d31fa26aa86375b0eb3884da9976e86b9e31d89f7207fe44b1981b24acdd725d1158f91b9a314183c95abffb8b789338b20cbdff513796d9d5b9f99861a20c49a943b38caffc6e53732f5059c82371e07ff3d0c33bc1e02a1b948874efcaebc07f00c3ea0f52876ae9ebc1e1cb9ffd21eb5ff35142e41576044af1e0bc9655c347913a8faefa58beb43417fe4175b1005317e51302068d48f9114c9b88ab67e258c6ed83d4f82df1ffd10969d09905b4022ba109782bb8f928de8838f6928fd8e596527e927fe4a7e82d10e450b27918c88ee7034cc12ccaf6c3b9930857ab3651371ffcc19d7e1588e956d0fa58edf55dd1835578c3b41ac1e90e1f5c69e627fe4649355fe85399f89583587385abcb7e8c1d5ee95e30d18affe49a39ff91ae3d6296fd20f9b0e10cb6568e3f293ccd180eda340922d6222d537fe41155e6ef5e1b477f19207cc87f98d2df3039392940f2b9b008aa411ffcec1812c498ddc6fca42cfea05022f37d21a58506f256c66285843917fe45737c7c64dbad77bd86f00ed4bcb47f50a7a7b41603e7861a039c81ff1218e7e62cf076584a405d607dfbfc8061c17958c94b881f12200def7ff1cf9df5f145ce499159d0c9ca54ed056211ba5dbf394c89a20114ed9ffd175c781b8a27c0684a721242dcc82327a9e7b2d682f1f648480c8157fd3e95fc297b8feabc3109999a9fb88938b3946e5b302e897685a8e6cdff8aff385246aacc1df9c4e2925f36dbd39da83980a0a863e0d21df3117ff453b552d5cf0bc1f5c116bf69a9b98a36f596af0cbb6a087fd645b1dffc603c44da29c7ce35b870ef24fdfdc1b82d2b663fb25fb2a36566e057fe4715957096bb31cc92021483fc861ec98472e256541c2c870ad5f1b5ffd20bbfc777a6567d280115e1dce741c83f3b58afbd9f9aa628c243cb7ff1ba317cc8f3249a2552073100b759bd7baf17200087a7d81a16cd541ff915a681e96b7647a78e0fad36b2744d9ca7db7fd0190fbe40ddb2d4d7ff31da29a5c91bb79b1090f7f613abf123f7bc9e4eb673789dd09f7ab9ffcc87ef2eb3a269c002a46423c1c22c56287af78475849ee4dd29cc85
def part5148_200 : List Block := expand base5148 ⟨135401798498186573398,2745126881553507511545,314077795777769609475⟩ 40 0x7ff336043c9f5f7e469b38c945b8c83d819b8ccea483bc0dd9468428755ff0fd7cedd0c759d4890216e71465fc34a74de69fbc76bd21e8eaec94e7fb49b6e69b0da4e27dc6819b4ce8903a37e078e5c378d5d97b4a155509ff9288c4d627ce685ff2a0244bad57af00047a1840fbbe8422662272ff7ff1a5a25f083fab8969f1a11214e7c6992f3896f2143d0d781afb9b601ffc49dc62e809f9970ec67ab3ebeded95b531efb592582e661edabdff67fe39b8ec26512fc1c47b8fb66f73e21d34721d631cdc20988cb5dcd485ff922f3ac838519040a2a49b2a440d6edb0674a640a8800965db9b69087fd3ce2c8c88aaa0845300d0f2bc48e5e6148f9f24cc5dfec712d920015ff92200e27a629ba4d39007d2a128bb1ee4dc698a41976b6e189c941567ff415783a25b5200f9788bdcac182f18690203def61041879d53f97fd9ff8a11e43691a412a2bd6466e8dd07fcc6e3dd3310e64cb468598f43777fe3e8f76898b05bd1e3c86ffacf580c22db4a4a0d30ba3fe8f2a6df509ff907f4beab666ff03a224c11b1307f256bcd63c30982fdade1064523e7ff1f6912dc545a59837f9a76480b02be7ea3836174661d8b9f4272a4c5ffcc1fded95e1f1eca31ea9afd0629cbb65474e86d8edd8927311709d27ff41312346f3ce4cbd1ca430ffd2ebf6ed8bb273cf26872d8b30d18e19ff4faf86f7aa553591a0a18d516448d0568648787173f976a0e9dbeb077ff4a7f84244311f1c55b8113be038a2c820a7fa47d6db29f98218f6369ffc48c1bc85298b232d928f09c653f5a936ceaa791940ac366476d8a527ff47f7d0b73ca264cfc88664df2269536ff412a20eefd9f596e5b90ae1ff8bf17e14b973bacef5671fede6e7baf8158729ceffc149e1e3040b827ff44d45b2065d15413a19011446f7846446ff3a1da1507b89c805727e9ff92a0e941bcd06f24d3a00ace7ffd00a8874618784bfb3ee2b141f0ad7ff499e0d8a2f43f8f22b042224d01c0263c5eee1c9b8691f90cc71392dff5278e4c85ce81426a4c058bdf4d62510176eb7a138896d622f1f54887ff46263b21e8644ec85082c1554b442671f4c6e4e66647228cedeb7c0dffd15c0b3e12a31518f6c0a98b957fd1c4a3f558741dc86464d8e337b87fe44114c42aadafcb1c784e2a6eea15cad7c9f64a00912e58813bd1dbdff8be4d6ad8ece1a7489c5f5d127ec19b05f3afd9d08e4c85ce3b52a2f7fe3b8c39c69b435842a18942654eed576fc68f9d54a65e8b92b6c785c1ff520d2434180521b8cee092c9c8339348d887e7f271d135a1c5fbd2ba7ff3a03d2233df1aac9e1a1278c4ead483e7bfe6f1149ed0c8d1c5fd82dfe52a419355c770df3176002b8b0a6a2e0484f27f9e0e89160204e830a7fe490950d133dde45aa888e1b44d071da3b900a74ce77f5d827f608791ff8f7b8da7a757f82f046347f4723a745e09cae7068f726c23eb4961267fe47a6291a3c8c87ae7d84fb6bdc6bf282aa9860897bceff898989cf15ff523ef53cd00afd7e6401b9a6e01cb923132e94cffe8fb0e518539d427fe36672e82e2b17d691e8cbe3703db82de9666685993df4a86d947cbedff5087f85069f0a873d802103e1ba2c6919dcfb88c710d9de0a9660053
def part5148_240 : List Block := expand base5148 ⟨928204886091611169587,1895441115337061880679,4293827076601677545782⟩ 17 0x1ff516cc3aa9a84b19015626d385b5daf31f5a1b46fb3ecf8a561737bb17fe2d1a861e152a592dff18a497f48dd57812aaf57a05bb9a75f5cf589dffca27009032d270e173247f098b989f9c4862682663582ce4ecfa7b8c7f94a8d807edb9fb7264880318c3dd42a3ba773a264de4ff37d9995d771ffcde238e3ecb379208e274ae3922af5748318a8fe282adfe5c9a2ef507ff4a9ce3d7757284be9d07b64cda5bd4c636f8e33bb9da9091b6fca645ff928fa829d7beeb6d31e1ac8c30641ea5dd8ee8ac5ee66da1969f9ece7fe4a30f70e2ac64f70ed81cb2f81c127af1490e184fda9158e28211379ffc6b887e1b65f5f5173a99f404b247006ab9d3bf38a3cc623e4137bbd7fd3e4bc3ff9acf0beb4c09600bfbe6c373a12148b1bd2d1c9f8468d1b5ff8fbf77d948fd4e9398a1dfdbeec75d1e0383665036cc42e41de130dc7ff26349878baf74e483797f0326d0a179f2297acd15f66268ae2eaad19ffc7feea5b68fc6aacb0663350ecc64c83d9db349a8b800f28906430c57fa49989e6dae133f202400ab6fdd27c2b0af40d70f7423a98b532d5cc5ffd13a2791dde730945060d9997818b5fe89f4293a72456964538dc2fe7fe49025763ad2118a1420129523211dbb5d3ce62aa081dea85e06bf315ff1089fc0bb162d33723017f7e9e47221b783d323dd132aa677a151bca
def data5148 : List Block := part5148_0 ++ part5148_40 ++ part5148_80 ++ part5148_120 ++ part5148_160 ++ part5148_200 ++ part5148_240
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem see5148_0 : watchTo 2752861837115030553976 code5148 ⟨3720362062124349006237,1099077923459022437724,1712273135258206158527⟩ 512 ⟨16599953313610173,2752853257762543039455,2845518273599972293850⟩ = true := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem see5148_1 : watchTo 2752861837115030553976 code5148 ⟨3028217309905779583150,2658828890159498684095,168045148356074478287⟩ 512 ⟨3720362062124349006237,1099077923459022437724,1712273135258206158527⟩ = true := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem see5148_2 : watchTo 2752861837115030553976 code5148 ⟨941253044107752877158,2383156263976513910997,2017326294560671450127⟩ 512 ⟨3028217309905779583150,2658828890159498684095,168045148356074478287⟩ = true := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem see5148_3 : watchTo 2752861837115030553976 code5148 ⟨2773440761120594413693,1817412374242912004857,1541500585166883328682⟩ 512 ⟨941253044107752877158,2383156263976513910997,2017326294560671450127⟩ = true := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem see5148_4 : watchTo 2752861837115030553976 code5148 ⟨1727781385506805361302,1717548735256373490409,2678738569061486787347⟩ 512 ⟨2773440761120594413693,1817412374242912004857,1541500585166883328682⟩ = true := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem see5148_5 : watchTo 2752861837115030553976 code5148 ⟨2417733826134710965425,940881098985199741515,2768291107758950058842⟩ 512 ⟨1727781385506805361302,1717548735256373490409,2678738569061486787347⟩ = true := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem see5148_6 : watchTo 2752861837115030553976 code5148 ⟨234525886121107280133,2627841689225118773253,2868324523747627227602⟩ 512 ⟨2417733826134710965425,940881098985199741515,2768291107758950058842⟩ = true := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem see5148_7 : watch 2752861837115030553976 code5148 512 ⟨234525886121107280133,2627841689225118773253,2868324523747627227602⟩ = true := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem saw5148 : watch 2752861837115030553976 code5148 4096 ⟨16599953313610173,2752853257762543039455,2845518273599972293850⟩ = true := by
  refine watchAppend 2752861837115030553976 code5148 512 3584 ⟨16599953313610173,2752853257762543039455,2845518273599972293850⟩ ⟨3720362062124349006237,1099077923459022437724,1712273135258206158527⟩ see5148_0 ?_
  refine watchAppend 2752861837115030553976 code5148 512 3072 ⟨3720362062124349006237,1099077923459022437724,1712273135258206158527⟩ ⟨3028217309905779583150,2658828890159498684095,168045148356074478287⟩ see5148_1 ?_
  refine watchAppend 2752861837115030553976 code5148 512 2560 ⟨3028217309905779583150,2658828890159498684095,168045148356074478287⟩ ⟨941253044107752877158,2383156263976513910997,2017326294560671450127⟩ see5148_2 ?_
  refine watchAppend 2752861837115030553976 code5148 512 2048 ⟨941253044107752877158,2383156263976513910997,2017326294560671450127⟩ ⟨2773440761120594413693,1817412374242912004857,1541500585166883328682⟩ see5148_3 ?_
  refine watchAppend 2752861837115030553976 code5148 512 1536 ⟨2773440761120594413693,1817412374242912004857,1541500585166883328682⟩ ⟨1727781385506805361302,1717548735256373490409,2678738569061486787347⟩ see5148_4 ?_
  refine watchAppend 2752861837115030553976 code5148 512 1024 ⟨1727781385506805361302,1717548735256373490409,2678738569061486787347⟩ ⟨2417733826134710965425,940881098985199741515,2768291107758950058842⟩ see5148_5 ?_
  refine watchAppend 2752861837115030553976 code5148 512 512 ⟨2417733826134710965425,940881098985199741515,2768291107758950058842⟩ ⟨234525886121107280133,2627841689225118773253,2868324523747627227602⟩ see5148_6 ?_
  exact see5148_7
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem go5148_0 : scan 7578248294244341013273161957724189192033075 2752861837115030553976 2048 code5148 ⟨3218812613196901866225,2752861837115030553975,2⟩ part5148_0 = true := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem go5148_1 : scan 7578248294244341013273161957724189192033075 2752861837115030553976 2048 code5148 ⟨676963265461602184962,2651569238021428739547,808653730789254077293⟩ part5148_40 = true := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem go5148_2 : scan 7578248294244341013273161957724189192033075 2752861837115030553976 2048 code5148 ⟨220346624089070002763,2727972359024235261642,619093227355038800397⟩ part5148_80 = true := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem go5148_3 : scan 7578248294244341013273161957724189192033075 2752861837115030553976 2048 code5148 ⟨262854477785454526322,2743500286756525116483,195752688882109602813⟩ part5148_120 = true := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem go5148_4 : scan 7578248294244341013273161957724189192033075 2752861837115030553976 2048 code5148 ⟨3028429872361675757007,1757349837739584953700,1482606509405337359725⟩ part5148_160 = true := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem go5148_5 : scan 7578248294244341013273161957724189192033075 2752861837115030553976 2048 code5148 ⟨135401798498186573398,2745126881553507511545,314077795777769609475⟩ part5148_200 = true := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem go5148_6 : scan 7578248294244341013273161957724189192033075 2752861837115030553976 2048 code5148 ⟨928204886091611169587,1895441115337061880679,4293827076601677545782⟩ part5148_240 = true := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem went5148 : scan 7578248294244341013273161957724189192033075 2752861837115030553976 2048 code5148 ⟨3218812613196901866225,2752861837115030553975,2⟩ data5148 = true := by
  refine scanAppend 7578248294244341013273161957724189192033075 2752861837115030553976 2048 code5148 ⟨3218812613196901866225,2752861837115030553975,2⟩ ⟨676963265461602184962,2651569238021428739547,808653730789254077293⟩ part5148_0 _ go5148_0 (by rfl) ?_
  refine scanAppend 7578248294244341013273161957724189192033075 2752861837115030553976 2048 code5148 ⟨676963265461602184962,2651569238021428739547,808653730789254077293⟩ ⟨220346624089070002763,2727972359024235261642,619093227355038800397⟩ part5148_40 _ go5148_1 (by rfl) ?_
  refine scanAppend 7578248294244341013273161957724189192033075 2752861837115030553976 2048 code5148 ⟨220346624089070002763,2727972359024235261642,619093227355038800397⟩ ⟨262854477785454526322,2743500286756525116483,195752688882109602813⟩ part5148_80 _ go5148_2 (by rfl) ?_
  refine scanAppend 7578248294244341013273161957724189192033075 2752861837115030553976 2048 code5148 ⟨262854477785454526322,2743500286756525116483,195752688882109602813⟩ ⟨3028429872361675757007,1757349837739584953700,1482606509405337359725⟩ part5148_120 _ go5148_3 (by rfl) ?_
  refine scanAppend 7578248294244341013273161957724189192033075 2752861837115030553976 2048 code5148 ⟨3028429872361675757007,1757349837739584953700,1482606509405337359725⟩ ⟨135401798498186573398,2745126881553507511545,314077795777769609475⟩ part5148_160 _ go5148_4 (by rfl) ?_
  refine scanAppend 7578248294244341013273161957724189192033075 2752861837115030553976 2048 code5148 ⟨135401798498186573398,2745126881553507511545,314077795777769609475⟩ ⟨928204886091611169587,1895441115337061880679,4293827076601677545782⟩ part5148_200 _ go5148_5 (by rfl) ?_
  exact go5148_6
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done5148 : checked 16599953313610173 456522265519324924920313775 2752861837115030553976 1048576 2048 code5148 data5148 = true := by
  exact assemble 16599953313610173 456522265519324924920313775 2752861837115030553976 1048576 2048 code5148 data5148 (by decide +kernel) (by decide +kernel)
    saw5148 went5148 (by decide +kernel)

def base6399 : Basis := ⟨95146912670306084426389584313882363064698395,0x17c3c666c06f26ec28725726240fe6f2641d5d31309b53a3d5b0c9f6e4cdbae9bb6384477ec7a2af37fec6094353eeeff09f3dc4a37c6010c3b60d784882164e6ad61b6b99494606bc6d2ceb27c8e563f8ecaa8203c2c0f66bb499ec714b51b77eb5faeadc3a921778019e459f159a87cd45daed558c8ddd188f7feab6d7ded0c27372c877,0xb81571ec2d81cc4bc39b7fc8f605e1fdc6aec643239be73f5ffa7e48f5876b928a6101efbe3804ea1f080be4ffc33f9eb3213bee74ca5c64755589958ce198fb2a42b5d225777cf97c31163de38f99ba7cb1a8b1bd73e85a48c194b3d181bd48e2ae1ca61e4896435bec196a9fd2730f07c8827c3ac61ee0eb97ed6,0x67a1634b9a738c2ac4d23d1a440ad88064aaa9df3d30e586f47121056e506d2319af7d894ef6864b1f15b0c3e96b89bde637e89a65728a9fe83645e37a7a10c0bb50fa042ddeee2a3ba60a05008cb0eef1c07943121f580c2db1f57c1868dafff80cc0b2b47df59e5318ec59ae5abab08d4c97144ca9d09c6ee43686c17b4d49450ce415c,0x322baec33aa7932e2d6d7840cb9cfd18ea98c2acc089a70c3c35f75cd359161b51dc28ba64951834edaccd54b842b9b725b6f7fbd168c85ae112912938dd5c7c4fd46cb63d4da83927c49b5d85b0d3e5a7aadc3cdcfe24e7ee3730e1d6fe177924f618817cc2ec379b00ccab47b06986825d4f19e6376e70b93fd11,549755813888,37778931862957161709568⟩
def code6399 : Mask := ⟨4101,4123,0x1861ce8914288394f45800b221ed62dc8290d84744b26194e1d0fde72819876aaca4959c1302e0208860b4d488580434602c73510590a2414052ddbecf11d40b21226b28081501b4e239c47dae4345ec97914b6acc29ffa48b2a94d03211c80f60613895020240f292ba1d30c11d91014394188412382814f2022574a28101242a044932621c7c81198e43c254110a1208164edc4a02c2a6052651f28c4003845fbb0a1886001c325ec052beab62314866ec979310ec021308ad128d28c0f90400b53b81a6332121c413c6ce5a8c10daa03ea00194016fc02f06049964b051db110b24500853e18f9814c2eb340d01b6b6aa25916c9c4494b0c640481120b511c06cf01a91710830b9009fb9a01ba45860061c86a7111e92b822dc70a4c5239bf2e1655a40164520320b0cb00a4ac73808f560a376187706a84e73e27d258b41205442d40920a1d4d1b523909589e00ae274c4ea7c3e8a2b0459610d2808981224cdc18b850088da4d4976884ba07b0514212c01c3d1305030142924a1a299200b501210be3881053050192760c0ceb341e3800dac602f97870207e1ccb2e10da2e3ad3840487c01011ea820259c2ae7ca4cb584585c20215822c80b076010082488010d28ca698256ec55e120c2882600a12c0c44701a3bba03a1b812822a13c34de593f0aa0124c209c952a005c4a3a0b7916220834a1980b4220e44821bf884,0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000004020000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000400800000000000000000000000000000010000800000000000000000000000000000000800000000000000000080000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040040000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000001000100000000000000000000000000000800000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000800000000000001000000⟩
def part6399_0 : List Block := expand base6399 ⟨9311085523548344179633,9754327894340341705877,2⟩ 24 0x3fd3fd9dff8885fbd467f80dce10c67097156f11e2591edabec3087a96693ff41403ab06c8d5257c020ca57e5e11f4af583263169d8e7bcc0cc1779d3fd3f5772289a59231ef7a05eedec976f99490b860585f7ed8c4aa597fb13ff2750f8baadf7877b4e64e04ae48e372081d6e6a085a1d00c7405b93653fd4127b7a92c84040b9d604160759baa23e7ba0dfabccc610c313d08b243fd3ad4462c6c94b7fd8ca1d08d454f23f1862a49983518b85c7d321055f3ff3f918c47a9e0eb91f08086cafb730d148a01be4cdd39472cb2d9dda1f3ff4175f82fab7c0adb4d255977d53a1b45223796ce7092f90c6e8d0fee23ff2c221556eb70e7ab17037c2034f420c411325e56b63dd374faad30f9d3ff37c5f7d5cd2faae808c6d9db3c1ca705a6599f0c997eecc43c726aac73ff2eac167897de513c5242dae557b5e443b1e0f620a476a0ecb228e91ae3ff37a002048d6618055b44127c155db9680e6376b57ab9a09cc67ee802e3fe1acde8939a004fa3fcc4f1aafbed97e22c64cdcd37bbef64b7c99132f3ff2cbc62b9b13719e58c258908b90f83887cd5aab8af70332c8a3cdec3b3fe242fae8cd116bf65ba4564a74520f38148a9069680169fb4557e520d73fb41b72064887b4b4caac022d7fd70ba24df5d9e4e4bb9cf23e0956b7173ff30e00e1e0b8a486238027df6abdaae692c81a64d1f4e561cbd853ac303ff404e68a5ac01be173146150642bd98e9a4bc1698478a7ac46b90df27d3ff33a60084eeab30ec8604e18926bba84df7a98e6e5b32bd1482e51412b3fe3d5353c3db24a863f0a2badc965f0154665a5a2e0790fcbc80cea65993fc41f60c478bcf5dd60b405660f0dfca300ec26625aaa1b04c08784af403ff4017edbb61af622ec3a0da16c87a5fcb60a36a68e371929cf3bc6e6373fd41f5003881e97fc7c740cded077ec915541ba5b894183dcc573c88aab3ff360d00aaba322d0601621e0bc43f20adb6c70657083b234ccb748dc99
def data6399 : List Block := part6399_0
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done6399 : checked 461226539831149053 206291061882819071042484215 9754327894340341705877 48128 1024 code6399 data6399 = true := by
  decide +kernel

def base3427 : Basis := ⟨356212236313659062214157128500035246386272984235,0x98f62d2b06e31789afe34d89ddaa86f315fdd241a4e6b7d48b0259dbdf5352e833362d053c4aba19bb7d760125bfe5e0df9bc0480df81457174eebc1aeb78a4a21381aa6c1db234a953844c1f2215867fe2fa52c643f5652db90be5bbaa030206f00db5c4e1e14d21d95e1ebc569d4850f7c34b0de7c53e1089420fb0767bfc618c5a769e53,0x135d5422e20f0abd5e53867e7daf68a301dc729bce99c790268320b6a4cc132ff35fdfa2adfb31978b6c9835281e7e4b0a572f33ebfb078508827d2e51c08e2f57f2789ef4db6254c0b06448207cbe65431d47a81dbe24a3c3171564005c29e34b14ad5bfdbed9aa52726e01cbf2d33428caa7b7dc227ededae724fe,0xbcb64823f4a265ab49a9f83014d0ed0b292dafa6c9b4bebcfb3fa35f979753fc28929871129756b2fa549354250b0576bfde4ad5f5aacec42a0ba57b49aff4b1a04dbecbbe7978d6e204a776c81445f8dc75a2ba9147be54549a72eedc06613603920db47ce2a4cc6e2fa46a616eb5b94fa2e64ab3f81cd0da8d0293ab2c091d39e75bd182,0x17e3f67001715c3aabef27eeb5b001e7f637bd31234babfef9b2af8c43e21ecb428945d9249726e10f6ed55c67401456d4ec269ee586d8ba83fb4cc456700cc65cf4bd72bf4f53f32e9e957aa93e77ede4b4af4077556d198b8a9320fae31a1f703d6634e142b4990033188d555624a5ae97b932b2eca021009afb9,35184372088832,1208925819614629174706176⟩
def code3427 : Mask := ⟨4101,4123,0x1a74e8120fc01110788158adf48c74831af5c70902cc1c0004e20c98c800f3025811010332d42a4a06003a2664c1526e5c8b82797a472d4e6108163cf285485263caf0a40099800953cb2880640833901404466cb8d809212f48325488518233168c60818068a47b5c01001906332c889d04341bb8a20c8c001891272046938b651af54c90e5410953ad0a5496c404e584ec242162bc044fc4ced915443d3aad2e2881985ab644d141510a052ead11200b6228641a090d35b31d11a94500f5688ea016d6e026173400170e4e83f62a3482cc26e721bd1180b9d34c0a7e0c32b8ebf0a9a4c91e649a084e24ca0416192120290eb460e6a07f98a048a7360e043c0195468857babae20750ff308348d00d6d73c341c0ea682a80038a158480bad0465ab421368525932033f8a46438a922e1489c213d62623de03e394c6304986122428064328805009a56001491706a1c180361323234004302b0190496530c13ef0028341204792424c661102e600011aab097019c08c00640c05749825292d43d9282c290208c450cf62a180a01a821531607914d1198148e4812364062840b6dc70e8526ba6bf14271b84b2f0e2b48e05588b83b89726a258c8b13243108c0e0cd24ef830f0a4403526d94b2d0244295acc8497209305047ce0d435128593600cd842e0130a45d74005a6332908e69884a2a42333c20c885987654680d14880,0x80000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000040000000000008000000000000000000000000002000000000000000000012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140000000000000⟩
def part3427_0 : List Block := expand base3427 ⟨651580168383479289921993,596835183542038733095557,2⟩ 24 0x3ff06ab32fa1aa57f0d942b84e9cdf2238f93478aa646f853c669c425f36243148ff9979698df21915118d12494c9392009d1fa9cd776aa7915ac552f9ce107921e3fc714710219a0906fb65330e5fad2b3a6ebfe52302693f919da2d40e422523370ffdee2a58d250982443b8bc3f808532fb803d16c7be2ccb222af9efeda0f5d5c33f97dbb9530d218843c3adf00cbf43c231947149f69605b0c91ba2c138d29691f4ffca40c02b3299cf2288e6d6c3f391c4200adc8e9064e3613052a6fdaaa15362e3ff6a0518854ce059093b233ff46143d484b5950f5a9d03fdd1ea6befcfa11c094ffdb9fb9fffe4b92a1fd1509996cbfab3ff0a6305061437be1a8caffbd222c78e3fe76f00dfb9d502a7af99e34ff05af70f1609da79b60182739553c1542ed82078ffc7413ad4e9a424555fe55f762fb0d57e5bfecd30ac8b4c13c1daf8fdfcf2b013fe6580fcd94627d49418cc2687ec2d6d24769845d972a4d93ebc8c099be91f230ffd1cb738b3f49e95115f32d6b278ac868c261ce99555340483ad70767b1daf893fd76fde0b0204dd6c67dd7129cfa801c2cb49cab9db58d22921a2bdf681f44600ffca5d1ef401cdc055b7bc9640af42a96784f78e92dd99239b0a8f0211885dcb73f87e5021d2c09f5e16c4e90090e57af6e557fe455f7ce52d04390c01ee4f810acff1f962e24921b268c00574038d4349412fd9c3532e0e73ddfc9f6ff89fd22cd93fe6b24906867bc3927113716b46c4f7334876fa28d87eb04cb5b2bfc0291282c8ffd6ee12b703c36f46ac74eff4d3df3371a9943f64bb288610079af00222a405d3ff6dfc0f113f954c914cbb11c9bded5a2a2430a76e8bf8702804e3fab765cd548ff9c1bb30a6a6b79c6e6f5c4a9e7f3c71ca8fd1ee2e053bf65ce53002167ba6a03fc7d629ca3c24fbaef7e6d1561ef42e95bd06b1cc6519d23bf45441cf4805c068fedf40860a0230565691c340ecb3f876e6ed01eb5266ea439ced8afbc73bedfbc3ff6d1fd1893cbdadb44fac187c9423721aa44e7c83751e29031df409c1ddef99cff5b49fb52423089ae2cfe45ee4fcd28a5e1393084a0000d299489002bcf87e8a
def data3427 : List Block := part3427_0
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done3427 : checked 2360076660828498573 150932485467913450482853212695 596835183542038733095558 48128 1024 code3427 data3427 = true := by
  decide +kernel

def base3798 : Basis := ⟨370459328992413389964708653686586994305653376115,0xf12955b3c4d45e20b2460cd38683955273af2278a5221cf19605dd9d0955d98617fe7af3b2f9bcedbf4c718f6975f956e084d96589d236d58a07e229ae3873ca8675a2b8f33c819baf9a074ceaf7c86f01ba2d90b4f68801d1b81fead2745baf8d3d628fef5107fde6f13ca50cdcf94e908ad759b8068166301ee933a5ac2640cb92b58dc4,0x1df0080e86a50114233959299c82cce73ba9ac25c0a771d67472455444990a542e53696cf54f1cf81550f1a9db439bfa9bb85c28578e2204430c85606f8a7584cb0d1614e0a8e16176ac6e7eedb49dfb5c0c8a23f78f0fb105140c4e6814b4099c90bb18f1ded8e618be9b709ad2cb463d6df28f9ab7508c8a521df,0x2d1db9800defe54ee1652f11e397194b6cf458489f92b14e1f98def84c4946dc20711993dbd4f7945b7d9faa1ee198bf6e2be538a3e77d920b33dd68c0c895a4aa59144294f5f2507e60712da9fd67c2ec533256f668f348021f06c56a891a6d12092913ea4bc2b0caae0774ea41ffaadf4ef2039c1d348203f967f9c715f515dc9b0429a3,0x599c66c7d0529b0647f937fd8c2d4beba0d749dc63067f2c297867e74d26cdcea61c2a668898a734fde98f244b1ca40df1abf93e2eae89eb5ac7922f7e6c392736338f224d9ece5e0a5890d23ef559d5873396e68b224649b99e1fb5ead7f180057985749010b858e13c1333dae1fab15fccd2a83ad3378526746f,4398046511104,2417851639229258349412352⟩
def code3798 : Mask := ⟨4101,4123,0xce5c99524276800126e199c1b015472f7955e2d5eb96b249d4ab85261c6cbe527334e2229244300001a014c6a5fe7640eed2c050000c361a112070352a6d01189a203af06be680dc321ec839d0a4250e42398c7df82af8a29b66b20acefe22a8748a88a61005836b4cd3e8d88380f0354624d0f155101a5a2a40a02a09103c1001228d612e2220920887c0302d2b5146d6d4e4d4d00a820330b4f1a158074516a833484c0404fd2c8d832b2ac53005887d32655884c82040ab2dde1c7dc3403304410872b76849084cd513031820e186a1a4443c0490856869810c34b337b8476f009a40b49a0db70b40108b2108e1a570403f7c001056e340004254b19e4fdc814d89ae90061f612acb5e1081a064210e00b426b748b4389555a46fbcc63104904540abc8b11a97e7c2fb83442103f6da342810818c91bce17447cad5888652320533e4d4a8f1b7e3088c7e24e45a068a1e89004bc2c140af94801ff9896ba00a6188d02d9aca652d214ff094813c9929a3f30c749a130052c2199a9a4f80040580511d820494ef54b8d5679f81a93458220810e54dca012d9837260b4134bc04802b01a702949032342351cc3997185282a3b1742c4a0860a24a29442e04501497741bec46f3e70109108e9488e071b062e8898e504e8002dde0831b808104125827a0911152ac42c0c6e2424a0d000b990f7c0701125aa5190b2cc256a8208,0x400000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def part3798_0 : List Block := expand base3798 ⟨195538877952547066569457,608653702028019698107351,2⟩ 24 0x3fd40021fcf1ad2b41f74d98b3108c800aae760897a9b3836c474f8a8e49f8558ffd01633b16c9911652c58400d725ce4c45040d835b8d94f844ed64b86f0334b3ff17f5ab284d2676ad619ca25208fe95dc16430116b0de60375d194203ddfc40ffcd9374e2e855d41ee9a4c1b0d5b9d66f21e0656e97fc2516cd96555ece1e533fc3ecd90893806e7a06c50812d131de35617b3090ba45a1a7a3d47ee6f54a9f8ffce4181869f7512600fd361e737bc5da01ae60eeeb80114779ece4ab2ecbb8d3ff3e26e4c33c12891ec2788271ed49958429411efaa52307552129adfe301c18ffcf4ea19e75f228ea753ea2d208c95098ae9655721a493609534245c84847bd3fe247b472a76912bf83cf50f94866ce9002b9d0610d7e2a6cba0795cd283cb30ff8fe86e377efed33bbb0fe026686684c31ef79a6238830c7a3086292daea1603fe3ff95e54ec22bb0915e3816043b9ec2765534dfe6136bf93d0b8905c5695c4fe5019866674732a61a6d000082bc5d0f01f5344b5d79a2ee343f6068c91dcba3ff16c5251e6689fc0c7824a6c34ac9eb8f7af7138b6d07436b54f985fd86c0a4ff8d302a5910e79789445e633655a6bfe20c22479429615db4a71a19eb05e1b63ff39c92dac69ed8d15cdbd900fd1368427eb3734d86694fde9aa39b6ce99a898ffcf81f8b7e4a8358b0ca1e1bb08ce0701b12291db790ad203315e522c7e2ea33ff4030396f382b5b6ecd8601b64bb4a3df71e144e463ce8067f01904624182c4ff4c42812238048c15a8690360abab4f3dcbc9aa2e794660ac75a61076c6c8643fc3eb4af5e215920d88953861e0be83940bc50f9c4679d91227fd7e5634ffb4cffc720175214c2617cbed94b48b49074fc325880e87c8c4804b89a4d1928a79b3fe3b2c12698798b7db0a79844f2e2df411bba3d449a03999348898c6a01ca808ffce118e401742653ac6fc42e6ada221aa5ad18442580f8758032e841fb5e2bb3fd391f20f81ad8317f717a03c53434f97cc3de5c11608352f2b0386626d681f4ff8f7a5f11f1a6a09ba06a24c4c91bf9ccc0fbabe368813bc044822bfaf50546
def data3798 : List Block := part3798_0
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done3798 : checked 2360076660828498573 156969193052553063049954880255 608653702028019698107351 48128 1024 code3798 data3798 = true := by
  decide +kernel

def base6679 : Basis := ⟨36231655232779617898650051579583687995,0xc3d4a309882e7c001b4a957138b2747070c90efc1b26177aa54fd659e20ac28f124ef818af96bd7dcfb92b97ef2cf13503f4885106ba54a436ac6456f1fd89fe60093b691e943483a52b2a83fd34fa3306b5df7cee10d6d3c8b35bef846ccbf69714dac9b13ba45c987d4710784c3531dbec4a3881fb50560509669ed48d4bf594f005f1,0x258252108cb68cf6aefd2d40ff6d9f9a22b32b9aca2cf367d886a2d9a4757ecea8e87e376835de554b12fc5901a6f2566fbe5683fc2d7e45aa0f4c6b7333a3a4745f79e8089faa1b2097de05742284852f50c9079f6805c4a4d20361fb9ec2470582b843296465a7c1a04e93488426fb5b0aa88ddab2f77eef009ce7f,0x6777287ebbc22614c30073f83ffef0ebdcc2ad94c158bd543c61f3b8fdc6d74990f72afb07f15510d9c2e3a673e81e53553743ec35c97186b9549ac9469bea61263e9eecc21ba42b14e9929e856b59d53e329d9613f267dc0417381103c59be812fd5bb27ae3246b469fdf65a5b345c0f14c077ab43ac56a32d30164090eae96f45fd4c7,0x13d14e37159d7cdca81faaeaeacf3f22f798321c79e10858fb46e67d7769334068953e759dd9dce8880d8a356dc164ea89f06083f230492b8d0c498335e522dc28e834bf044d9c29192c7094367cb0980c47d5b22e08fe36f8a76199d74d62943db9f3d829d2ff996d7de8d37b86508f18b4fe5b208788ffb13773a5a,8589934592,18446744073709551616⟩
def code6679 : Mask := ⟨4101,4123,0x1021d441c5003e4b904b0a76c40d30028035411a8511285643fcb1911b202ee13a2a5491f02043074148004a26010485c8c72312243e38a5526e0fb2369870e3560dcb10b00f7b06e1a11910449723c81215efb4130ad857a2009518ca1246a0abf105704f0994c4d23b62dd536950124b3e7c10449a24264525820436782882c90a4410004104727c2a114b1d6887a00da750d099dd16c1c6a5142948401a1dd967dc244058fca4ac0b3582264b0820d33b31c2b24d00d4a30d736889d30728c8645088cd051bb467d2ce028459c8649c1d3780b1383594001322006775c7273ae21b860c18b83dde9a120f61b2698ed46480dd0c1a80cd9626c00119341182018ef80e2f333e4ac93c504c1687e5d411da08464948b44620c6984d1a284289c0880ac17806e08c1168c8360a41a0024412ebe2ed3105040834170d420036856d5850bd00292e48282d0d78a060b3bb1c3c008ecc10827aa24c209620000807243644c8a35b0e28211920e031125c1402c08dd508e4c06d8b44a468b101712b33e62d0f1fa20518a15084a0d9501c8e0a57bb80c6080f6093a5208bbd64019986915131ca9998fd1305c1b0031144245048301364e22fce2abc319907400cd603990d04486121dbd70d598b240300d418db6ea4842436006726c0f6025620840474e28700f6c441386a2cb4830150320814790001114cb0130c8a41f04ffe14a5,0x100000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000040000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def part6679_0 : List Block := expand base6679 ⟨5986287444930211453,6019273646610495967,2⟩ 12 0x3ff4a17f00f396347b40bf6d63587adbb4991c45fe0ce5cfd6a8ff92e47293c132fcdb079f5602c2d91d98deaceb967216c3bc53ff4bb2a1e689e989584cfc0b8d5b248099d3717cc8bca2a2ce4ffcaee41fc8def6d6b905b413b654b191b6442a3d5d501801913ff4b9293854a8a311734cf992dda9973bb893bc232ce09c9e20ffd3acb679211df04f0b855a61eab59dab66ab1edab26918a283fe5235a8610bcd7130113be8f977f9652571e6da0ace9067d2cff9472dcd1f6dc4f4e00cf3a372535eae7e285b2b25131deaa13fb5300a79e2560874d062ad1c0c94dfb5f4cf79684ced03fd4cffd15b5bd8bece80dd8917215b23082b4c697f1cd1b1cfb0f8f3ff452545f17daacf0d330d4967a17e372e702f89ce55a585b84ffd4b6feac5358a0c0006daca6d6c5e102e520b06512f01712f
def data6679 : List Block := part6679_0
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done6679 : checked 37951597826309277 954680627640469482935 6019273646610495967 24064 1024 code6679 data6679 = true := by
  decide +kernel

def base6676 : Basis := ⟨348284297365813067947167243380417138933595,0x120b9d021d35c274596a28027a6ee4e98c1d8a7ffca4a146cfd07b9468520a50d0ad770d37a723eca80d1d855996c01029c403ea2f4d0b20cf68656dc1d61ce9c0373888d9259ce75d47672a94bf188b7a7ec8abdbe451b9a678f3a0b98a10aed2e9748d917608e8cec9fcd8c451ad39058c388b0eb7de17eb4a3e16856c4c500588eb5051,0x9065a6c9175325d3a096a435d29a4619519d292d92cb520aa4cad78aa8e8aa91a7ddd6e9170198bcf3b9143e76d9d5cb73b150c32c1c1932a2ab6613d7903615e05d4cd564e873fccfd5b6738019ae33eab2eb6b4a53a70923c649e37d97a629ed9a12f0861d01f7b6e48e136d7bb0db550bc0e956602639d652b116,0x7786650f2f5d57e368cadf0f28c50d599542dbb23b37b676198f10d26d390ed2b095d0ba241bd3542a3ba05d3a5f5e60029b229894df56cf08de5188c40df4d35234dd93dc9b061e2b281f2bea8de544b16b4234511fe00a4d76068982df19496504cf77a587e180e5aff9fce8c4b73f7189288f2ad8dd7a37a16c58bdfb691d1ee7a7cd5,0x3bc6d14d1e0cecc9a79d47c0bb411b017accb9b8c70ce01eca9b7f1b7582c4b985f168c2743e6b87753c0d2236c785dd033fcefdcf5b3e4dcad5b48c36cae49417d29f1d1690767b71e21867c4575ef05ad479cb39e95669086a1a09fd361f87c3c51af5e954d38ae970e741b3db9dbf57dcacb0ba3f3526b6450d9f,274877906944,1180591620717411303424⟩
def code6676 : Mask := ⟨4101,4123,0xd65170c160b98031524695c0e003e505400141f814308c4886b3410b294803499f704b7324200ac2ab2a0820e6a99838080a4d30b0047e6b6d66d2704eb384281aec14e6ca8bf8c32e407254110128780934403c1240c8122e0da50400ee3d61023047bd5dc2a1e542789460d3904b1602b61d024922ea9c0c779e307cc1e650c8150f06f42a04a632c9a5c38b405e6cae39a956ba910198da19410006248000500c3a494018535857401e7793a9c6e9a2ae01f830028d2a60289bfd040336075e09cbea901d52e066a40b28010224701d4982480740c2680025be00c3961094f8f4ac01f7937ce55580a71134946044000800105ac185a3aee287192280309742bc405d9ef38b4612d30004e881810e0320852c4188c080ac089229904540a5210303a375a5a18063420dad89212347cc24ca6a09445e1dd4465c024ea8a65634f467b00e8b024739e3a450618057152a480981d38d10cb2004d13cd1c36da5140209a40e208bfcd0576125538e2a03ff00021490748046551ecc6840701f68838172200a2f1218858c45852040f0b82561371b0859dd24a0100c1968006e3f493436887e717a21db60a1cadc8a4b98684c0001b05324a18816f8f815408997494c4c18e0a04da111550ea65047c908057832e9391debc0b586021f8d7680384116c0cf002000d4660522251b7531964164442555409723d858c115814024c06,0x1000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010800000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000008000000000000000000000000000000200002000000000000000000000000000000000000000000000000⟩
def part6676_0 : List Block := expand base6676 ⟨78807010985524172785,590156163541323245195,2⟩ 12 0x3fc716135594c4e67e8a4408dee913ed2954ca6591e41e562f06f968e3fe7bb242d4d0f3e86980323f4fe537d0b9bd58d8dc0c81df65b0fb233fc771e0d4a643230be602834ae21fe2a50d893b4a10ab1e73ebf33043ff741511469f1d8f8afc3179b9d8fb224d45f7c6a10c8ea16a1f955b3fe6671ac38c4c202a3b91b0d520c15817f9a1bba4bed29da8a1c70b53fa7f00e1076d1d02f28c066f0db3a665b3a766766d09dfe2944069c83ff57039b9d55e40e8a6d0dd3b37b7036f703a619c822f2e416165fb43ff5fc3c6b9dd59f496390782ddb9581bb9d2998e4a32849ec21237bb3ff416ed52a4899831f957c0aa58a59686aede72b07bedae30386e6643fd7ee3b697396981836412344f77b7914f0f27ad09746d60dc7a947c3ff292d0dd51fb33a199e62b6f2987d5a2da7ee56667d8a96a99f3a523fe5c1ac54a72801bfb7ca106209204f2d6b25801fdac0c607ab5409c
def data6676 : List Block := part6676_0
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done6676 : checked 37951597826309277 9177065454787548123995735 590156163541323245195 24064 1024 code6676 data6676 = true := by
  decide +kernel

def base1699 : Basis := ⟨2343514476415700958594249352480457379075,0x40a6315697eb7c232813f20e235e1e636fd2e64e209a7508539a5288561b9ed9544435c2ac5358c2b5084cc71508eee5c1e1c26692524e6ca1b132e57b0fddc4584b5ad87a4567a9d23e4b1e2313577a5864ecb6801344a4388e4999205527975057d157a4280398f41f0e796a1c3817f93b0e4330825fff6022088dfceb0bdad5ca970e1,0x18a28212b0855c0cb95da4edfe9be3a07900eb681cda899c6c8dbec7703aad59234882d208e8aaf14b87b35dbbe95f76b55f1750c764267b3d3de9736e5a3f5c411d94de342fc8a3672d229e52b0acbc4a23307609c747cee6c98fcee938388703790a1c6a7b2f52b7394ff897ef2b31e40acae4d8a0728e7b0254db8,0x106ea2c8549cbbe831cc8849016698b5c5e25256cc01ead9772f89626417d5dd38c09a2ee3301356b322ca1b22dcdb01b2c679033fa28c528cc35ebbf02807a7f914d3b6e550a1ffe6eb7308b921222e9e5192f13b85d82ae2b30823ae13e2d6b2ad7873280708a97101a275d3935e71bee2df4a2439e0fefcf1650ea649461035371cc24,0x642f400160a07ed37174ae6cae5bf30ccb3ab93f75b09ac04f000cd4e4cf26710ecf6a8a690cd5301813598220b8da5695a7534b54df9f1598ecc868f27e215cb5b0e3c29ca045cdac64ebd2dc57ba8aae4fb18ca9f0bbeb03b61012ee32e35242043d3ae3ff578584f14d3f11d7b529cf86ee0d9f148cdab12716bf,34359738368,147573952589676412928⟩
def code1699 : Mask := ⟨4107,4133,0x24877b05113418dc2c08214a60440102f70b0228728048134119c2c08a1d6c1600c0cc508006836184912018d0080120c20040450e2101222803b05901430180c01211e40044406a30b226033281011032482c808190e144490a600a202856804011013182c89215281644d06b30b024855b0180041204008981d680244008d503022002b0080342b4c00092152e0640c0af403226810a84910432d8240921c261404d0e570b206835a059430298c0809208a41604d069600002073284813411880c8881d4a044440ca308222816380112410c40c09a04c41244c0ee50b206032301910039080001a1dae1040d00f508224073a0590342b080c8801540064000ea70b220070b8091043bd82c81a00ca144440cb40b224820a84812419dc0c08a15a2164410ee40b22201280181343a542c88204ee1644d06b00122283598491303adc048881cee024450e03022208223819004209c2028a1d6e1604d0a340b2200250011130284c04892096e1440408b200000832b819120039c2480a1dac1444c0c5700020073b811130019c288921d2e1240806e70a202007880110423542409a0daa0044d0c140a00685600491003bd82488a05ca0440902550920687530581303b4c2888a19e81404d0c6508022045885912413c0008821d68164480c750a200820a8411343b802c88a0d4a0400d0a430b220856b04801039802c89a146e145,0x40000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000200000000000000000000000000000000000000000400100000000000080000000000000000000000000000000000000000001000000000000000000000000000000020000000000000400000020000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800400000000000000000000000010000000000000010000000000000000000008000000000000000000000002000000000000000000000000000000000000000000000000000200000000000000000000000000000140080000000000000000800000000001000000000000004000000000000000000000000400000000000000000000000000000000000000000000000000100000000000080000000000000000042000000000000001000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000020000000001000000000000080800000000000000000000800000080401000000000⟩
def part1699_0 : List Block := expand base1699 ⟨14508138324269665953,48409859289360684513,2⟩ 24 0x3ff53ec1b3db3eb0f2ac471eb40cd36e01636ddf2e840431dc42053fc4b5d7a72cd5db606014f65825aa57c6efcf383deadc96a43b0f3ff2bf2562e7ad541d72a992c8c01962a119ecd0f6e03c08dfcd343fe52571edcd557b07ec0e774cb4a208923f60e33115a43a3e5a533ff532b76cd148c2100c25275df5b95661d96bcfe7ee340dbee1c93fb5242d7edae8852b4003c009db9ee183f4d2488e9ec4768630ab3fb5054bf8db4efbbd1408e335c1c4037ea2dbd6e954fc2b8e88133ff47f402ccfcb55680696a7726446793cf9fbac4fcd9b821606b63fe469822174f4c52d1e2e4ce1b0c91c2aff9699028eb492fa22983fd4b1746dd604af5e662119344dd02e2e0e54033113a47d62e3193ff397aa7a374d0541fe87ad404d26bdbef3a57d732b845adf9e1e3ff4c624d3ef25ddf46699deaab2b2f8606ee002de566c799a400e3fe5390b02084a8627e80f15b10e7a7ab189e18d9a71e43fa3b65b3ff53ecc4f702afc331a041d4c7c74b00b21a294978d647c0bda6e3ff512af98959c5803ba4e7ba2797be049d15e385ce91c9a88fef83ff4b61c18d421a97afe437f306d202d97d79cc30628dc85b036713fc52852c64ae664f9e20b30db24adc5d4f3aec592ad6b93dd09cd3fd4c3234bd574bf593c1e687e9124e60522dfe19486c4199af73d3fd53eb9799ae0ef168c07fbd402c97f67d4d9e9a370ec5112a5033ff3c56a299fc917ab9a315afde6d6854fdcef197024fbe9d4fc313ff3f37b8116e894a23a2b0cb61b87d0ee3d645c618dec6c4125323fd5039e83be4a134aaa28660bd2c52a36409639d6968c71dbc7413ff47da9cc814233937a5161fbb787ad0130916a7af63cd857e2d53fc4f631ce23d05ad4f60e8aa1f894edc16aa0509e0f540eb5e818
def data1699 : List Block := part1699_0
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done1699 : checked 1686647389597677 1389451340493112309772975 48409859289360684513 48128 1024 code1699 data1699 = true := by
  decide +kernel

end HazelLite.Frame

theorem row103 : ∀ u v : ℕ, 0 < u → 0 < v → 3795453934032117047279855*v^2+1 ≤ 2^41984 →
    504067897603413*u^2+2 ≠ 3795453934032117047279855*v^2 :=
  Hazel.sound 504067897603413 3795453934032117047279855 43739758629628630075 41984 1024
    HazelLite.Frame.code103 HazelLite.Frame.data103 HazelLite.Frame.done103

theorem row105 : ∀ u v : ℕ, 0 < u → 0 < v → 6377156549000957063766221975*v^2+1 ≤ 2^41984 →
    504067897603413*u^2+2 ≠ 6377156549000957063766221975*v^2 :=
  Hazel.sound 504067897603413 6377156549000957063766221975 1792908222509660153302 41984 1024
    HazelLite.Frame.code105 HazelLite.Frame.data105 HazelLite.Frame.done105

theorem row92 : ∀ u v : ℕ, 0 < u → 0 < v → 1334101790526800829997950209975*v^2+1 ≤ 2^41984 →
    504067897603413*u^2+2 ≠ 1334101790526800829997950209975*v^2 :=
  Hazel.sound 504067897603413 1334101790526800829997950209975 25932178557533367798852 41984 1024
    HazelLite.Frame.code92 HazelLite.Frame.data92 HazelLite.Frame.done92

theorem row1058 : ∀ u v : ℕ, 0 < u → 0 < v → 2332331762802015305054812655*v^2+1 ≤ 2^41984 →
    504067897603413*u^2+2 ≠ 2332331762802015305054812655*v^2 :=
  Hazel.sound 504067897603413 2332331762802015305054812655 1084275596049857606573 41984 1024
    HazelLite.Frame.code1058 HazelLite.Frame.data1058 HazelLite.Frame.done1058

theorem row1049 : ∀ u v : ℕ, 0 < u → 0 < v → 1472620931731954962002223841775*v^2+1 ≤ 2^41984 →
    504067897603413*u^2+2 ≠ 1472620931731954962002223841775*v^2 :=
  Hazel.sound 504067897603413 1472620931731954962002223841775 27245200256648981358287 41984 1024
    HazelLite.Frame.code1049 HazelLite.Frame.data1049 HazelLite.Frame.done1049

theorem row912 : ∀ u v : ℕ, 0 < u → 0 < v → 5133197105048673362640575*v^2+1 ≤ 2^167936 →
    8183855095317*u^2+2 ≠ 5133197105048673362640575*v^2 :=
  Hazel.sound 8183855095317 5133197105048673362640575 6481461354001816402 167936 1024
    HazelLite.Frame.code912 HazelLite.Frame.data912 HazelLite.Frame.done912

theorem row905 : ∀ u v : ℕ, 0 < u → 0 < v → 1284287188461696021568012775*v^2+1 ≤ 2^167936 →
    8183855095317*u^2+2 ≠ 1284287188461696021568012775*v^2 :=
  Hazel.sound 8183855095317 1284287188461696021568012775 102520340670242582047 167936 1024
    HazelLite.Frame.code905 HazelLite.Frame.data905 HazelLite.Frame.done905

theorem row907 : ∀ u v : ℕ, 0 < u → 0 < v → 3060534307206141948614971175*v^2+1 ≤ 2^167936 →
    8183855095317*u^2+2 ≠ 3060534307206141948614971175*v^2 :=
  Hazel.sound 8183855095317 3060534307206141948614971175 158262343229276968066 167936 1024
    HazelLite.Frame.code907 HazelLite.Frame.data907 HazelLite.Frame.done907

theorem row4681 : ∀ u v : ℕ, 0 < u → 0 < v → 38480453157237912388295*v^2+1 ≤ 2^167936 →
    8183855095317*u^2+2 ≠ 38480453157237912388295*v^2 :=
  Hazel.sound 8183855095317 38480453157237912388295 561175955152186317 167936 1024
    HazelLite.Frame.code4681 HazelLite.Frame.data4681 HazelLite.Frame.done4681

theorem row4676 : ∀ u v : ℕ, 0 < u → 0 < v → 42175705184260882589147975*v^2+1 ≤ 2^167936 →
    8183855095317*u^2+2 ≠ 42175705184260882589147975*v^2 :=
  Hazel.sound 8183855095317 42175705184260882589147975 18578478403001711817 167936 1024
    HazelLite.Frame.code4676 HazelLite.Frame.data4676 HazelLite.Frame.done4676

theorem row4673 : ∀ u v : ℕ, 0 < u → 0 < v → 1504078878436750773241877975*v^2+1 ≤ 2^167936 →
    8183855095317*u^2+2 ≠ 1504078878436750773241877975*v^2 :=
  Hazel.sound 8183855095317 1504078878436750773241877975 110946670040399506599 167936 1024
    HazelLite.Frame.code4673 HazelLite.Frame.data4673 HazelLite.Frame.done4673

theorem row4678 : ∀ u v : ℕ, 0 < u → 0 < v → 1049953488129874436903506377575*v^2+1 ≤ 2^167936 →
    8183855095317*u^2+2 ≠ 1049953488129874436903506377575*v^2 :=
  Hazel.sound 8183855095317 1049953488129874436903506377575 2931325161710575258217 167936 1024
    HazelLite.Frame.code4678 HazelLite.Frame.data4678 HazelLite.Frame.done4678

theorem row6768 : ∀ u v : ℕ, 0 < u → 0 < v → 44585267392764579114772775*v^2+1 ≤ 2^167936 →
    8183855095317*u^2+2 ≠ 44585267392764579114772775*v^2 :=
  Hazel.sound 8183855095317 44585267392764579114772775 19101815822804576938 167936 1024
    HazelLite.Frame.code6768 HazelLite.Frame.data6768 HazelLite.Frame.done6768

theorem row6765 : ∀ u v : ℕ, 0 < u → 0 < v → 176806930581597506005223135*v^2+1 ≤ 2^167936 →
    8183855095317*u^2+2 ≠ 176806930581597506005223135*v^2 :=
  Hazel.sound 8183855095317 176806930581597506005223135 38038957658268790419 167936 1024
    HazelLite.Frame.code6765 HazelLite.Frame.data6765 HazelLite.Frame.done6765

theorem row6767 : ∀ u v : ℕ, 0 < u → 0 < v → 3728980890487188128810396015*v^2+1 ≤ 2^167936 →
    8183855095317*u^2+2 ≠ 3728980890487188128810396015*v^2 :=
  Hazel.sound 8183855095317 3728980890487188128810396015 174692413289625427117 167936 1024
    HazelLite.Frame.code6767 HazelLite.Frame.data6767 HazelLite.Frame.done6767

theorem row6763 : ∀ u v : ℕ, 0 < u → 0 < v → 3789088397396058698929981175*v^2+1 ≤ 2^167936 →
    8183855095317*u^2+2 ≠ 3789088397396058698929981175*v^2 :=
  Hazel.sound 8183855095317 3789088397396058698929981175 176094719931167330665 167936 1024
    HazelLite.Frame.code6763 HazelLite.Frame.data6763 HazelLite.Frame.done6763

theorem row7090 : ∀ u v : ℕ, 0 < u → 0 < v → 596707853204440369922963615*v^2+1 ≤ 2^167936 →
    1278910785575594853*u^2+2 ≠ 596707853204440369922963615*v^2 :=
  Hazel.sound 1278910785575594853 596707853204440369922963615 27624918267767192943952 167936 1024
    HazelLite.Frame.code7090 HazelLite.Frame.data7090 HazelLite.Frame.done7090

theorem row7930 : ∀ u v : ℕ, 0 < u → 0 < v → 62317190966840383974353135*v^2+1 ≤ 2^167936 →
    1278910785575594853*u^2+2 ≠ 62317190966840383974353135*v^2 :=
  Hazel.sound 1278910785575594853 62317190966840383974353135 8927380783537027934399 167936 1024
    HazelLite.Frame.code7930 HazelLite.Frame.data7930 HazelLite.Frame.done7930

theorem row4849 : ∀ u v : ℕ, 0 < u → 0 < v → 1773021390993717907174860455*v^2+1 ≤ 2^41984 →
    28995068598341373*u^2+2 ≠ 1773021390993717907174860455*v^2 :=
  Hazel.sound 28995068598341373 1773021390993717907174860455 7169998386205501213683 41984 1024
    HazelLite.Frame.code4849 HazelLite.Frame.data4849 HazelLite.Frame.done4849

theorem row206 : ∀ u v : ℕ, 0 < u → 0 < v → 37225135936785928842628775*v^2+1 ≤ 2^21504 →
    2225830568625297837*u^2+2 ≠ 37225135936785928842628775*v^2 :=
  Hazel.sound 2225830568625297837 37225135936785928842628775 9102573564071329880959 21504 1024
    HazelLite.Frame.code206 HazelLite.Frame.data206 HazelLite.Frame.done206

theorem row205 : ∀ u v : ℕ, 0 < u → 0 < v → 244006329850281779218464455*v^2+1 ≤ 2^21504 →
    2225830568625297837*u^2+2 ≠ 244006329850281779218464455*v^2 :=
  Hazel.sound 2225830568625297837 244006329850281779218464455 23304865327197766878486 21504 1024
    HazelLite.Frame.code205 HazelLite.Frame.data205 HazelLite.Frame.done205

theorem row200 : ∀ u v : ℕ, 0 < u → 0 < v → 1719635243128732557303422847815*v^2+1 ≤ 2^21504 →
    2225830568625297837*u^2+2 ≠ 1719635243128732557303422847815*v^2 :=
  Hazel.sound 2225830568625297837 1719635243128732557303422847815 1956429577327364237653050 21504 1024
    HazelLite.Frame.code200 HazelLite.Frame.data200 HazelLite.Frame.done200

theorem row1163 : ∀ u v : ℕ, 0 < u → 0 < v → 1898184135541393781006774555135*v^2+1 ≤ 2^21504 →
    2225830568625297837*u^2+2 ≠ 1898184135541393781006774555135*v^2 :=
  Hazel.sound 2225830568625297837 1898184135541393781006774555135 2055489302761661161078520 21504 1024
    HazelLite.Frame.code1163 HazelLite.Frame.data1163 HazelLite.Frame.done1163

theorem row4787 : ∀ u v : ℕ, 0 < u → 0 < v → 315436218115704855889660655*v^2+1 ≤ 2^21504 →
    2225830568625297837*u^2+2 ≠ 315436218115704855889660655*v^2 :=
  Hazel.sound 2225830568625297837 315436218115704855889660655 26497312632293351382388 21504 1024
    HazelLite.Frame.code4787 HazelLite.Frame.data4787 HazelLite.Frame.done4787

theorem row213 : ∀ u v : ℕ, 0 < u → 0 < v → 7925170984383796352029535*v^2+1 ≤ 2^43008 →
    2830402022303513637*u^2+2 ≠ 7925170984383796352029535*v^2 :=
  Hazel.sound 2830402022303513637 7925170984383796352029535 4736182004663780347375 43008 1024
    HazelLite.Frame.code213 HazelLite.Frame.data213 HazelLite.Frame.done213

theorem row1176 : ∀ u v : ℕ, 0 < u → 0 < v → 8748037640028837216653015*v^2+1 ≤ 2^43008 →
    2830402022303513637*u^2+2 ≠ 8748037640028837216653015*v^2 :=
  Hazel.sound 2830402022303513637 8748037640028837216653015 4975988688444224921926 43008 1024
    HazelLite.Frame.code1176 HazelLite.Frame.data1176 HazelLite.Frame.done1176

theorem row4799 : ∀ u v : ℕ, 0 < u → 0 < v → 10245168495293671058196935*v^2+1 ≤ 2^43008 →
    2830402022303513637*u^2+2 ≠ 10245168495293671058196935*v^2 :=
  Hazel.sound 2830402022303513637 10245168495293671058196935 5384974060097174915509 43008 1024
    HazelLite.Frame.code4799 HazelLite.Frame.data4799 HazelLite.Frame.done4799

theorem row6910 : ∀ u v : ℕ, 0 < u → 0 < v → 17137956863882803919516975*v^2+1 ≤ 2^43008 →
    2830402022303513637*u^2+2 ≠ 17137956863882803919516975*v^2 :=
  Hazel.sound 2830402022303513637 17137956863882803919516975 6964718785829351100472 43008 1024
    HazelLite.Frame.code6910 HazelLite.Frame.data6910 HazelLite.Frame.done6910

theorem row3125 : ∀ u v : ℕ, 0 < u → 0 < v → 12953800546659046080284135*v^2+1 ≤ 2^43008 →
    2830402022303513637*u^2+2 ≠ 12953800546659046080284135*v^2 :=
  Hazel.sound 2830402022303513637 12953800546659046080284135 6055118765456225507404 43008 1024
    HazelLite.Frame.code3125 HazelLite.Frame.data3125 HazelLite.Frame.done3125

theorem row6116 : ∀ u v : ℕ, 0 < u → 0 < v → 15170701672302328126675415*v^2+1 ≤ 2^43008 →
    2830402022303513637*u^2+2 ≠ 15170701672302328126675415*v^2 :=
  Hazel.sound 2830402022303513637 15170701672302328126675415 6552799759877285138149 43008 1024
    HazelLite.Frame.code6116 HazelLite.Frame.data6116 HazelLite.Frame.done6116

theorem row5131 : ∀ u v : ℕ, 0 < u → 0 < v → 32077430989866500812932215*v^2+1 ≤ 2^21504 →
    1956024223887573*u^2+2 ≠ 32077430989866500812932215*v^2 :=
  Hazel.sound 1956024223887573 32077430989866500812932215 250487987848241546734 21504 1024
    HazelLite.Frame.code5131 HazelLite.Frame.data5131 HazelLite.Frame.done5131

theorem row6519 : ∀ u v : ℕ, 0 < u → 0 < v → 120180881472737301693204845975*v^2+1 ≤ 2^22016 →
    35524037265407397*u^2+2 ≠ 120180881472737301693204845975*v^2 :=
  Hazel.sound 35524037265407397 120180881472737301693204845975 65339958004478617184405 22016 1024
    HazelLite.Frame.code6519 HazelLite.Frame.data6519 HazelLite.Frame.done6519

theorem row8581 : ∀ u v : ℕ, 0 < u → 0 < v → 313779883464895658866055*v^2+1 ≤ 2^376832 →
    190885054729846293*u^2+2 ≠ 313779883464895658866055*v^2 :=
  Hazel.sound 190885054729846293 313779883464895658866055 244736368830464998610 376832 1024
    HazelLite.Frame.code8581 HazelLite.Frame.data8581 HazelLite.Frame.done8581

theorem row5150 : ∀ u v : ℕ, 0 < u → 0 < v → 663020452305767784264575*v^2+1 ≤ 2^1048576 →
    16599953313610173*u^2+2 ≠ 663020452305767784264575*v^2 :=
  Hazel.sound 16599953313610173 663020452305767784264575 104910002164924415741 1048576 2048
    HazelLite.Frame.code5150 HazelLite.Frame.data5150 HazelLite.Frame.done5150

theorem row5148 : ∀ u v : ℕ, 0 < u → 0 < v → 456522265519324924920313775*v^2+1 ≤ 2^1048576 →
    16599953313610173*u^2+2 ≠ 456522265519324924920313775*v^2 :=
  Hazel.sound 16599953313610173 456522265519324924920313775 2752861837115030553976 1048576 2048
    HazelLite.Frame.code5148 HazelLite.Frame.data5148 HazelLite.Frame.done5148

theorem row6399 : ∀ u v : ℕ, 0 < u → 0 < v → 206291061882819071042484215*v^2+1 ≤ 2^48128 →
    461226539831149053*u^2+2 ≠ 206291061882819071042484215*v^2 :=
  Hazel.sound 461226539831149053 206291061882819071042484215 9754327894340341705877 48128 1024
    HazelLite.Frame.code6399 HazelLite.Frame.data6399 HazelLite.Frame.done6399

theorem row3427 : ∀ u v : ℕ, 0 < u → 0 < v → 150932485467913450482853212695*v^2+1 ≤ 2^48128 →
    2360076660828498573*u^2+2 ≠ 150932485467913450482853212695*v^2 :=
  Hazel.sound 2360076660828498573 150932485467913450482853212695 596835183542038733095558 48128 1024
    HazelLite.Frame.code3427 HazelLite.Frame.data3427 HazelLite.Frame.done3427

theorem row3798 : ∀ u v : ℕ, 0 < u → 0 < v → 156969193052553063049954880255*v^2+1 ≤ 2^48128 →
    2360076660828498573*u^2+2 ≠ 156969193052553063049954880255*v^2 :=
  Hazel.sound 2360076660828498573 156969193052553063049954880255 608653702028019698107351 48128 1024
    HazelLite.Frame.code3798 HazelLite.Frame.data3798 HazelLite.Frame.done3798

theorem row6679 : ∀ u v : ℕ, 0 < u → 0 < v → 954680627640469482935*v^2+1 ≤ 2^24064 →
    37951597826309277*u^2+2 ≠ 954680627640469482935*v^2 :=
  Hazel.sound 37951597826309277 954680627640469482935 6019273646610495967 24064 1024
    HazelLite.Frame.code6679 HazelLite.Frame.data6679 HazelLite.Frame.done6679

theorem row6676 : ∀ u v : ℕ, 0 < u → 0 < v → 9177065454787548123995735*v^2+1 ≤ 2^24064 →
    37951597826309277*u^2+2 ≠ 9177065454787548123995735*v^2 :=
  Hazel.sound 37951597826309277 9177065454787548123995735 590156163541323245195 24064 1024
    HazelLite.Frame.code6676 HazelLite.Frame.data6676 HazelLite.Frame.done6676

theorem row1699 : ∀ u v : ℕ, 0 < u → 0 < v → 1389451340493112309772975*v^2+1 ≤ 2^48128 →
    1686647389597677*u^2+2 ≠ 1389451340493112309772975*v^2 :=
  Hazel.sound 1686647389597677 1389451340493112309772975 48409859289360684513 48128 1024
    HazelLite.Frame.code1699 HazelLite.Frame.data1699 HazelLite.Frame.done1699

end KiteBounds

namespace KiteFinal

private abbrev Entry := ℕ × ℕ × ℕ
private abbrev Code := JadeIndex.Row × ℕ × ℕ × ℕ

-- A bit per input row selects the proof to use. The three equalities below
-- verify the entire partition, including the coefficients and bounded metadata.
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
private def assigned : List (Bool × JadeIndex.Row) :=
  ([true,false,false,false,false,false,true,false,false,false,false,true,false,false,false,false,false,false,false,false,true,false,false,false,false,false,true,false,false,false,false,false,true,false,false,false,true,true,false,false,false,false,false,false,false,false,false,false,true,false,true,false,true,false,false,false,false,true,false,false,false,false,false,false,false,true,true,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,true,false,false,false,false,false,false,true,false,true,false,false,false,true,false,false,false,true,false,false,false,false,true,true,false,true,false,true,false,false,false] : List Bool).zip JadeIndex.rows

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
private def codes : List Code := [
  (((103,504067897603413,3795453934032117047279855),81288162813,19791594839846051005,40507084800,9885695413321728000),41984,10,41),
  (((105,504067897603413,6377156549000957063766221975),81288162813,19791594839846051005,40507084800,9885695413321728000),41984,10,41),
  (((92,504067897603413,1334101790526800829997950209975),81288162813,19791594839846051005,40507084800,9885695413321728000),41984,10,41),
  (((1058,504067897603413,2332331762802015305054812655),81288162813,20793700907686357385,40507084800,10392654152466432000),41984,10,41),
  (((1049,504067897603413,1472620931731954962002223841775),81288162813,20793700907686357385,40507084800,10392654152466432000),41984,10,41),
  (((912,8183855095317,5133197105048673362640575),82665202983,20447318628328281235,41261875200,10202544625287168000),167936,12,41),
  (((905,8183855095317,1284287188461696021568012775),82665202983,20447318628328281235,41261875200,10202544625287168000),167936,12,41),
  (((907,8183855095317,3060534307206141948614971175),82665202983,20447318628328281235,41261875200,10202544625287168000),167936,12,41),
  (((4681,8183855095317,38480453157237912388295),82665202983,22127920159423756405,41261875200,11052756677394432000),167936,12,41),
  (((4676,8183855095317,42175705184260882589147975),82665202983,22127920159423756405,41261875200,11052756677394432000),167936,12,41),
  (((4673,8183855095317,1504078878436750773241877975),82665202983,22127920159423756405,41261875200,11052756677394432000),167936,12,41),
  (((4678,8183855095317,1049953488129874436903506377575),82665202983,22127920159423756405,41261875200,11052756677394432000),167936,12,41),
  (((6768,8183855095317,44585267392764579114772775),82665202983,22751241854055411515,41261875200,11368549725319987200),167936,12,41),
  (((6765,8183855095317,176806930581597506005223135),82665202983,22751241854055411515,41261875200,11368549725319987200),167936,12,41),
  (((6767,8183855095317,3728980890487188128810396015),82665202983,22751241854055411515,41261875200,11368549725319987200),167936,12,41),
  (((6763,8183855095317,3789088397396058698929981175),82665202983,22751241854055411515,41261875200,11368549725319987200),167936,12,41),
  (((7090,1278910785575594853,596707853204440369922963615),85427696013,22015530252561346865,42699571200,10985770273289011200),167936,12,41),
  (((7930,1278910785575594853,62317190966840383974353135),85427696013,25728993186728321035,42699571200,12861389588240793600),167936,12,41),
  (((4849,28995068598341373,1773021390993717907174860455),103202559141,17724453994122709015,51577344000,8842205341915545600),41984,10,41),
  (((206,2225830568625297837,37225135936785928842628775),194139097089,8286957175518320585,96816384000,4136084057987481600),21504,9,42),
  (((205,2225830568625297837,244006329850281779218464455),194139097089,8286957175518320585,96816384000,4136084057987481600),21504,9,42),
  (((200,2225830568625297837,1719635243128732557303422847815),194139097089,8286957175518320585,96816384000,4136084057987481600),21504,9,42),
  (((1163,2225830568625297837,1898184135541393781006774555135),194139097089,8706549943898995045,96816384000,4348190932756070400),21504,9,42),
  (((4787,2225830568625297837,315436218115704855889660655),194139097089,9422156788603022035,96816384000,4710540177152409600),21504,9,42),
  (((213,2830402022303513637,7925170984383796352029535),218922811611,7348811080176623915,109444608000,3658843589758156800),43008,10,42),
  (((1176,2830402022303513637,8748037640028837216653015),218922811611,7720902780438731455,109444608000,3846476594361139200),43008,10,42),
  (((4799,2830402022303513637,10245168495293671058196935),218922811611,8355497529515887465,109444608000,4167016310557900800),43008,10,42),
  (((6910,2830402022303513637,17137956863882803919516975),218922811611,8590863657107884295,109444608000,4286073919430983680),43008,10,42),
  (((3125,2830402022303513637,12953800546659046080284135),218922811611,9395315431618215385,109444608000,4690825115074560000),43008,10,42),
  (((6116,2830402022303513637,15170701672302328126675415),218922811611,10167533138326561855,109444608000,5081727207997440000),43008,10,42),
  (((5131,1956024223887573,32077430989866500812932215),235127325867,7779653023422196345,117470545920,3882313332817920000),21504,9,42),
  (((6519,35524037265407397,120180881472737301693204845975),355606647501,5795039183195155465,177741527040,2894801126031360000),22016,9,43),
  (((8581,190885054729846293,313779883464895658866055),2118191403729,940905892778116265,1057635532800,470405182980096000),376832,13,46),
  (((5150,16599953313610173,663020452305767784264575),3477886719801,525954166694379115,1734949601280,262864965242880000),1048576,14,64),
  (((5148,16599953313610173,456522265519324924920313775),3477886719801,525954166694379115,1734949601280,262864965242880000),1048576,14,64),
  (((6399,461226539831149053,206291061882819071042484215),4264811227599,483199453879023035,2129960448000,241566162930892800),48128,10,47),
  (((3427,2360076660828498573,150932485467913450482853212695),4340059583457,473921804691844355,2167003238400,236910359347200000),48128,10,47),
  (((3798,2360076660828498573,156969193052553063049954880255),4340059583457,483306394883762065,2167003238400,241648566534144000),48128,10,47),
  (((6679,37951597826309277,954680627640469482935),4690594219047,439337610511030595,2342956492800,219605602664448000),24064,9,47),
  (((6676,37951597826309277,9177065454787548123995735),4690594219047,439337610511030595,2342956492800,219605602664448000),24064,9,47),
  (((1699,1686647389597677,1389451340493112309772975),5065007175969,333717541978696645,2529511649280,166425848709120000),48128,10,47)]

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
private def ordinary : List Entry :=
  (assigned.filter (fun w => !w.1)).map (fun w => w.2.1)

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
private theorem complete : assigned.map Prod.snd = JadeIndex.rows := by
  decide +kernel

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
private theorem bounded :
    (assigned.filter Prod.fst).map Prod.snd = codes.map Prod.fst := by
  decide +kernel

-- Stable radix passes on the ID avoid quadratic membership tests. Only
-- preservation of membership is needed, as equality compares full triples.
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
private def low (d : ℕ) (e : Entry) : Bool := e.1 / d % 2 == 0

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
private def reorder : List ℕ → List Entry → List Entry
  | [], xs => xs
  | d :: ds, xs => reorder ds (xs.filter (low d) ++ xs.filter (fun e => !(low d e)))

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
private theorem retains (e : Entry) (ds : List ℕ) (xs : List Entry) :
    e ∈ reorder ds xs ↔ e ∈ xs := by
  induction ds generalizing xs with
  | nil => exact Iff.rfl
  | cons d ds ih =>
    simp only [reorder, ih, List.mem_append, List.mem_filter]
    cases low d e <;> simp

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
private def places : List ℕ := [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192]

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
private theorem aligned : reorder places ordinary = reorder places KiteDove.rows := by
  decide +kernel

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
private theorem covered (r : JadeIndex.Row) (mem : r ∈ JadeIndex.rows) :
    r.1 ∈ KiteDove.rows ∨ r ∈ codes.map Prod.fst := by
  rw [← complete] at mem
  obtain ⟨⟨flag,row⟩,hw,eq⟩ := List.mem_map.mp mem
  change row = r at eq
  subst row
  cases flag
  · left
    have h : r.1 ∈ ordinary :=
      List.mem_map.mpr ⟨(false,r),List.mem_filter.mpr ⟨hw,rfl⟩,rfl⟩
    apply (retains r.1 places KiteDove.rows).mp
    rw [← aligned]
    exact (retains r.1 places ordinary).mpr h
  · right
    rw [← bounded]
    exact List.mem_map.mpr ⟨(true,r),List.mem_filter.mpr ⟨hw,rfl⟩,rfl⟩

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
private def checkCap : Code → Bool
  | ((_,A,B,T,V),L,j,ell) =>
    decide (j ≤ 17 ∧ L = ell * 2^j ∧
      ((¬ 2^(j+3) ∣ T) ∧ 18*A ≤ 2^ell ∨
       (¬ 2^(j+2) ∣ V) ∧ 18*B ≤ 2^ell))

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
private theorem checked : codes.all checkCap = true := by decide +kernel

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
private def good : Code → Prop
  | (((_,a,b),_,_,_,_),L,_,_) =>
    ∀ u v : ℕ, 0 < u → 0 < v → b*v^2+1 ≤ 2^L → a*u^2+2 ≠ b*v^2

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
private def certified (cs : List Code) : Prop := ∀ c ∈ cs, good c

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
private theorem prepend {c : Code} {cs : List Code}
    (head : good c) (tail : certified cs) : certified (c :: cs) := by
  intro w h
  rcases List.mem_cons.mp h with rfl | mem
  · exact head
  · exact tail w mem

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
private theorem proofs : certified codes := by
  unfold codes
  refine prepend ?_ ?_
  · exact KiteBounds.row103
  refine prepend ?_ ?_
  · exact KiteBounds.row105
  refine prepend ?_ ?_
  · exact KiteBounds.row92
  refine prepend ?_ ?_
  · exact KiteBounds.row1058
  refine prepend ?_ ?_
  · exact KiteBounds.row1049
  refine prepend ?_ ?_
  · exact KiteBounds.row912
  refine prepend ?_ ?_
  · exact KiteBounds.row905
  refine prepend ?_ ?_
  · exact KiteBounds.row907
  refine prepend ?_ ?_
  · exact KiteBounds.row4681
  refine prepend ?_ ?_
  · exact KiteBounds.row4676
  refine prepend ?_ ?_
  · exact KiteBounds.row4673
  refine prepend ?_ ?_
  · exact KiteBounds.row4678
  refine prepend ?_ ?_
  · exact KiteBounds.row6768
  refine prepend ?_ ?_
  · exact KiteBounds.row6765
  refine prepend ?_ ?_
  · exact KiteBounds.row6767
  refine prepend ?_ ?_
  · exact KiteBounds.row6763
  refine prepend ?_ ?_
  · exact KiteBounds.row7090
  refine prepend ?_ ?_
  · exact KiteBounds.row7930
  refine prepend ?_ ?_
  · exact KiteBounds.row4849
  refine prepend ?_ ?_
  · exact KiteBounds.row206
  refine prepend ?_ ?_
  · exact KiteBounds.row205
  refine prepend ?_ ?_
  · exact KiteBounds.row200
  refine prepend ?_ ?_
  · exact KiteBounds.row1163
  refine prepend ?_ ?_
  · exact KiteBounds.row4787
  refine prepend ?_ ?_
  · exact KiteBounds.row213
  refine prepend ?_ ?_
  · exact KiteBounds.row1176
  refine prepend ?_ ?_
  · exact KiteBounds.row4799
  refine prepend ?_ ?_
  · exact KiteBounds.row6910
  refine prepend ?_ ?_
  · exact KiteBounds.row3125
  refine prepend ?_ ?_
  · exact KiteBounds.row6116
  refine prepend ?_ ?_
  · exact KiteBounds.row5131
  refine prepend ?_ ?_
  · exact KiteBounds.row6519
  refine prepend ?_ ?_
  · exact KiteBounds.row8581
  refine prepend ?_ ?_
  · exact KiteBounds.row5150
  refine prepend ?_ ?_
  · exact KiteBounds.row5148
  refine prepend ?_ ?_
  · exact KiteBounds.row6399
  refine prepend ?_ ?_
  · exact KiteBounds.row3427
  refine prepend ?_ ?_
  · exact KiteBounds.row3798
  refine prepend ?_ ?_
  · exact KiteBounds.row6679
  refine prepend ?_ ?_
  · exact KiteBounds.row6676
  refine prepend ?_ ?_
  · exact KiteBounds.row1699
  intro c h
  simp at h

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 32768 in
theorem proven : JadeIndex.ProvenRows := by
  intro i a b A B T V u v mem up vp cap
  rcases covered _ mem with ordinaryRow | boundedRow
  · exact KiteDove.cover i a b ordinaryRow u v up vp
  obtain ⟨⟨rule,L,j,ell⟩,hc,eq⟩ := List.mem_map.mp boundedRow
  change rule = ((i,a,b),A,B,T,V) at eq
  subst rule
  have exclusion := proofs _ hc
  change ∀ x y : ℕ, 0 < x → 0 < y → b*y^2+1 ≤ 2^L → a*x^2+2 ≠ b*y^2 at exclusion
  refine exclusion u v up vp ?_
  have ok := List.all_eq_true.mp checked _ hc
  change decide (j ≤ 17 ∧ L = ell * 2^j ∧
    ((¬ 2^(j+3) ∣ T) ∧ 18*A ≤ 2^ell ∨
     (¬ 2^(j+2) ∣ V) ∧ 18*B ≤ 2^ell)) = true at ok
  obtain ⟨hj,hL,side⟩ := of_decide_eq_true ok
  rw [hL,pow_mul]
  rcases side with ⟨active,small⟩ | ⟨active,small⟩
  · exact (cap.2.1 j hj active).trans (Nat.pow_le_pow_left small (2^j))
  · exact (cap.2.2 j hj active).trans (Nat.pow_le_pow_left small (2^j))

end KiteFinal

theorem OMA.solution : OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R2.H2 := by
  exact JadeIndex.solve (KiteFinal.proven)
