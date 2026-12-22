import OMAStatements.S_oeis_a385678
import Mathlib

-- Credit: @Qwert-ly
-- Reduction target: https://lefttosolve.com/p/oeis-a385678

namespace OMA.R_oeis_a385678_R1

open OMA.S_oeis_a385678 Polynomial

def H1 : Prop :=
  ∀ n : ℕ, 16 < n → (n - 1).Prime →
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ≤ n ^ 2 - 2 * n + 4 ∧
      ¬ (p ∣ Nat.totient n) ∧
      (∀ a : ZMod p, (totientPoly n p).eval a ≠ 0) ∧
      totientPoly n p ∣ (X : (ZMod p)[X]) ^ (p ^ (n - 1)) - X

def H2 : Prop :=
  ∀ n : ℕ, 16 < n → ¬ (n - 1).Prime →
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ≤ n ^ 2 - 2 * n + 4 ∧
      ¬ (p ∣ Nat.totient n) ∧
      (totientPoly n p ∣ (X : (ZMod p)[X]) ^ (p ^ (n - 1)) - X) ∧
      ∀ q : ℕ, q.Prime → q ∣ n - 1 →
        IsCoprime ((X : (ZMod p)[X]) ^ (p ^ ((n - 1) / q)) - X) (totientPoly n p)

section Helpers

private lemma step (m p : ℕ) :
    totientPoly (m+1) p = C (Nat.totient (m+1) : ZMod p) + X * totientPoly m p := by
  have s : Finset.Icc 1 (m+1) = insert (m+1) (Finset.Icc 1 m) := by
    ext k
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  unfold totientPoly
  rw [s, Finset.sum_insert (by simp), Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have := (Finset.mem_Icc.mp hk).2
  rw [show m+1-k = m-k+1 by omega, pow_succ]
  ring

private lemma emptyPoly (p : ℕ) : totientPoly 0 p = 0 := by
  unfold totientPoly
  rw [Finset.Icc_eq_empty_of_lt (by decide : (0 : ℕ) < 1),Finset.sum_empty]

private lemma constantTerm (n p : ℕ) :
    (totientPoly n p).coeff 0 = (Nat.totient n : ZMod p) := by
  cases n with
  | zero => simp [emptyPoly]
  | succ n => simp [step]

private lemma parity (n : ℕ) (hn : 2 ≤ n) :
    totientPoly n 2 = X ^ (n-2) * (X+1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h : Nat.totient 2 = 1 := by decide
    change totientPoly (1+1) 2 = _
    rw [step 1]
    change C (Nat.totient 2 : ZMod 2) + X * totientPoly (0+1) 2 = _
    rw [step 0]
    change C (Nat.totient 2 : ZMod 2) + X * (C (Nat.totient 1 : ZMod 2) + X * totientPoly 0 2) = _
    simp [h, emptyPoly, add_comm]
  | succ n hn ih =>
    have he : 2 ∣ Nat.totient (n+1) := even_iff_two_dvd.mp (Nat.totient_even (by omega))
    rw [step, (ZMod.natCast_eq_zero_iff _ _).mpr he, map_zero, zero_add, ih,
      show n+1-2 = n-2+1 by omega, pow_succ', mul_assoc]

variable {p d : ℕ} [Fact p.Prime] {f : (ZMod p)[X]}

private lemma shape (n p : ℕ) [Fact p.Prime] (hn : 1 ≤ n) :
    (totientPoly n p).Monic ∧ (totientPoly n p).natDegree = n-1 := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h : totientPoly 1 p = 1 := by
      change totientPoly (0+1) p = 1
      rw [step 0,emptyPoly]
      simp
    rw [h]
    exact ⟨monic_one,by simp⟩
  | succ n hn ih =>
    have hm := (monic_X (R := ZMod p)).mul ih.1
    have e := (monic_X (R := ZMod p)).natDegree_mul ih.1
    rw [natDegree_X, ih.2] at e
    have lt : (C (Nat.totient (n+1) : ZMod p)).natDegree <
        (X * totientPoly n p).natDegree := by rw [natDegree_C]; omega
    rw [step]
    constructor
    · rw [Monic, leadingCoeff, natDegree_add_eq_right_of_natDegree_lt lt, coeff_add, coeff_C,
        if_neg (by omega), zero_add]
      exact hm
    · rw [natDegree_add_eq_right_of_natDegree_lt lt]
      omega

private lemma noRoot (hi : Irreducible f) (hd : 1 < f.natDegree) (a : ZMod p) :
    f.eval a ≠ 0 := by
  intro ha
  obtain ⟨g,hg⟩ := dvd_iff_isRoot.mpr (show f.IsRoot a from ha)
  rcases hi.isUnit_or_isUnit hg with h | h
  · have := natDegree_eq_zero_of_isUnit h
    rw [natDegree_X_sub_C] at this
    omega
  · rw [hg, natDegree_mul (X_sub_C_ne_zero a) h.ne_zero, natDegree_X_sub_C,
      natDegree_eq_zero_of_isUnit h] at hd
    omega

private lemma necessary {n : ℕ} (hn : 3 ≤ n) (hi : Irreducible (totientPoly n p)) :
    ¬ p ∣ Nat.totient n := by
  have h := noRoot hi (by rw [(shape n p (by omega)).2]; omega) 0
  rw [← coeff_zero_eq_eval_zero, constantTerm] at h
  exact fun e => h ((ZMod.natCast_eq_zero_iff _ _).mpr e)

private lemma oddWitness {n : ℕ} (hn : 5 < n) (hi : Irreducible (totientPoly n p)) :
    3 ≤ p := by
  have hp := (Fact.out : p.Prime).two_le
  by_contra! h
  have he : p = 2 := by omega
  subst p
  rw [parity n (by omega)] at hi
  rcases hi.isUnit_or_isUnit rfl with u | u
  · have := natDegree_eq_zero_of_isUnit u
    rw [natDegree_X_pow] at this
    omega
  · have := natDegree_eq_zero_of_isUnit u
    rw [show (X + 1 : (ZMod 2)[X]) = X + C 1 by simp, natDegree_X_add_C] at this
    omega

private lemma peel {R : Type*} [CommRing R] [IsDomain R] (F : R[X])
    (hf : F.Monic) (hn : 0 < F.natDegree) :
    ∃ P Q : R[X], P.Monic ∧ Q.Monic ∧ P*Q = F ∧ Irreducible P ∧ 0 < P.natDegree := by
  by_cases hi : Irreducible F
  · exact ⟨F,1,hf,monic_one,mul_one _,hi,hn⟩
  rw [hf.irreducible_iff_natDegree] at hi
  have ne : F ≠ 1 := by intro h; simp [h] at hn
  have bad := (not_and.mp hi) ne
  push Not at bad
  obtain ⟨a,b,ha,hb,e,na,nb⟩ := bad
  have ed := ha.natDegree_mul hb
  rw [e] at ed
  have lt : a.natDegree < F.natDegree := by omega
  obtain ⟨P,Q,hP,hQ,hE,hI,hD⟩ := peel a ha (by omega)
  exact ⟨P,Q*b,hP,hQ.mul hb,by rw [← mul_assoc,hE,e],hI,hD⟩
termination_by F.natDegree
decreasing_by all_goals exact lt


private lemma smallFactor (hm : f.Monic) (hd : f.natDegree = d) (h : 0 < d)
    (bad : ¬ Irreducible f) :
    ∃ P : (ZMod p)[X], P.Monic ∧ Irreducible P ∧ P ∣ f ∧
      0 < P.natDegree ∧ P.natDegree ≤ d/2 := by
  rw [hm.irreducible_iff_natDegree] at bad
  have ne : f ≠ 1 := by intro he; simp [he] at hd; omega
  have fail := (not_and.mp bad) ne
  push Not at fail
  obtain ⟨a,b,ha,hb,e,na,nb⟩ := fail
  have ds := ha.natDegree_mul hb
  rw [e, hd] at ds
  have pick (g : (ZMod p)[X]) (mg : g.Monic) (dg : g ∣ f)
      (pg : 0 < g.natDegree) (lg : g.natDegree ≤ d/2) :
      ∃ P : (ZMod p)[X], P.Monic ∧ Irreducible P ∧ P ∣ f ∧
        0 < P.natDegree ∧ P.natDegree ≤ d/2 := by
    obtain ⟨P,Q,mP,mQ,eq,irr,pos⟩ := peel g mg pg
    have ht := mP.natDegree_mul mQ
    rw [eq] at ht
    exact ⟨P,mP,irr,dvd_trans ⟨Q,eq.symm⟩ dg,pos,by omega⟩
  by_cases l : a.natDegree ≤ d/2
  · exact pick a ha ⟨b,e.symm⟩ (by omega) l
  · exact pick b hb ⟨a,by rw [mul_comm,e]⟩ (by omega) (by omega)

private lemma kernelDvd (P g : (ZMod p)[X]) :
    AdjoinRoot.mk P g = 0 ↔ P ∣ g := by
  change Ideal.Quotient.mk (Ideal.span {P}) g = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

private lemma factor_period {P : (ZMod p)[X]} (hP : Irreducible P) (m : ℕ) :
    P ∣ (X : (ZMod p)[X]) ^ (p ^ m) - X ↔ P.natDegree ∣ m := by
  classical
  let : Fact (Irreducible P) := ⟨hP⟩
  let φ := AdjoinRoot.mk P
  let α := φ X
  let pb := AdjoinRoot.powerBasis hP.ne_zero
  let equiv := pb.basis.equivFun.toEquiv
  let : Fintype (AdjoinRoot P) := Fintype.ofEquiv _ equiv.symm
  have card : Fintype.card (AdjoinRoot P) = p ^ P.natDegree := by
    rw [Fintype.card_congr equiv,Fintype.card_fun,Fintype.card_fin,ZMod.card]
    rfl
  have hp := (Fact.out : p.Prime).one_lt
  have fix (k : ℕ) : α ^ (p ^ (P.natDegree * k)) = α := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,pow_add,pow_mul,ih,← card]
      exact FiniteField.pow_card _
  rw [← kernelDvd, map_sub, map_pow, sub_eq_zero]
  change α ^ (p ^ m) = α ↔ _
  refine ⟨fun eq => ?_,fun ⟨k,hk⟩ => by rw [hk]; exact fix k⟩
  let r := m % P.natDegree
  have hr : α ^ (p ^ r) = α := by
    have decomp : m = P.natDegree * (m / P.natDegree) + r := by
      rw [add_comm]; exact (Nat.mod_add_div _ _).symm
    rw [decomp,pow_add,pow_mul,fix] at eq
    exact eq
  apply Nat.dvd_of_mod_eq_zero
  change r = 0
  by_contra nz
  have pos : 0 < P.natDegree := by
    by_contra! z
    have ec := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero z)
    have hn : P.coeff 0 ≠ 0 := by intro t; apply hP.ne_zero; rw [ec,t,map_zero]
    apply hP.not_isUnit
    rw [ec]
    exact (isUnit_iff_ne_zero.mpr hn).map (C : ZMod p →+* (ZMod p)[X])
  let ι := algebraMap (ZMod p) (AdjoinRoot P)
  have inj : Function.Injective ι := ι.injective
  let : CharP (AdjoinRoot P) p := ⟨fun n => by
    rw [← map_natCast ι, ← map_zero ι, inj.eq_iff,
      ZMod.natCast_eq_zero_iff]⟩
  have big : 1 < p ^ r := one_lt_pow₀ hp nz
  have allfix (z : AdjoinRoot P) : z ^ (p ^ r) = z := by
    obtain ⟨g,rfl⟩ := AdjoinRoot.mk_surjective z
    induction g using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, add_pow_char_pow, ha,hb]
    | monomial k a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, mul_pow]
      change (φ (C a)) ^ (p ^ r) * (α ^ k) ^ (p ^ r) = φ (C a) * α ^ k
      rw [pow_right_comm α k (p ^ r), hr]
      have hc : φ (C a) = (a.val : AdjoinRoot P) := by
        rw [← map_natCast φ, ← map_natCast (C : ZMod p →+* (ZMod p)[X]),
          ZMod.natCast_zmod_val]
      have castfix (n : ℕ) : (n : AdjoinRoot P) ^ (p ^ r) = n := by
        induction n with
        | zero => rw [Nat.cast_zero, zero_pow (by omega)]
        | succ n ih => rw [Nat.cast_succ,add_pow_char_pow,ih,one_pow]
      rw [hc,castfix]
  let B : (AdjoinRoot P)[X] := X ^ (p ^ r) - X
  have deg : B.natDegree = p ^ r := by
    unfold B
    have lt : (X : (AdjoinRoot P)[X]).natDegree < (X ^ (p ^ r) : (AdjoinRoot P)[X]).natDegree := by
      rw [natDegree_X,natDegree_X_pow]
      exact big
    rw [natDegree_sub_eq_left_of_natDegree_lt lt,
      natDegree_X_pow]
  have bn : B ≠ 0 := by intro t; rw [t,natDegree_zero] at deg; omega
  have sub : Finset.univ ⊆ B.roots.toFinset := by
    intro z _
    rw [Multiset.mem_toFinset, mem_roots bn]
    simp [IsRoot,B,allfix]
  have le := (Finset.card_le_card sub).trans
    (B.roots.toFinset_card_le.trans (card_roots' B))
  rw [Finset.card_univ,card,deg] at le
  exact (Nat.pow_lt_pow_right hp (Nat.mod_lt m pos)).not_ge le


private lemma coprimeOf {g : (ZMod p)[X]} (hi : Irreducible f) (hn : ¬ f ∣ g) :
    IsCoprime g f := by
  let t := EuclideanDomain.gcd g f
  obtain ⟨a,ha⟩ : t ∣ f := EuclideanDomain.gcd_dvd_right g f
  have u : IsUnit t := by
    rcases hi.isUnit_or_isUnit ha with h | h
    · exact h
    · apply False.elim
      apply hn
      obtain ⟨b,hb⟩ : t ∣ g := EuclideanDomain.gcd_dvd_left g f
      obtain ⟨c,hc⟩ := isUnit_iff_exists_inv.mp h
      exact ⟨c*b,by rw [hb,ha,mul_assoc t a,← mul_assoc a c,hc,one_mul]⟩
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp u
  refine ⟨EuclideanDomain.gcdA g f * v, EuclideanDomain.gcdB g f * v, ?_⟩
  unfold t at hv
  rw [EuclideanDomain.gcd_eq_gcd_ab] at hv
  linear_combination hv

private lemma rabin_iff (hm : f.Monic) (hd : f.natDegree = d) (h : 0 < d) :
    Irreducible f ↔
      (f ∣ (X : (ZMod p)[X]) ^ (p ^ d) - X) ∧
      ∀ q : ℕ, q.Prime → q ∣ d →
        IsCoprime ((X : (ZMod p)[X]) ^ (p ^ (d / q)) - X) f := by
  constructor
  · intro hi
    refine ⟨(factor_period hi d).mpr (show f.natDegree ∣ d from ⟨1,by rw [mul_one,hd]⟩), ?_⟩
    intro q hq hqd
    apply coprimeOf hi
    rw [factor_period hi,hd]
    exact fun dv => (Nat.div_lt_self h hq.one_lt).not_ge
      (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd h hqd) hq.pos) dv)
  · rintro ⟨dv,co⟩
    by_contra bad
    obtain ⟨P,_,irr,pf,pos,le⟩ := smallFactor hm hd h bad
    obtain ⟨k,hk⟩ := (factor_period irr d).mp (dvd_trans pf dv)
    have nk : k ≠ 1 := by intro e; rw [e,mul_one] at hk; omega
    obtain ⟨q,hq,t,ht⟩ := Nat.exists_prime_and_dvd nk
    have eq : d = P.natDegree * t * q := by rw [hk,ht]; ring
    have cq := co q hq ⟨P.natDegree*t,by rw [mul_comm q,← eq]⟩
    have pd : P.natDegree ∣ d/q := ⟨t,by rw [eq,Nat.mul_div_cancel _ hq.pos]⟩
    obtain ⟨a,b,ab⟩ := cq
    apply irr.not_isUnit
    apply isUnit_of_dvd_one
    rw [← ab]
    exact dvd_add (dvd_mul_of_dvd_right ((factor_period irr _).mpr pd) a)
      (dvd_mul_of_dvd_right pf b)

private lemma primeDegree_iff (hm : f.Monic) (hd : f.natDegree = d) (h : d.Prime) :
    Irreducible f ↔ (∀ a : ZMod p, f.eval a ≠ 0) ∧
      f ∣ (X : (ZMod p)[X]) ^ (p ^ d) - X := by
  constructor
  · intro hi
    exact ⟨noRoot hi (by rw [hd]; exact h.one_lt), ((rabin_iff hm hd h.pos).mp hi).1⟩
  · rintro ⟨nr,dv⟩
    by_contra bad
    obtain ⟨P,mp,irr,pf,pos,le⟩ := smallFactor hm hd h.pos bad
    have one : P.natDegree = 1 :=
      ((Nat.dvd_prime h).mp ((factor_period irr d).mp (dvd_trans pf dv))).resolve_right
        (by omega)
    have eq : P = X - C (-P.coeff 0) := by
      rw [map_neg,sub_neg_eq_add]
      ext k
      match k with
      | 0 => simp
      | 1 =>
        have top := mp.coeff_natDegree
        rw [one] at top
        simp [top]
      | k+2 => rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < k+2)]
               simp [coeff_X]
    rw [eq] at pf
    exact nr _ (dvd_iff_isRoot.mp pf)

-- Low coefficients first. The checker uses only natural arithmetic.
private def plus : List ℕ → List ℕ → List ℕ
  | [], b => b
  | a, [] => a
  | a::s, b::t => (a+b)::plus s t

private def times (b : List ℕ) : List ℕ → List ℕ
  | [] => []
  | a::s => plus (b.map (a * ·)) (0::times b s)

private def zeros (p : ℕ) : List ℕ → Bool
  | [] => true
  | a::s => a % p == 0 && zeros p s

private def check (p : ℕ) : List ℕ → List ℕ → Bool
  | [], t => zeros p t
  | a::s, [] => a % p == 0 && check p s []
  | a::s, b::t => a % p == b % p && check p s t


private def raw : ℕ → List ℕ
  | 0 => []
  | n+1 => Nat.totient (n+1) :: raw n

variable {K : Type} [Field K]

private def ev (x : K) : List ℕ → K
  | [] => 0
  | a::s => (a : K) + x * ev x s

private lemma evPlus (x : K) (s t : List ℕ) :
    ev x (plus s t) = ev x s + ev x t := by
  induction s generalizing t with
  | nil => simp [plus,ev]
  | cons a s ih =>
    cases t with
    | nil => simp [plus,ev]
    | cons b t => simp only [plus,ev,ih,Nat.cast_add]; ring

private lemma evTimes (x : K) (s t : List ℕ) :
    ev x (times s t) = ev x s * ev x t := by
  have scale (a : ℕ) (u : List ℕ) : ev x (u.map (a * ·)) = (a : K) * ev x u := by
    induction u with
    | nil => simp [ev]
    | cons b u ih => simp only [List.map_cons,ev,ih,Nat.cast_mul]; ring
  induction t with
  | nil => simp [times,ev]
  | cons a t ih =>
    rw [times,evPlus,scale,ev,ih,ev,Nat.cast_zero]
    ring

private lemma checked {p : ℕ} (x : K) (hp : (p : K) = 0) (s t : List ℕ)
    (h : check p s t = true) : ev x s = ev x t := by
  have red (a : ℕ) : ((a % p : ℕ) : K) = (a : K) := by
    have e := congrArg (fun i : ℕ => (i : K)) (Nat.mod_add_div a p)
    simpa [hp] using e
  induction s generalizing t with
  | nil =>
    rw [check] at h
    induction t with
    | nil => rfl
    | cons b t ih =>
      rw [zeros,Bool.and_eq_true,beq_iff_eq] at h
      have z := red b
      rw [h.1,Nat.cast_zero] at z
      simp [ev,z.symm,show ev x t = 0 from (ih h.2).symm]
  | cons a s ih =>
    cases t with
    | nil =>
      rw [check,Bool.and_eq_true,beq_iff_eq] at h
      have z := red a
      rw [h.1,Nat.cast_zero] at z
      simp [ev,z.symm,show ev x s = 0 from ih [] h.2]
    | cons b t =>
      rw [check,Bool.and_eq_true,beq_iff_eq] at h
      rw [ev,ev,ih t h.2,← red a,h.1,red]

private lemma productStep {p : ℕ} {x : K} (hp : (p : K) = 0) {f : List ℕ}
    (hf : ev x f = 0) (a b r q : List ℕ)
    (h : check p (times a b) (plus r (times f q)) = true) :
    ev x r = ev x a * ev x b := by
  have e := checked x hp _ _ h
  rw [evTimes,evPlus,evTimes,hf,zero_mul,add_zero] at e
  exact e.symm

private lemma bezout {p : ℕ} {x : K} (hp : (p : K) = 0) {f : List ℕ}
    (hf : ev x f = 0) (r v u : List ℕ)
    (h : check p (plus (times r v) (times f u)) (plus [1] (times [0,1] v)) = true) :
    ev x r ≠ x := by
  have e := checked x hp _ _ h
  intro eq
  simp only [evPlus,evTimes,hf,eq,ev,Nat.cast_one,Nat.cast_zero,mul_zero,add_zero,
    zero_add,mul_one,zero_mul] at e
  exact one_ne_zero (add_right_cancel (e.symm.trans (zero_add _).symm))


private lemma rawEval {p : ℕ} (φ : (ZMod p)[X] →+* K) (n : ℕ) :
    φ (totientPoly n p) = ev (φ X) (raw n) := by
  induction n with
  | zero => simp [emptyPoly,raw,ev]
  | succ n ih =>
    rw [step,map_add,map_mul,ih,raw,ev]
    simp

private def steps (p : ℕ) (f b target : List ℕ) :
    List ℕ → ℕ → List (Bool × List ℕ × List ℕ) → Bool
  | a, e, [] => (a == target) && (e == p)
  | a, e, (flag,r,q)::s =>
    check p (times a (if flag then b else a)) (plus r (times f q)) &&
      steps p f b target r (if flag then e+1 else e+e) s

private lemma stepsSound {p : ℕ} {x : K} (hp : (p : K) = 0)
    {f : List ℕ} (hf : ev x f = 0) (b target a : List ℕ) (e : ℕ)
    (s : List (Bool × List ℕ × List ℕ)) (ha : ev x a = ev x b ^ e)
    (ok : steps p f b target a e s = true) : ev x target = ev x b ^ p := by
  induction s generalizing a e with
  | nil =>
    rw [steps,Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at ok
    rw [← ok.1,← ok.2,ha]
  | cons t s ih =>
    obtain ⟨flag,r,q⟩ := t
    rw [steps,Bool.and_eq_true] at ok
    refine ih _ _ ?_ ok.2
    rw [productStep hp hf _ _ _ _ ok.1]
    cases flag <;> simp [ha,pow_succ,pow_add]

private def row (p : ℕ) (f b a : List ℕ) (s : List (Bool × List ℕ × List ℕ))
    (v u : List ℕ) : Bool :=
  steps p f b a b 1 s &&
    check p (plus (times a v) (times f u)) (plus [1] (times [0,1] v))

private def Valid (p : ℕ) (f b a : List ℕ) : Prop :=
  ∀ (E : Type) [Field E] (x : E), (p : E) = 0 → ev x f = 0 →
    ev x a = ev x b ^ p ∧ ev x a ≠ x

private lemma rowSound {p : ℕ} {f b a : List ℕ}
    (s : List (Bool × List ℕ × List ℕ)) (v u : List ℕ)
    (ok : row p f b a s v u = true) : Valid p f b a := by
  intro E inst x hp hf
  rw [row,Bool.and_eq_true] at ok
  exact ⟨stepsSound hp hf b a b 1 s (by simp) ok.1,bezout hp hf a v u ok.2⟩

private def Cert (n p : ℕ) : Prop :=
  ∀ (E : Type) [Field E] (x : E), (p : E) = 0 → ev x (raw n) = 0 →
    ∀ j : ℕ, 1 ≤ j → j ≤ (n-1)/2 → x^(p^j) ≠ x

private lemma reject {n : ℕ} (hn : 5 < n) (cert : Cert n p) :
    Irreducible (totientPoly n p) := by
  classical
  obtain ⟨hm,hd⟩ := shape n p (by omega)
  by_contra bad
  obtain ⟨P,_,irr,pf,pos,le⟩ := smallFactor hm hd (by omega) bad
  let : Fact (Irreducible P) := ⟨irr⟩
  let φ := AdjoinRoot.mk P
  have hz : ev (φ X) (raw n) = 0 := by
    rw [← rawEval φ]
    exact (kernelDvd P _).mpr pf
  have hp : (p : AdjoinRoot P) = 0 := by
    have hv : (p : (ZMod p)[X]) = 0 := CharP.cast_eq_zero _ p
    rw [← map_natCast φ,hv,map_zero]
  apply cert (AdjoinRoot P) (φ X) hp hz P.natDegree pos le
  have eq := (kernelDvd P _).mpr ((factor_period irr P.natDegree).mpr (dvd_refl _))
  rw [map_sub,map_pow,sub_eq_zero] at eq
  exact eq

private lemma advance {p i : ℕ} {x : K} {b a : List ℕ}
    (prev : ev x b = x ^ (p ^ i)) (v : ev x a = ev x b ^ p ∧ ev x a ≠ x) :
    ev x a = x ^ (p ^ (i+1)) ∧ x ^ (p ^ (i+1)) ≠ x := by
  have eq : ev x a = x ^ (p ^ (i+1)) := by rw [v.1,prev,pow_succ p i,pow_mul]
  exact ⟨eq,by rw [← eq]; exact v.2⟩

private lemma raw1 : raw 1 = [1] := by
  have phi : Nat.totient 1 = 1 := by decide
  change Nat.totient 1 :: raw 0 = _
  rw [phi,raw]

private lemma raw2 : raw 2 = [1,1] := by
  have phi : Nat.totient 2 = 1 := by decide
  change Nat.totient 2 :: raw 1 = _
  rw [phi,raw1]

private lemma raw3 : raw 3 = [2,1,1] := by
  have phi : Nat.totient 3 = 2 := by decide
  change Nat.totient 3 :: raw 2 = _
  rw [phi,raw2]

private lemma raw4 : raw 4 = [2,2,1,1] := by
  have phi : Nat.totient 4 = 2 := by decide
  change Nat.totient 4 :: raw 3 = _
  rw [phi,raw3]

private lemma raw5 : raw 5 = [4,2,2,1,1] := by
  have phi : Nat.totient 5 = 4 := by decide
  change Nat.totient 5 :: raw 4 = _
  rw [phi,raw4]

private lemma raw6 : raw 6 = [2,4,2,2,1,1] := by
  have phi : Nat.totient 6 = 2 := by decide
  change Nat.totient 6 :: raw 5 = _
  rw [phi,raw5]

private lemma raw7 : raw 7 = [6,2,4,2,2,1,1] := by
  have phi : Nat.totient 7 = 6 := by decide
  change Nat.totient 7 :: raw 6 = _
  rw [phi,raw6]

private lemma raw8 : raw 8 = [4,6,2,4,2,2,1,1] := by
  have phi : Nat.totient 8 = 4 := by decide
  change Nat.totient 8 :: raw 7 = _
  rw [phi,raw7]

private lemma raw9 : raw 9 = [6,4,6,2,4,2,2,1,1] := by
  have phi : Nat.totient 9 = 6 := by decide
  change Nat.totient 9 :: raw 8 = _
  rw [phi,raw8]

private lemma raw10 : raw 10 = [4,6,4,6,2,4,2,2,1,1] := by
  have phi : Nat.totient 10 = 4 := by decide
  change Nat.totient 10 :: raw 9 = _
  rw [phi,raw9]

private lemma raw11 : raw 11 = [10,4,6,4,6,2,4,2,2,1,1] := by
  have phi : Nat.totient 11 = 10 := by decide
  change Nat.totient 11 :: raw 10 = _
  rw [phi,raw10]

private lemma raw12 : raw 12 = [4,10,4,6,4,6,2,4,2,2,1,1] := by
  have phi : Nat.totient 12 = 4 := by decide
  change Nat.totient 12 :: raw 11 = _
  rw [phi,raw11]

private lemma raw13 : raw 13 = [12,4,10,4,6,4,6,2,4,2,2,1,1] := by
  have phi : Nat.totient 13 = 12 := by decide
  change Nat.totient 13 :: raw 12 = _
  rw [phi,raw12]

private lemma raw14 : raw 14 = [6,12,4,10,4,6,4,6,2,4,2,2,1,1] := by
  have phi : Nat.totient 14 = 6 := by decide
  change Nat.totient 14 :: raw 13 = _
  rw [phi,raw13]

private lemma raw15 : raw 15 = [8,6,12,4,10,4,6,4,6,2,4,2,2,1,1] := by
  have phi : Nat.totient 15 = 8 := by decide
  change Nat.totient 15 :: raw 14 = _
  rw [phi,raw14]

private lemma raw16 : raw 16 = [8,8,6,12,4,10,4,6,4,6,2,4,2,2,1,1] := by
  have phi : Nat.totient 16 = 8 := by decide
  change Nat.totient 16 :: raw 15 = _
  rw [phi,raw15]

private lemma row6_1 : Valid 7 [2,4,2,2,1,1] [0,1] [2,6,4,0,1] := by
  exact rowSound
    [(false,[0,0,1],[]),
     (true,[0,0,0,1],[]),
     (false,[2,2,5,0,6],[6,1]),
     (true,[2,6,4,0,1],[6])]
    [1,6,3,2,1] [3,3,6,6] (by decide)

private lemma row6_2 : Valid 7 [2,4,2,2,1,1] [2,6,4,0,1] [1,6,6,3] := by
  exact rowSound
    [(false,[1,4,2,5,6],[5,0,6,1]),
     (true,[2,5,2,0,6],[0,1,6,6]),
     (false,[0,1,2,0,6],[2,2,6,1]),
     (true,[1,6,6,3],[3,6,1,6])]
    [2,4,4,6,3] [3,1,5] (by decide)

private lemma cert6 : Cert 6 7 := by
  intro E inst x hp hf j lo hi
  rw [raw6] at hf
  have start : ev x [0,1] = x ^ (7 ^ (0 : ℕ)) := by simp [ev]
  have h1 := advance (p := 7) (i := 0) start (row6_1 E x hp hf)
  have h2 := advance (p := 7) (i := 1) h1.1 (row6_2 E x hp hf)
  norm_num at hi
  interval_cases j
  · exact h1.2
  · exact h2.2

private lemma row7_1 : Valid 31 [6,2,4,2,2,1,1] [0,1] [9,10,25,5,0,28] := by
  exact rowSound
    [(false,[0,0,1],[]),
     (true,[0,0,0,1],[]),
     (false,[25,29,27,29,29,30],[1]),
     (true,[6,27,2,29,0,30],[30]),
     (false,[1,3,23,28,27,10],[11,24,3,30,1]),
     (true,[2,12,25,3,8,17],[10]),
     (false,[7,19,2,28,11,14],[15,5,8,14,10]),
     (true,[9,10,25,5,0,28],[14])]
    [25,11,5,19,29,23] [4,17,3,18,7] (by decide)

private lemma row7_2 : Valid 31 [6,2,4,2,2,1,1] [9,10,25,5,0,28] [27,15,22,11,25,15] := by
  exact rowSound
    [(false,[9,16,28,26,20,6],[12,13,23,22,9]),
     (true,[10,28,1,0,2,12],[17,8,30,20,13]),
     (false,[12,0,19,29,25,9],[25,23,29,28,20]),
     (true,[28,17,15,9,19,7],[3,11,29,14,4]),
     (false,[10,25,9,28,8,18],[5,3,17,0,18]),
     (true,[23,14,5,3,12,10],[6,24,22,30,8]),
     (false,[18,28,26,21,13,13],[18,14,19,16,7]),
     (true,[27,15,22,11,25,15],[7,0,18,0,23])]
    [6,24,30,1,4,5] [30,23,28,14,18] (by decide)

private lemma row7_3 : Valid 31 [6,2,4,2,2,1,1] [27,15,22,11,25,15] [7,20,19,2,10,29] := by
  exact rowSound
    [(false,[16,12,27,30,12,12],[0,9,11,29,8]),
     (true,[15,9,29,28,5,11],[23,28,5,21,25]),
     (false,[29,6,6,21,8,4],[12,9,7,20,28]),
     (true,[23,15,12,20,15,21],[13,10,0,5,29]),
     (false,[8,11,1,16,7,13],[30,5,25,3,7]),
     (true,[21,8,19,23,16],[17,16,26,18,9]),
     (false,[5,18,18,5,26,9],[21,15,8]),
     (true,[7,20,19,2,10,29],[11,9,12,15,11])]
    [25,17,19,16,23,25] [2,14,30,25,19] (by decide)

private lemma cert7 : Cert 7 31 := by
  intro E inst x hp hf j lo hi
  rw [raw7] at hf
  have start : ev x [0,1] = x ^ (31 ^ (0 : ℕ)) := by simp [ev]
  have h1 := advance (p := 31) (i := 0) start (row7_1 E x hp hf)
  have h2 := advance (p := 31) (i := 1) h1.1 (row7_2 E x hp hf)
  have h3 := advance (p := 31) (i := 2) h2.1 (row7_3 E x hp hf)
  norm_num at hi
  interval_cases j
  · exact h1.2
  · exact h2.2
  · exact h3.2

private lemma row8_1 : Valid 13 [4,6,2,4,2,2,1,1] [0,1] [12,6,5,8,7,12,12] := by
  exact rowSound
    [(false,[0,0,1],[]),
     (true,[0,0,0,1],[]),
     (false,[0,0,0,0,0,0,1],[]),
     (false,[1,12,9,1,6,9,10],[3,12,1,12,12,1]),
     (true,[12,6,5,8,7,12,12],[10])]
    [6,2,4,0,8,5] [5,5,7,8,5] (by decide)

private lemma row8_2 : Valid 13 [4,6,2,4,2,2,1,1] [12,6,5,8,7,12,12] [11,8,8,7,11,7,6] := by
  exact rowSound
    [(false,[12,3,7,2,5,8,10],[7,2,8,10,1,1]),
     (true,[9,11,1,6,5,2,7],[11,11,2,7,5,3]),
     (false,[2,6,3,3,6,12,6],[10,7,12,10,5,10]),
     (false,[3,7,12,2,5,1,8],[10,12,12,10,4,10]),
     (true,[11,8,8,7,11,7,6],[3,6,2,2,12,5])]
    [2,4,3,1,1,12,12] [11,8,12,6,7,6] (by decide)

private lemma row8_3 : Valid 13 [4,6,2,4,2,2,1,1] [11,8,8,7,11,7,6] [9,5,0,10,8,11,7] := by
  exact rowSound
    [(false,[0,4,5,1,12,1,6],[1,9,9,9,9,10]),
     (true,[3,3,8,4,12,11,3],[9,0,12,9,12,10]),
     (false,[11,12,3,0,11,11,1],[6,12,12,1,5,9]),
     (false,[0,10,5,10,3,10,11],[1,10,0,3,8,1]),
     (true,[9,5,0,10,8,11,7],[1,2,1,6,6,1])]
    [7,1,10,9,2,0,9] [4,1,12,11,3,2] (by decide)

private lemma cert8 : Cert 8 13 := by
  intro E inst x hp hf j lo hi
  rw [raw8] at hf
  have start : ev x [0,1] = x ^ (13 ^ (0 : ℕ)) := by simp [ev]
  have h1 := advance (p := 13) (i := 0) start (row8_1 E x hp hf)
  have h2 := advance (p := 13) (i := 1) h1.1 (row8_2 E x hp hf)
  have h3 := advance (p := 13) (i := 2) h2.1 (row8_3 E x hp hf)
  norm_num at hi
  interval_cases j
  · exact h1.2
  · exact h2.2
  · exact h3.2

private lemma row9_1 : Valid 67 [6,4,6,2,4,2,2,1,1] [0,1] [37,17,12,15,40,32,22,41] := by
  exact rowSound
    [(false,[0,0,1],[]),
     (false,[0,0,0,0,1],[]),
     (false,[61,63,61,65,63,65,65,66],[1]),
     (false,[25,45,47,53,53,43,2,62],[13,3,3,5,3,3,1]),
     (false,[16,9,0,42,51,38,13,37],[1,49,59,46,38,22,25]),
     (true,[46,2,55,60,28,44,31,43],[37]),
     (false,[37,42,25,60,42,32,46,5],[45,16,36,43,29,13,40]),
     (true,[37,17,12,15,40,32,22,41],[5])]
    [29,32,0,4,17,30,25,37] [0,38,10,51,57,13,24] (by decide)

private lemma row9_2 : Valid 67 [6,4,6,2,4,2,2,1,1] [37,17,12,15,40,32,22,41] [41,22,17,27,25,61,9,66] := by
  exact rowSound
    [(false,[31,59,59,26,59,14,14,28],[22,40,26,50,25,56,6]),
     (false,[18,37,53,65,15,39,51,41],[12,26,35,36,15,0,47]),
     (false,[6,35,60,3,27,53,40,37],[53,58,9,57,3,22,6]),
     (false,[47,61,60,2,42,42,18,62],[54,35,47,63,54,50,29]),
     (false,[5,31,52,54,48,28,44,29],[10,17,45,53,59,63,25]),
     (true,[29,5,51,22,19,14,4,18],[26,42,21,51,16,47,50]),
     (false,[64,29,2,3,29,41,11,52],[29,13,46,54,52,21,56]),
     (true,[41,22,17,27,25,61,9,66],[64,57,6,66,61,66,55])]
    [18,66,41,18,39,14,41,16] [0,22,15,3,29,15,16] (by decide)

private lemma row9_3 : Valid 67 [6,4,6,2,4,2,2,1,1] [41,22,17,27,25,61,9,66] [19,29,24,64,45,19,14,36] := by
  exact rowSound
    [(false,[37,19,11,66,48,48,19,59],[6,59,9,36,43,48,1]),
     (false,[63,58,55,35,63,11,5,37],[39,20,45,22,34,34,64]),
     (false,[37,6,16,30,40,65,8,45],[30,58,14,41,38,6,29]),
     (false,[25,31,33,7,20,32,63,51],[23,20,61,31,20,35,15]),
     (false,[39,64,35,29,53,21,52,59],[53,56,4,39,15,6,55]),
     (true,[56,41,28,27,16,24,27,28],[45,41,16,65,8,2,8]),
     (false,[46,55,57,35,54,47,9,63],[46,22,18,61,45,58,47]),
     (true,[19,29,24,64,45,19,14,36],[32,27,31,5,32,18,4])]
    [12,60,40,20,40,10,59,47] [18,10,12,28,50,49,50] (by decide)

private lemma row9_4 : Valid 67 [6,4,6,2,4,2,2,1,1] [19,29,24,64,45,19,14,36] [0,57,32,43,33,17,52,19] := by
  exact rowSound
    [(false,[61,50,2,15,25,0,54,38],[50,8,2,17,64,47,23]),
     (false,[57,3,44,57,9,24,44,32],[30,47,9,9,48,47,37]),
     (false,[21,66,53,58,61,19,50,1],[2,0,45,37,34,50,19]),
     (false,[41,3,29,57,29,27,64,46],[22,56,39,55,25,32,1]),
     (false,[21,38,39,57,26,40,6,13],[31,14,16,60,50,20,39]),
     (true,[52,52,58,0,29,10,30,62],[2,22,41,25,34,64,66]),
     (false,[63,28,61,9,2,37,16,7],[27,30,3,36,3,10,25]),
     (true,[0,57,32,43,33,17,52,19],[32,5,15,36,26,20,51])]
    [24,45,62,39,4,47,16,10] [56,29,2,10,57,36,11] (by decide)

private lemma cert9 : Cert 9 67 := by
  intro E inst x hp hf j lo hi
  rw [raw9] at hf
  have start : ev x [0,1] = x ^ (67 ^ (0 : ℕ)) := by simp [ev]
  have h1 := advance (p := 67) (i := 0) start (row9_1 E x hp hf)
  have h2 := advance (p := 67) (i := 1) h1.1 (row9_2 E x hp hf)
  have h3 := advance (p := 67) (i := 2) h2.1 (row9_3 E x hp hf)
  have h4 := advance (p := 67) (i := 3) h3.1 (row9_4 E x hp hf)
  norm_num at hi
  interval_cases j
  · exact h1.2
  · exact h2.2
  · exact h3.2
  · exact h4.2

private lemma row10_1 : Valid 7 [4,6,4,6,2,4,2,2,1,1] [0,1] [0,0,0,0,0,0,0,1] := by
  exact rowSound
    [(false,[0,0,1],[]),
     (true,[0,0,0,1],[]),
     (false,[0,0,0,0,0,0,1],[]),
     (true,[0,0,0,0,0,0,0,1],[])]
    [4,2,5,1,0,6,5,3,4] [2,5,5,5,2,1,3] (by decide)

private lemma row10_2 : Valid 7 [4,6,4,6,2,4,2,2,1,1] [0,0,0,0,0,0,0,1] [4,1,2,2,1,4,0,6,4] := by
  exact rowSound
    [(false,[2,0,4,5,6,4,0,3,4],[3,6,1,6,6,1]),
     (true,[3,6,3,1,3,1,3,0,1],[1,4,1,5,0,6,4]),
     (false,[2,0,0,3,3,4,5,4,2],[0,2,0,6,4,5,6,1]),
     (true,[4,1,2,2,1,4,0,6,4],[6,3,3,4,6,2,2])]
    [3,1,2,1,5,1,3,4,2] [6,4,2,2,5,0,1,6] (by decide)

private lemma row10_3 : Valid 7 [4,6,4,6,2,4,2,2,1,1] [4,1,2,2,1,4,0,6,4] [3,0,6,4,4,3,1,4] := by
  exact rowSound
    [(false,[3,2,3,1,1,6,2,2,3],[5,1,4,6,6,0,4,2]),
     (true,[0,1,3,4,4,3,5,3,5],[3,5,6,4,0,3,0,5]),
     (false,[3,2,6,5,2,2,2,6,5],[1,5,6,4,3,4,5,4]),
     (true,[3,0,6,4,4,3,1,4],[4,2,3,6,4,5,6,6])]
    [3,4,3,1,0,2,0,0,3] [5,6,3,1,6,2,2] (by decide)

private lemma row10_4 : Valid 7 [4,6,4,6,2,4,2,2,1,1] [3,0,6,4,4,3,1,4] [0,0,4,0,3,3,0,2] := by
  exact rowSound
    [(false,[1,6,6,5,4,5,0,2,3],[2,6,0,1,6,2]),
     (true,[4,5,6,5,4,1,6,2,6],[5,1,5,0,2,6,5]),
     (false,[0,5,3,4,6,0,4,6,2],[4,1,5,6,0,2,2,1]),
     (true,[0,0,4,0,3,3,0,2],[0,2,0,5,1,4,1])]
    [4,3,1,6,3,2,5,2] [2,5,3,4,1,3] (by decide)

private lemma cert10 : Cert 10 7 := by
  intro E inst x hp hf j lo hi
  rw [raw10] at hf
  have start : ev x [0,1] = x ^ (7 ^ (0 : ℕ)) := by simp [ev]
  have h1 := advance (p := 7) (i := 0) start (row10_1 E x hp hf)
  have h2 := advance (p := 7) (i := 1) h1.1 (row10_2 E x hp hf)
  have h3 := advance (p := 7) (i := 2) h2.1 (row10_3 E x hp hf)
  have h4 := advance (p := 7) (i := 3) h3.1 (row10_4 E x hp hf)
  norm_num at hi
  interval_cases j
  · exact h1.2
  · exact h2.2
  · exact h3.2
  · exact h4.2

private lemma row11_1 : Valid 67 [10,4,6,4,6,2,4,2,2,1,1] [0,1] [63,13,34,49,39,22,17,13,54,9] := by
  exact rowSound
    [(false,[0,0,1],[]),
     (false,[0,0,0,0,1],[]),
     (false,[0,0,0,0,0,0,0,0,1],[]),
     (false,[30,49,16,55,18,0,8,63,6,66],[64,3,66,1,66,66,1]),
     (false,[58,18,26,58,55,59,55,58,66,41],[44,20,11,45,52,39,55,54,1]),
     (true,[59,28,40,63,13,40,29,40,43,25],[41]),
     (false,[28,23,64,28,63,32,54,28,63,54],[17,60,14,5,19,52,2,51,22]),
     (true,[63,13,34,49,39,22,17,13,54,9],[54])]
    [26,15,63,27,38,20,39,3,47,41] [44,51,6,1,32,61,42,10,33] (by decide)

private lemma row11_2 : Valid 67 [10,4,6,4,6,2,4,2,2,1,1] [63,13,34,49,39,22,17,13,54,9] [34,21,13,5,21,64,20,58,40,47] := by
  exact rowSound
    [(false,[10,23,40,65,11,4,48,65,20,50],[14,42,61,21,40,14,20,20,14]),
     (false,[33,32,6,61,22,34,36,34,58,31],[0,16,12,59,53,62,55,36,21]),
     (false,[45,4,46,0,52,48,3,5,47,16],[24,27,5,38,35,12,44,22,23]),
     (false,[18,40,19,26,39,41,61,37,44,10],[60,8,6,3,22,31,6,42,55]),
     (false,[27,14,31,17,30,57,66,29,28,11],[23,53,63,37,46,15,21,43,33]),
     (true,[14,9,40,64,38,19,63,62,42,60],[28,4,35,32,19,48,33,10,32]),
     (false,[47,26,47,58,52,45,16,3,47,4],[35,22,32,58,63,47,28,33,49]),
     (true,[34,21,13,5,21,64,20,58,40,47],[18,28,51,37,0,43,66,0,36])]
    [41,34,15,61,2,9,21,53,21,1] [55,35,42,20,57,24,30,25,20] (by decide)

private lemma row11_3 : Valid 67 [10,4,6,4,6,2,4,2,2,1,1] [34,21,13,5,21,64,20,58,40,47] [26,60,24,33,0,30,63,32,46,9] := by
  exact rowSound
    [(false,[51,46,28,46,33,20,9,59,26,14],[10,27,66,24,31,61,11,10,65]),
     (false,[30,42,64,23,20,41,13,38,26,1],[36,62,29,65,63,58,64,63,62]),
     (false,[52,31,59,4,57,19,38,1,46,25],[58,18,10,61,35,60,29,51,1]),
     (false,[3,43,20,11,25,26,49,14,66,31],[49,64,43,43,21,27,45,0,22]),
     (false,[33,62,43,27,30,43,14,1,25,53],[11,42,62,21,24,15,37,49,23]),
     (true,[43,10,47,27,46,42,17,62,3,29],[61,47,18,9,6,25,10,0,12]),
     (false,[63,5,10,55,64,58,7,22,5,18],[58,2,56,26,15,28,44,3,37]),
     (true,[26,60,24,33,0,30,63,32,46,9],[24,60,32,57,32,8,8,42,42])]
    [40,42,23,62,29,3,46,22,21,63] [10,26,49,14,64,35,5,26,36] (by decide)

private lemma row11_4 : Valid 67 [10,4,6,4,6,2,4,2,2,1,1] [26,60,24,33,0,30,63,32,46,9] [43,52,57,58,56,1,21,34,42,14] := by
  exact rowSound
    [(false,[22,42,57,4,61,11,51,35,30,63],[52,19,45,7,64,36,41,10,14]),
     (false,[64,7,36,60,14,9,27,58,58,55],[42,40,34,34,21,55,40,12,16]),
     (false,[42,53,48,34,27,49,34,36,53,41],[57,28,47,33,42,16,4,5,10]),
     (false,[44,48,21,57,29,13,61,39,22,66],[38,50,63,55,22,54,2,52,6]),
     (false,[20,18,59,45,20,60,52,2,28,47],[4,17,45,19,57,27,47,22,1]),
     (true,[62,0,36,65,18,47,10,40,20,28],[19,52,19,65,63,18,40,48,21]),
     (false,[55,52,17,44,61,48,57,13,14,15],[64,63,26,31,34,55,66,1,47]),
     (true,[43,52,57,58,56,1,21,34,42,14],[65,32,22,14,63,46,22,11,1])]
    [34,3,51,2,47,2,45,5,16,13] [8,45,58,13,17,48,36,15,19] (by decide)

private lemma row11_5 : Valid 67 [10,4,6,4,6,2,4,2,2,1,1] [43,52,57,58,56,1,21,34,42,14] [9,4,60,7,0,55,38,40,42,58] := by
  exact rowSound
    [(false,[22,8,7,12,6,39,24,60,23,49],[42,41,55,22,46,16,4,42,62]),
     (false,[59,0,12,24,43,59,32,30,10,26],[9,45,26,34,7,56,12,54,56]),
     (false,[27,39,15,49,34,24,61,6,42,26],[64,4,13,24,59,23,62,45,6]),
     (false,[37,33,27,25,42,29,14,31,33,47],[29,55,57,37,20,25,20,34,6]),
     (false,[62,36,66,14,52,36,13,25,10,59],[57,57,24,54,15,7,32,22,65]),
     (true,[28,43,9,63,47,48,26,5,15,22],[36,23,49,23,49,52,2,50,22]),
     (false,[40,53,52,11,21,18,45,65,39,47],[61,57,30,57,14,3,38,42,15]),
     (true,[9,4,60,7,0,55,38,40,42,58],[17,20,33,62,8,0,30,53,55])]
    [29,44,48,28,6,33,48,25,7,2] [41,9,63,11,66,18,55,28,18] (by decide)

private lemma cert11 : Cert 11 67 := by
  intro E inst x hp hf j lo hi
  rw [raw11] at hf
  have start : ev x [0,1] = x ^ (67 ^ (0 : ℕ)) := by simp [ev]
  have h1 := advance (p := 67) (i := 0) start (row11_1 E x hp hf)
  have h2 := advance (p := 67) (i := 1) h1.1 (row11_2 E x hp hf)
  have h3 := advance (p := 67) (i := 2) h2.1 (row11_3 E x hp hf)
  have h4 := advance (p := 67) (i := 3) h3.1 (row11_4 E x hp hf)
  have h5 := advance (p := 67) (i := 4) h4.1 (row11_5 E x hp hf)
  norm_num at hi
  interval_cases j
  · exact h1.2
  · exact h2.2
  · exact h3.2
  · exact h4.2
  · exact h5.2

private lemma row12_1 : Valid 13 [4,10,4,6,4,6,2,4,2,2,1,1] [0,1] [4,1,10,0,6,4,4,0,4,0,1] := by
  exact rowSound
    [(false,[0,0,1],[]),
     (true,[0,0,0,1],[]),
     (false,[0,0,0,0,0,0,1],[]),
     (false,[4,6,7,2,11,2,9,2,11,0,12],[12,1]),
     (true,[4,1,10,0,6,4,4,0,4,0,1],[12])]
    [9,8,10,5,2,2,7,2,11,2,10] [1,9,9,7,3,4,7,0,8,3] (by decide)

private lemma row12_2 : Valid 13 [4,10,4,6,4,6,2,4,2,2,1,1] [4,1,10,0,6,4,4,0,4,0,1] [5,10,2,7,5,7,6,9,2,4,8] := by
  exact rowSound
    [(false,[6,5,5,0,8,5,11,0,10,7,9],[9,1,1,1,8,2,6,7,12,1]),
     (true,[0,2,8,1,11,5,12,8,6,12,6],[6,4,0,7,7,11,10,4,11,9]),
     (false,[12,4,12,7,4,5,9,1,6,0,6],[10,0,1,5,12,11,7,10,4,10]),
     (false,[1,6,9,10,1,3,3,12,3,4,9],[0,3,11,7,5,11,2,10,3,10]),
     (true,[5,10,2,7,5,7,6,9,2,4,8],[3,6,1,6,8,5,7,0,8,9])]
    [10,7,5,4,1,7,3,9,1,5,3] [4,1,12,7,12,7,1,3,11,2] (by decide)

private lemma row12_3 : Valid 13 [4,10,4,6,4,6,2,4,2,2,1,1] [5,10,2,7,5,7,6,9,2,4,8] [11,9,8,8,11,5,3,3,2,7,2] := by
  exact rowSound
    [(false,[7,0,5,4,7,10,8,4,5,3,2],[11,4,11,11,1,3,8,11,0,12]),
     (true,[12,8,2,1,3,6,3,9,0,9,10],[9,6,8,3,12,0,4,8,3,3]),
     (false,[8,2,0,1,7,0,4,4,4,8,11],[8,8,0,10,12,2,6,9,2,9]),
     (false,[3,1,4,7,6,11,4,2,6,4,4],[12,7,3,12,11,10,10,11,3,4]),
     (true,[11,9,8,8,11,5,3,3,2,7,2],[1,4,9,1,8,11,9,5,3,6])]
    [3,6,10,5,9,1,12,9,7,7,11] [5,4,11,10,8,1,1,2,9,4] (by decide)

private lemma row12_4 : Valid 13 [4,10,4,6,4,6,2,4,2,2,1,1] [11,9,8,8,11,5,3,3,2,7,2] [12,1,2,5,5,3,6,10,0,1,11] := by
  exact rowSound
    [(false,[1,7,4,1,12,3,5,8,7,3,11],[4,2,12,6,4,11,11,12,11,4]),
     (true,[12,0,5,10,6,4,8,5,1,12],[3,1,9,7,8,9,12,4,9,9]),
     (false,[7,0,6,7,12,11,9,0,4,2,1],[5,7,6,6,6,5,10,1]),
     (false,[2,12,2,9,2,12,11,9,0,1,10],[2,5,6,9,6,9,1,7,3,1]),
     (true,[12,1,2,5,5,3,6,10,0,1,11],[9,5,8,11,6,2,10,0,0,7])]
    [4,11,11,4,10,12,9,9,1,12,8] [11,11,11,7,10,5,12,10,0,3] (by decide)

private lemma row12_5 : Valid 13 [4,10,4,6,4,6,2,4,2,2,1,1] [12,1,2,5,5,3,6,10,0,1,11] [1,8,5,4,2,6,1,3,7,5,6] := by
  exact rowSound
    [(false,[7,12,9,11,4,10,11,3,12,3,2],[5,10,6,12,9,1,6,1,5,4]),
     (true,[10,5,10,7,12,7,2,10,9,11,10],[12,0,6,12,5,5,8,0,0,9]),
     (false,[4,9,4,2,4,11,1,7,3,7,1],[11,5,9,9,6,9,3,7,3,9]),
     (false,[11,7,4,3,0,11,8,2,3,11],[11,5,7,5,9,11,1,1,0,1]),
     (true,[1,8,5,4,2,6,1,3,7,5,6],[10,0,8,1,1,5,3,1,4])]
    [6,9,7,11,5,3,0,1,6,0,10] [2,5,6,0,5,8,4,4,10,5] (by decide)

private lemma cert12 : Cert 12 13 := by
  intro E inst x hp hf j lo hi
  rw [raw12] at hf
  have start : ev x [0,1] = x ^ (13 ^ (0 : ℕ)) := by simp [ev]
  have h1 := advance (p := 13) (i := 0) start (row12_1 E x hp hf)
  have h2 := advance (p := 13) (i := 1) h1.1 (row12_2 E x hp hf)
  have h3 := advance (p := 13) (i := 2) h2.1 (row12_3 E x hp hf)
  have h4 := advance (p := 13) (i := 3) h3.1 (row12_4 E x hp hf)
  have h5 := advance (p := 13) (i := 4) h4.1 (row12_5 E x hp hf)
  norm_num at hi
  interval_cases j
  · exact h1.2
  · exact h2.2
  · exact h3.2
  · exact h4.2
  · exact h5.2

private lemma row13_1 : Valid 53 [12,4,10,4,6,4,6,2,4,2,2,1,1] [0,1] [38,1,6,6,50,1,43,13,30,47,17,6] := by
  exact rowSound
    [(false,[0,0,1],[]),
     (true,[0,0,0,1],[]),
     (false,[0,0,0,0,0,0,1],[]),
     (false,[41,49,43,49,47,49,47,51,49,51,51,52],[1]),
     (true,[12,45,6,47,2,51,2,49,2,51,0,52],[52]),
     (false,[1,17,5,13,23,11,10,17,31,3,28,36],[34,11,7,40,13,40,11,46,3,52,1]),
     (false,[6,45,11,31,6,24,42,35,23,46,47,41],[4,11,17,2,35,50,24,44,20,31,24]),
     (true,[38,1,6,6,50,1,43,13,30,47,17,6],[41])]
    [8,26,29,41,5,39,42,47,32,28,32,32] [41,10,8,14,3,43,14,52,37,39,20] (by decide)

private lemma row13_2 : Valid 53 [12,4,10,4,6,4,6,2,4,2,2,1,1] [38,1,6,6,50,1,43,13,30,47,17,6] [47,45,34,20,0,14,6,12,25,35,51,29] := by
  exact rowSound
    [(false,[21,6,49,39,34,30,23,46,4,46,16,16],[17,9,8,42,3,40,0,36,30,9,36]),
     (true,[9,49,2,40,27,31,2,20,4,51,24,35],[26,8,18,6,32,8,22,42,41,7,43]),
     (false,[49,20,50,39,1,39,16,37,22,38,6,42],[38,15,43,38,52,39,0,35,22,31,6]),
     (false,[26,41,4,30,30,45,34,30,30,18,19,26],[8,38,51,25,38,10,38,18,6,12,15]),
     (true,[50,1,27,51,1,36,19,47,46,27,21,26],[34,19,1,22,51,37,39,0,40,29,50]),
     (false,[3,40,35,40,36,23,46,12,49,21,29,52],[27,49,42,9,20,20,44,46,24,45,40]),
     (false,[28,14,52,48,50,38,20,18,27,7,18,38],[47,12,15,42,15,44,9,9,8,47,1]),
     (true,[47,45,34,20,0,14,6,12,25,35,51,29],[45,50,8,28,36,50,16,31,39,49,16])]
    [42,32,16,37,35,14,46,3,49,33,46,5] [52,39,51,15,50,48,14,30,5,40,14] (by decide)

private lemma row13_3 : Valid 53 [12,4,10,4,6,4,6,2,4,2,2,1,1] [47,45,34,20,0,14,6,12,25,35,51,29] [30,5,21,7,50,19,17,48,15,48,13,9] := by
  exact rowSound
    [(false,[32,19,26,16,45,20,20,45,50,43,35,40],[18,49,35,25,34,41,11,21,37,50,46]),
     (true,[23,10,3,25,49,19,3,18,43,9,19,24],[13,17,35,1,22,12,6,18,5,40,47]),
     (false,[19,33,47,19,8,10,32,36,20,33,15,31],[16,17,19,16,49,28,34,5,47,18,46]),
     (false,[26,37,47,34,24,10,6,38,6,43,39,47],[50,45,20,43,51,19,25,43,9,22,7]),
     (true,[9,48,13,2,1,10,14,24,51,50,29,20],[26,31,41,25,28,18,9,34,43,45,38]),
     (false,[51,15,43,36,42,24,23,24,50,9,7,25],[29,39,25,27,37,6,33,14,9,18,29]),
     (false,[44,5,11,52,3,48,22,34,10,10,45,39],[32,6,19,25,11,15,12,17,1,43,42]),
     (true,[30,5,21,7,50,19,17,48,15,48,13,9],[2,51,38,11,43,52,51,46,2,43,18])]
    [29,34,12,3,9,35,5,19,0,24,14,18] [38,34,46,28,46,50,27,47,2,14,50] (by decide)

private lemma row13_4 : Valid 53 [12,4,10,4,6,4,6,2,4,2,2,1,1] [30,5,21,7,50,19,17,48,15,48,13,9] [50,50,13,19,47,28,16,48,4,47,15] := by
  exact rowSound
    [(false,[13,50,25,31,15,23,35,18,36,3,4,52],[43,33,14,52,9,20,47,14,29,47,28]),
     (true,[5,42,42,27,23,27,26,39,4,49,14,45],[10,22,3,30,5,39,35,0,17,32,44]),
     (false,[8,8,26,21,39,48,46,30,8,48,9,18],[50,0,41,15,36,31,33,11,49,30,11]),
     (false,[26,33,6,28,35,18,7,41,32,11,48,14],[12,26,12,13,47,52,37,32,48,0,6]),
     (true,[8,51,35,32,51,36,43,3,41,21,8,35],[29,22,31,47,46,30,19,2,19,11,20]),
     (false,[30,4,13,50,13,0,8,12,51,51,11,33],[47,52,38,17,36,40,36,5,14,24,6]),
     (false,[32,1,27,12,22,0,32,11,49,36,4,21],[37,12,16,18,29,51,46,39,29,8,29]),
     (true,[50,50,13,19,47,28,16,48,4,47,15],[14,7,47,3,42,36,4,18,38,14,30])]
    [17,13,13,22,25,35,49,44,46,1,21,38] [22,6,13,14,34,52,40,33,6,13] (by decide)

private lemma row13_5 : Valid 53 [12,4,10,4,6,4,6,2,4,2,2,1,1] [50,50,13,19,47,28,16,48,4,47,15] [43,49,45,21,38,26,26,24,23,36,16,2] := by
  exact rowSound
    [(false,[41,44,3,22,27,7,17,25,26,18,26,36],[15,37,31,42,34,51,5,19,13]),
     (true,[15,37,18,25,0,52,7,19,38,21,24,1],[15,6,52,46,25,13,49,21,5,10]),
     (false,[0,51,45,5,40,18,23,51,16,18,16,40],[32,29,13,50,1,26,12,48,39,47,1]),
     (false,[50,0,16,3,8,45,37,12,13,36,1,2],[40,22,29,45,16,1,37,3,35,51,10]),
     (true,[44,39,51,5,17,28,3,23,41,16,50,7],[28,50,28,49,15,49,41,32,26,30]),
     (false,[35,23,24,47,52,3,48,4,26,42,50,1],[48,34,19,0,49,33,7,18,14,15,49]),
     (false,[46,12,46,15,35,5,30,45,30,27,9,7],[32,43,20,7,42,41,20,32,45,46,1]),
     (true,[43,49,45,21,38,26,26,24,23,36,16,2],[7,10,18,8,41,43,28,22,41,52])]
    [41,0,24,34,5,39,34,46,16,28,25,35] [21,41,25,1,27,0,7,18,24,43,36] (by decide)

private lemma row13_6 : Valid 53 [12,4,10,4,6,4,6,2,4,2,2,1,1] [43,49,45,21,38,26,26,24,23,36,16,2] [23,37,44,39,36,32,43,28,42,47,36,46] := by
  exact rowSound
    [(false,[5,41,33,10,0,39,51,18,52,17,49,1],[30,33,51,21,38,34,14,42,14,7,4]),
     (true,[5,25,1,24,21,8,49,23,34,39,43,50],[44,49,4,49,29,19,44,31,49,6,2]),
     (false,[20,40,11,0,39,25,46,50,49,2,35,31],[49,10,52,44,2,51,17,0,9,51,9]),
     (false,[38,6,37,41,25,19,43,32,46,40,44,15],[39,5,40,35,10,11,36,37,20,43,7]),
     (true,[37,3,16,14,7,34,16,8,44,40,8,38],[5,29,15,37,12,16,31,32,12,33,30]),
     (false,[50,3,32,40,18,23,31,51,3,25,49,3],[26,14,13,31,40,26,23,20,45,12,13]),
     (false,[9,17,8,16,14,2,46,38,3,16,1,21],[0,28,41,46,1,3,42,3,22,20,9]),
     (true,[23,37,44,39,36,32,43,28,42,47,36,46],[48,30,34,30,18,12,44,52,0,31,42])]
    [5,7,22,21,46,1,48,15,7,38,37,6] [17,41,32,31,29,51,50,51,51,1,42] (by decide)

private lemma cert13 : Cert 13 53 := by
  intro E inst x hp hf j lo hi
  rw [raw13] at hf
  have start : ev x [0,1] = x ^ (53 ^ (0 : ℕ)) := by simp [ev]
  have h1 := advance (p := 53) (i := 0) start (row13_1 E x hp hf)
  have h2 := advance (p := 53) (i := 1) h1.1 (row13_2 E x hp hf)
  have h3 := advance (p := 53) (i := 2) h2.1 (row13_3 E x hp hf)
  have h4 := advance (p := 53) (i := 3) h3.1 (row13_4 E x hp hf)
  have h5 := advance (p := 53) (i := 4) h4.1 (row13_5 E x hp hf)
  have h6 := advance (p := 53) (i := 5) h5.1 (row13_6 E x hp hf)
  norm_num at hi
  interval_cases j
  · exact h1.2
  · exact h2.2
  · exact h3.2
  · exact h4.2
  · exact h5.2
  · exact h6.2

private lemma row14_1 : Valid 7 [6,12,4,10,4,6,4,6,2,4,2,2,1,1] [0,1] [0,0,0,0,0,0,0,1] := by
  exact rowSound
    [(false,[0,0,1],[]),
     (true,[0,0,0,1],[]),
     (false,[0,0,0,0,0,0,1],[]),
     (true,[0,0,0,0,0,0,0,1],[])]
    [6,5,4,5,2,2,5,1,4,3,5,3,5] [6,3,6,0,3,2,2] (by decide)

private lemma row14_2 : Valid 7 [6,12,4,10,4,6,4,6,2,4,2,2,1,1] [0,0,0,0,0,0,0,1] [6,3,1,5,6,2,5,3,5,6,3,3,3] := by
  exact rowSound
    [(false,[6,6,6,6,1,2,5,2,3,2,5,0,6],[6,1]),
     (true,[0,6,2,1,6,0,0,6,4,5,0,3,5],[0,6,4,3,6,1,6]),
     (false,[5,4,5,2,2,5,2,4,0,3,0,1,4],[5,1,1,2,2,5,4,2,1,3,5,4]),
     (true,[6,3,1,5,6,2,5,3,5,6,3,3,3],[6,5,1,6,2,4,4])]
    [1,6,2,0,3,0,4,4,5,6,1,6,2] [5,0,3,3,5,4,4,6,1,3,3,1] (by decide)

private lemma row14_3 : Valid 7 [6,12,4,10,4,6,4,6,2,4,2,2,1,1] [6,3,1,5,6,2,5,3,5,6,3,3,3] [0,2,4,0,3,6,5,4,3,6,0,4] := by
  exact rowSound
    [(false,[6,1,1,3,4,1,2,3,0,4,6,4,5],[5,4,6,5,3,2,5,3,4,0,2,2]),
     (true,[6,2,0,3,0,0,5,5,5,6,6,5,4],[5,3,6,1,4,5,4,2,1,3,5,1]),
     (false,[2,2,5,3,2,6,5,5,6,1,2,5,6],[1,4,4,6,3,2,6,0,4,3,3,2]),
     (true,[0,2,4,0,3,6,5,4,3,6,0,4],[2,1,0,0,1,4,4,3,6,2,1,4])]
    [5,5,4,0,1,0,0,4,5,2,1,1,4] [6,0,0,0,6,0,0,4,6,5,5] (by decide)

private lemma row14_4 : Valid 7 [6,12,4,10,4,6,4,6,2,4,2,2,1,1] [0,2,4,0,3,6,5,4,3,6,0,4] [6,2,1,1,5,4,6,2,4,6,2,5,3] := by
  exact rowSound
    [(false,[6,0,6,0,1,3,1,3,5,5,2,6,5],[6,2,1,1,3,1,6,4,5,2]),
     (true,[0,6,0,1,4,1,3,5,4,4,0,1],[0,1,2,3,2,2,0,1,1,4,6]),
     (false,[3,3,0,0,1,3,0,5,5,0,4,4,3],[3,4,3,5,1,2,1,0,6,1]),
     (true,[6,2,1,1,5,4,6,2,4,6,2,5,3],[6,5,4,5,6,2,5,2,6,4,5])]
    [1,1,3,4,5,1,6,2,3,1,3,6,5] [5,4,4,3,1,4,3,5,3,2,0,6] (by decide)

private lemma row14_5 : Valid 7 [6,12,4,10,4,6,4,6,2,4,2,2,1,1] [6,2,1,1,5,4,6,2,4,6,2,5,3] [0,4,1,4,4,4,4,6,0,1,2,0,4] := by
  exact rowSound
    [(false,[0,6,3,0,6,6,6,6,2,1,2,2,3],[6,5,1,6,0,5,1,2,5,5,0,2]),
     (true,[4,6,5,4,4,2,4,3,2,5,5,2,1],[4,4,4,5,0,0,3,1,1,6,5,2]),
     (false,[2,4,1,0,6,0,5,1,3,4,3,1],[0,5,6,0,3,5,5,1,6,2,3,1]),
     (true,[0,4,1,4,4,4,4,6,0,1,2,0,4],[2,0,0,2,6,6,3,1,5,4,3])]
    [6,6,5,3,0,2,3,1,4,5,4,0,4] [6,6,1,1,1,3,4,5,5,6,2,5] (by decide)

private lemma row14_6 : Valid 7 [6,12,4,10,4,6,4,6,2,4,2,2,1,1] [0,4,1,4,4,4,4,6,0,1,2,0,4] [2,1,6,4,1,2,5,1,1,0,3,3] := by
  exact rowSound
    [(false,[1,4,3,1,1,4,1,3,3,0,6,5,2],[1,2,1,2,6,5,6,6,1,0,5,2]),
     (true,[5,3,3,4,1,6,6,0,2,3,1,6,1],[5,3,0,4,2,2,0,1,0,0,5,1]),
     (false,[3,1,0,0,4,1,1,2,6,4,5,3,6],[6,1,4,5,1,2,0,3,4,4,4,1]),
     (true,[2,1,6,4,1,2,5,1,1,0,3,3],[2,6,2,3,6,5,0,0,1,3,2,3])]
    [2,1,5,2,4,1,6,4,1,4,2,5,2] [3,3,0,4,1,6,4,2,6,6,1] (by decide)

private lemma cert14 : Cert 14 7 := by
  intro E inst x hp hf j lo hi
  rw [raw14] at hf
  have start : ev x [0,1] = x ^ (7 ^ (0 : ℕ)) := by simp [ev]
  have h1 := advance (p := 7) (i := 0) start (row14_1 E x hp hf)
  have h2 := advance (p := 7) (i := 1) h1.1 (row14_2 E x hp hf)
  have h3 := advance (p := 7) (i := 2) h2.1 (row14_3 E x hp hf)
  have h4 := advance (p := 7) (i := 3) h3.1 (row14_4 E x hp hf)
  have h5 := advance (p := 7) (i := 4) h4.1 (row14_5 E x hp hf)
  have h6 := advance (p := 7) (i := 5) h5.1 (row14_6 E x hp hf)
  norm_num at hi
  interval_cases j
  · exact h1.2
  · exact h2.2
  · exact h3.2
  · exact h4.2
  · exact h5.2
  · exact h6.2

private lemma row15_1 : Valid 11 [8,6,12,4,10,4,6,4,6,2,4,2,2,1,1] [0,1] [0,0,0,0,0,0,0,0,0,0,0,1] := by
  exact rowSound
    [(false,[0,0,1],[]),
     (false,[0,0,0,0,1],[]),
     (true,[0,0,0,0,0,1],[]),
     (false,[0,0,0,0,0,0,0,0,0,0,1],[]),
     (true,[0,0,0,0,0,0,0,0,0,0,0,1],[])]
    [6,5,6,9,5,0,5,10,5,6,5,1,0,7] [7,1,10,2,7,6,7,0,6,7,4] (by decide)

private lemma row15_2 : Valid 11 [8,6,12,4,10,4,6,4,6,2,4,2,2,1,1] [0,0,0,0,0,0,0,0,0,0,0,1] [5,9,4,5,10,10,4,3,0,2,1,4,5,6] := by
  exact rowSound
    [(false,[10,10,1,0,4,0,5,10,6,1,6,8,7,2],[7,10,8,3,10,1,10,10,1]),
     (false,[5,8,7,0,1,7,7,0,7,7,2,9,4,10],[5,1,10,2,6,8,6,10,3,9,5,2,4]),
     (true,[2,10,0,2,2,2,6,5,7,2,10,7,9,9],[8,1,1,10,5,0,1,10,6,5,10]),
     (false,[3,6,4,7,5,1,3,7,3,0,1,10,10,7],[7,10,5,4,10,0,9,8,9,7,8,4,4]),
     (true,[5,9,4,5,10,10,4,3,0,2,1,4,5,6],[9,10,6,7,4,1,3,10,4,3,7])]
    [10,7,9,7,2,1,4,2,9,1,2,3,8,6] [9,5,5,1,2,3,4,3,2,4,10,2,8] (by decide)

private lemma row15_3 : Valid 11 [8,6,12,4,10,4,6,4,6,2,4,2,2,1,1] [5,9,4,5,10,10,4,3,0,2,1,4,5,6] [10,3,0,6,2,1,4,9,8,9,4,4,2,10] := by
  exact rowSound
    [(false,[6,6,3,10,9,0,8,6,6,4,6,2,0,3],[1,7,8,8,6,2,4,3,4,10,10,2,3]),
     (false,[10,4,9,3,8,8,5,0,10,3,1,7,4,5],[6,4,0,6,5,2,8,2,4,0,3,2,9]),
     (true,[10,10,8,7,6,6,5,8,2,2,3,8,1,2],[5,6,9,8,8,4,3,2,6,5,3,8,8]),
     (false,[3,8,9,2,2,7,1,7,3,5,4,4,7,4],[8,7,10,7,1,10,0,6,6,6,3,0,4]),
     (true,[10,3,0,6,2,1,4,9,8,9,4,4,2,10],[2,1,0,3,3,0,3,5,1,7,0,5,2])]
    [6,5,9,1,0,4,6,2,3,1,1,6,3,9] [5,5,1,6,10,10,0,2,8,1,3,9,9] (by decide)

private lemma row15_4 : Valid 11 [8,6,12,4,10,4,6,4,6,2,4,2,2,1,1] [10,3,0,6,2,1,4,9,8,9,4,4,2,10] [9,2,9,0,2,3,2,6,1,6,9,0,8,8] := by
  exact rowSound
    [(false,[10,5,5,4,0,5,0,8,10,10,0,6,1,6],[3,6,8,9,6,4,0,0,5,6,10,6,1]),
     (false,[9,2,0,8,1,10,8,6,8,0,3,2,2,1],[10,2,6,0,2,7,5,9,3,7,3,9,3]),
     (true,[4,7,7,1,6,1,0,5,6,9,4,6,4,10],[8,10,1,1,1,2,6,8,2,6,7,1,10]),
     (false,[1,7,5,2,9,4,0,1,7,6,0,4,6],[6,3,4,8,0,3,2,0,8,1,0,2,1]),
     (true,[9,2,9,0,2,3,2,6,1,6,9,0,8,8],[7,5,10,10,0,10,7,1,10,8,3,5])]
    [2,2,7,6,4,7,0,1,9,10,8,9,10,9] [2,7,2,6,10,10,4,9,1,4,6,8,5] (by decide)

private lemma row15_5 : Valid 11 [8,6,12,4,10,4,6,4,6,2,4,2,2,1,1] [9,2,9,0,2,3,2,6,1,6,9,0,8,8] [7,1,8,2,9,8,2,7,1,9,3,5,7,9] := by
  exact rowSound
    [(false,[2,4,8,7,0,1,7,6,2,5,9,10,3,3],[3,10,5,4,5,2,3,10,8,5,4,9,9]),
     (false,[6,4,8,3,1,5,10,7,3,5,0,2,3,1],[8,1,6,8,10,4,5,2,10,3,9,9,9]),
     (true,[10,2,6,0,8,8,2,5,0,8,8,9,8,8],[0,3,0,4,0,10,6,2,10,5,0,2,8]),
     (false,[5,0,0,8,0,8,5,8,4,6,6,6,8,4],[5,4,5,9,2,9,1,1,9,0,5,9,9]),
     (true,[7,1,8,2,9,8,2,7,1,9,3,5,7,9],[2,1,5,8,9,5,8,7,1,0,6,9,10])]
    [9,6,10,0,8,10,7,4,9,5,3,3,5,4] [6,4,6,3,7,10,3,10,9,1,5,7,8] (by decide)

private lemma row15_6 : Valid 11 [8,6,12,4,10,4,6,4,6,2,4,2,2,1,1] [7,1,8,2,9,8,2,7,1,9,3,5,7,9] [8,7,6,5,3,9,8,7,2,5,7,2,1,7] := by
  exact rowSound
    [(false,[10,9,8,9,5,8,4,3,3,8,3,9,0,1],[9,9,8,1,2,2,0,0,0,6,9,1,4]),
     (false,[2,10,0,3,9,1,9,9,4,1,2,2,7,3],[4,10,7,0,4,2,9,0,6,0,6,10,1]),
     (true,[5,3,7,9,0,6,8,7,3,2,7,6,2,9],[8,4,8,7,3,0,4,3,2,3,4,2,5]),
     (false,[1,9,0,9,2,5,7,7,4,9,9,0,7,8],[3,10,2,7,8,9,0,6,2,6,6,10,4]),
     (true,[8,7,6,5,3,9,8,7,2,5,7,2,1,7],[4,0,5,8,8,8,10,2,0,4,8,3,6])]
    [7,4,2,1,7,10,9,6,4,7,10,5,9,3] [0,10,7,7,2,10,5,7,5,3,4,10,1] (by decide)

private lemma row15_7 : Valid 11 [8,6,12,4,10,4,6,4,6,2,4,2,2,1,1] [8,7,6,5,3,9,8,7,2,5,7,2,1,7] [0,0,10,4,7,6,6,4,7,5,2,7,6,6] := by
  exact rowSound
    [(false,[7,1,0,9,8,5,0,2,0,4,6,5,5,10],[3,2,8,2,0,4,7,5,10,9,10,9,5]),
     (false,[2,3,2,0,9,4,3,1,10,10,9,4,5,2],[10,9,7,3,6,9,6,2,2,1,2,0,1]),
     (true,[8,8,0,1,6,5,4,4,9,10,6,6,3,5],[1,3,1,9,0,10,2,7,5,9,8,1,3]),
     (false,[4,3,7,0,2,4,8,7,7,6,10,2,10],[2,10,9,4,9,10,8,2,1,0,3,5,3]),
     (true,[0,0,10,4,7,6,6,4,7,5,2,7,6,6],[4,9,0,10,1,8,5,7,3,9,9,4])]
    [10,2,5,9,6,2,4,3,10,4,10,0,4,8] [7,7,5,7,0,2,3,8,6,0,7,9,7] (by decide)

private lemma cert15 : Cert 15 11 := by
  intro E inst x hp hf j lo hi
  rw [raw15] at hf
  have start : ev x [0,1] = x ^ (11 ^ (0 : ℕ)) := by simp [ev]
  have h1 := advance (p := 11) (i := 0) start (row15_1 E x hp hf)
  have h2 := advance (p := 11) (i := 1) h1.1 (row15_2 E x hp hf)
  have h3 := advance (p := 11) (i := 2) h2.1 (row15_3 E x hp hf)
  have h4 := advance (p := 11) (i := 3) h3.1 (row15_4 E x hp hf)
  have h5 := advance (p := 11) (i := 4) h4.1 (row15_5 E x hp hf)
  have h6 := advance (p := 11) (i := 5) h5.1 (row15_6 E x hp hf)
  have h7 := advance (p := 11) (i := 6) h6.1 (row15_7 E x hp hf)
  norm_num at hi
  interval_cases j
  · exact h1.2
  · exact h2.2
  · exact h3.2
  · exact h4.2
  · exact h5.2
  · exact h6.2
  · exact h7.2

private lemma row16_1 : Valid 19 [8,8,6,12,4,10,4,6,4,6,2,4,2,2,1,1] [0,1] [8,0,6,3,17,16,4,4,8,2,2,6,2,0,3] := by
  exact rowSound
    [(false,[0,0,1],[]),
     (false,[0,0,0,0,1],[]),
     (false,[0,0,0,0,0,0,0,0,1],[]),
     (true,[0,0,0,0,0,0,0,0,0,1],[]),
     (false,[11,0,10,13,6,0,17,4,15,0,2,0,17,2,18],[1,18,18,1]),
     (true,[8,0,6,3,17,16,4,4,8,2,2,6,2,0,3],[18])]
    [18,0,17,15,1,4,17,1,6,8,9,18,16,9,16] [13,13,18,2,1,9,11,4,5,10,5,14,2,9] (by decide)

private lemma row16_2 : Valid 19 [8,8,6,12,4,10,4,6,4,6,2,4,2,2,1,1] [8,0,6,3,17,16,4,4,8,2,2,6,2,0,3] [1,4,11,17,15,7,4,11,4,9,7,2,18,14,5] := by
  exact rowSound
    [(false,[2,5,1,18,10,4,0,0,4,11,7,4,11,12,16],[3,13,18,0,17,15,11,18,4,16,14,3,10,9]),
     (false,[1,9,9,8,18,6,6,11,17,3,14,2,9,5,14],[17,1,3,18,7,0,18,2,9,4,15,8,14,9]),
     (false,[1,9,4,8,1,10,2,15,15,18,11,18,17,9,18],[0,13,6,15,3,10,14,14,4,14,1,17,1,6]),
     (true,[15,2,6,4,2,11,5,14,9,18,3,1,9,5,3],[11,12,17,3,8,15,18,18,17,15,6,6,11,16]),
     (false,[2,7,6,7,8,3,2,5,6,9,11,13,2,16,18],[16,12,3,12,6,0,1,9,8,12,15,2,2,9]),
     (true,[1,4,11,17,15,7,4,11,4,9,7,2,18,14,5],[9,7,9,14,15,8,6,1,17,18,10,16,13,16])]
    [18,15,5,8,1,9,11,7,7,16,18,9,7,18,16] [5,3,5,9,2,4,15,13,14,8,6,9,13,15] (by decide)

private lemma row16_3 : Valid 19 [8,8,6,12,4,10,4,6,4,6,2,4,2,2,1,1] [1,4,11,17,15,7,4,11,4,9,7,2,18,14,5] [0,15,0,1,10,1,10,8,18,5,8,2,6,5,12] := by
  exact rowSound
    [(false,[5,2,6,13,4,10,17,11,7,14,18,0,10,12,15],[9,6,15,2,11,13,11,5,18,7,14,2,1,6]),
     (false,[9,14,1,8,5,13,14,10,2,5,9,3,17,5,4],[2,13,10,5,18,8,17,14,9,15,3,11,2,16]),
     (false,[17,8,8,9,12,18,3,0,12,12,3,2,6,1,16],[8,13,2,18,2,2,8,15,6,3,9,10,5,16]),
     (true,[2,5,10,4,8,0,11,18,2,1,18,10,9,3,18],[9,7,11,3,3,12,1,18,7,14,5,4,16,4]),
     (false,[6,6,5,17,13,9,4,13,10,16,4,7,2,5,7],[14,2,14,2,14,9,7,0,14,16,12,15,12,1]),
     (true,[0,15,0,1,10,1,10,8,18,5,8,2,6,5,12],[15,13,9,8,17,1,0,0,1,4,6,10,12,16])]
    [12,13,1,16,1,4,5,4,10,7,11,5,18,3,8] [12,5,6,7,4,4,14,16,6,15,18,7,1,18] (by decide)

private lemma row16_4 : Valid 19 [8,8,6,12,4,10,4,6,4,6,2,4,2,2,1,1] [0,15,0,1,10,1,10,8,18,5,8,2,6,5,12] [10,1,7,13,14,18,2,2,17,15,14,11,9,11,7] := by
  exact rowSound
    [(false,[18,3,15,13,4,1,18,2,11,7,14,10,16,13,16],[12,9,13,1,11,8,10,15,7,4,1,0,14,11]),
     (false,[16,6,5,10,12,1,4,16,15,11,9,11,10,9],[10,17,15,2,13,10,11,11,13,11,9,9,8,9]),
     (false,[13,5,9,15,1,9,17,16,10,18,7,3,8,13,18],[9,12,7,9,15,10,16,13,4,18,4,5]),
     (true,[16,17,16,16,5,12,11,12,9,2,11,9,3,3],[17,10,6,6,8,2,14,2,16,2,5,16,11,7]),
     (false,[11,1,13,16,5,9,16,8,13,5,6,14,6,2,1],[14,4,8,3,0,1,0,4,10,17,9,9]),
     (true,[10,1,7,13,14,18,2,2,17,15,14,11,9,11,7],[13,17,17,1,13,2,4,4,14,2,12,9,17,12])]
    [8,7,5,2,0,14,13,17,3,14,10,1,17,6,4] [2,13,15,10,14,1,12,6,14,4,6,7,18,10] (by decide)

private lemma row16_5 : Valid 19 [8,8,6,12,4,10,4,6,4,6,2,4,2,2,1,1] [10,1,7,13,14,18,2,2,17,15,14,11,9,11,7] [18,0,5,12,10,4,17,4,5,15,17,7,3,7,2] := by
  exact rowSound
    [(false,[10,3,2,16,5,3,14,0,10,18,8,11,7,12,10],[16,17,5,0,16,7,5,12,9,6,0,6,10,11]),
     (false,[10,5,1,0,0,3,18,9,14,6,9,15,11,8,15],[16,17,15,4,0,10,12,1,18,17,2,1,7,5]),
     (false,[10,3,8,1,5,11,12,5,12,9,3,4,18,18,5],[16,8,6,15,17,9,1,7,17,6,8,5,15,16]),
     (true,[17,7,6,6,11,15,10,5,1,10,1,15,4,7,3],[8,8,2,17,7,15,5,12,12,0,4,1,13,16]),
     (false,[10,6,9,10,17,8,0,12,0,3,2,6,2,1,3],[4,6,12,17,6,13,17,11,7,8,2,3,14,9]),
     (true,[18,0,5,12,10,4,17,4,5,15,17,7,3,7,2],[15,8,8,9,10,7,17,12,15,12,16,10,0,2])]
    [11,15,0,2,12,1,15,18,11,6,7,13,0,17,11] [11,16,4,6,3,5,0,1,18,15,11,0,6,16] (by decide)

private lemma row16_6 : Valid 19 [8,8,6,12,4,10,4,6,4,6,2,4,2,2,1,1] [18,0,5,12,10,4,17,4,5,15,17,7,3,7,2] [5,14,1,4,5,16,14,18,9,0,4,3,0,14,4] := by
  exact rowSound
    [(false,[2,11,5,13,2,1,15,8,13,2,17,11,9,7,14],[7,13,6,0,18,12,7,4,7,11,4,10,5,4]),
     (false,[4,7,18,18,5,16,18,12,9,16,7,9,7,6,4],[0,7,6,2,8,3,15,15,2,14,0,4,0,6]),
     (false,[17,5,17,17,0,16,15,16,9,17,13,9,13,13,10],[7,16,15,17,7,2,3,14,4,16,13,9,13,16]),
     (true,[16,4,15,7,0,17,7,18,9,3,14,17,17,2,10],[3,3,18,8,0,18,17,1,4,5,14,12,0,1]),
     (false,[7,8,11,16,17,3,1,2,15,7,10,10,11,15,11],[5,10,16,10,3,3,3,4,6,15,10,14,16,5]),
     (true,[5,14,1,4,5,16,14,18,9,0,4,3,0,14,4],[8,13,10,5,15,4,15,10,1,7,12,12,9,3])]
    [15,14,12,2,8,0,17,2,16,12,1,16,14,12,18] [5,7,7,12,3,0,7,14,16,12,5,15,0,4] (by decide)

private lemma row16_7 : Valid 19 [8,8,6,12,4,10,4,6,4,6,2,4,2,2,1,1] [5,14,1,4,5,16,14,18,9,0,4,3,0,14,4] [0,17,6,1,10,2,2,7,0,17,2,4,12,15,1] := by
  exact rowSound
    [(false,[18,11,2,8,11,1,13,7,3,11,16,8,16,6,5],[8,1,9,0,2,10,4,7,9,11,17,11,1,16]),
     (false,[5,0,4,10,10,4,8,8,12,6,18,11,5,14,16],[9,12,12,1,5,2,3,1,4,3,3,16,16,6]),
     (false,[8,13,2,9,12,6,15,9,9,2,2,5,4,1,13],[14,1,17,13,12,6,15,2,5,6,1,13,2,9]),
     (true,[15,17,12,17,16,3,18,14,7,17,9,12,6,5,9],[15,5,12,10,18,12,7,1,13,8,8,1,1,14]),
     (false,[12,9,17,14,14,8,14,9,5,5,11,15,5,1,2],[10,17,7,7,6,1,10,12,4,13,1,0,9,5]),
     (true,[0,17,6,1,10,2,2,7,0,17,2,4,12,15,1],[17,17,14,17,6,2,5,3,8,5,2,13,5,8])]
    [0,9,17,1,5,7,10,3,6,13,17,3,2,6,6] [12,7,4,8,16,3,17,18,5,5,11,14,5,13] (by decide)

private lemma cert16 : Cert 16 19 := by
  intro E inst x hp hf j lo hi
  rw [raw16] at hf
  have start : ev x [0,1] = x ^ (19 ^ (0 : ℕ)) := by simp [ev]
  have h1 := advance (p := 19) (i := 0) start (row16_1 E x hp hf)
  have h2 := advance (p := 19) (i := 1) h1.1 (row16_2 E x hp hf)
  have h3 := advance (p := 19) (i := 2) h2.1 (row16_3 E x hp hf)
  have h4 := advance (p := 19) (i := 3) h3.1 (row16_4 E x hp hf)
  have h5 := advance (p := 19) (i := 4) h4.1 (row16_5 E x hp hf)
  have h6 := advance (p := 19) (i := 5) h5.1 (row16_6 E x hp hf)
  have h7 := advance (p := 19) (i := 6) h6.1 (row16_7 E x hp hf)
  norm_num at hi
  interval_cases j
  · exact h1.2
  · exact h2.2
  · exact h3.2
  · exact h4.2
  · exact h5.2
  · exact h6.2
  · exact h7.2


private lemma initial (n : ℕ) (hn : 5 < n) (hi : n ≤ 16) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ^ 2 - 2 * n + 4 ∧ Irreducible (totientPoly n p) := by
  interval_cases n
  · have hp : Nat.Prime 7 := by decide
    let : Fact (Nat.Prime 7) := ⟨hp⟩
    exact ⟨7,hp,by decide,reject (by decide : 5 < 6) cert6⟩
  · have hp : Nat.Prime 31 := by decide
    let : Fact (Nat.Prime 31) := ⟨hp⟩
    exact ⟨31,hp,by decide,reject (by decide : 5 < 7) cert7⟩
  · have hp : Nat.Prime 13 := by decide
    let : Fact (Nat.Prime 13) := ⟨hp⟩
    exact ⟨13,hp,by decide,reject (by decide : 5 < 8) cert8⟩
  · have hp : Nat.Prime 67 := by decide
    let : Fact (Nat.Prime 67) := ⟨hp⟩
    exact ⟨67,hp,by decide,reject (by decide : 5 < 9) cert9⟩
  · have hp : Nat.Prime 7 := by decide
    let : Fact (Nat.Prime 7) := ⟨hp⟩
    exact ⟨7,hp,by decide,reject (by decide : 5 < 10) cert10⟩
  · have hp : Nat.Prime 67 := by decide
    let : Fact (Nat.Prime 67) := ⟨hp⟩
    exact ⟨67,hp,by decide,reject (by decide : 5 < 11) cert11⟩
  · have hp : Nat.Prime 13 := by decide
    let : Fact (Nat.Prime 13) := ⟨hp⟩
    exact ⟨13,hp,by decide,reject (by decide : 5 < 12) cert12⟩
  · have hp : Nat.Prime 53 := by decide
    let : Fact (Nat.Prime 53) := ⟨hp⟩
    exact ⟨53,hp,by decide,reject (by decide : 5 < 13) cert13⟩
  · have hp : Nat.Prime 7 := by decide
    let : Fact (Nat.Prime 7) := ⟨hp⟩
    exact ⟨7,hp,by decide,reject (by decide : 5 < 14) cert14⟩
  · have hp : Nat.Prime 11 := by decide
    let : Fact (Nat.Prime 11) := ⟨hp⟩
    exact ⟨11,hp,by decide,reject (by decide : 5 < 15) cert15⟩
  · have hp : Nat.Prime 19 := by decide
    let : Fact (Nat.Prime 19) := ⟨hp⟩
    exact ⟨19,hp,by decide,reject (by decide : 5 < 16) cert16⟩

private theorem main_iff_children : type_of% @OMA.S_oeis_a385678.main ↔ (H1 ∧ H2) := by
  constructor
  · intro solve
    constructor
    · intro n hn hd
      obtain ⟨p,hp,bd,hi⟩ := solve n (by omega)
      let : Fact p.Prime := ⟨hp⟩
      obtain ⟨hm,deg⟩ := shape n p (by omega)
      exact ⟨p,hp,oddWitness (by omega) hi,bd,necessary (by omega) hi,
        (primeDegree_iff hm deg hd).mp hi⟩
    · intro n hn _
      obtain ⟨p,hp,bd,hi⟩ := solve n (by omega)
      let : Fact p.Prime := ⟨hp⟩
      obtain ⟨hm,deg⟩ := shape n p (by omega)
      exact ⟨p,hp,oddWitness (by omega) hi,bd,necessary (by omega) hi,
        (rabin_iff hm deg (by omega)).mp hi⟩
  · rintro ⟨h1,h2⟩ n hn
    by_cases hi : n ≤ 16
    · exact initial n hn hi
    by_cases hd : (n-1).Prime
    · obtain ⟨p,hp,_,bd,_,test⟩ := h1 n (by omega) hd
      let : Fact p.Prime := ⟨hp⟩
      obtain ⟨hm,deg⟩ := shape n p (by omega)
      exact ⟨p,hp,bd,(primeDegree_iff hm deg hd).mpr test⟩
    · obtain ⟨p,hp,_,bd,_,test⟩ := h2 n (by omega) hd
      let : Fact p.Prime := ⟨hp⟩
      obtain ⟨hm,deg⟩ := shape n p (by omega)
      exact ⟨p,hp,bd,(rabin_iff hm deg (by omega)).mpr test⟩

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a385678.main :=
  fun h1 h2 => main_iff_children.mpr ⟨h1,h2⟩

end OMA.R_oeis_a385678_R1
