import OMAStatements.S_oeis_a385676
import Mathlib

-- Credit: @Qwert-ly
-- Reduction target: https://lefttosolve.com/p/oeis-a385676

namespace OMA.R_oeis_a385676_R1

open OMA.S_oeis_a385676 Polynomial

def H1 : Prop :=
  ∀ n : ℕ, 15 < n → (n - 1).Prime →
    ∃ p : ℕ, p.Prime ∧ p ≤ 2 * n ^ 2 - n + 1 ∧
      ¬ p ∣ ArithmeticFunction.sigma 1 n ∧
      (∀ a : ZMod p, (sigmaPoly n p).eval a ≠ 0) ∧
      sigmaPoly n p ∣ (X : (ZMod p)[X]) ^ (p ^ (n - 1)) - X

def H2 : Prop :=
  ∀ n : ℕ, 15 < n → ¬ (n - 1).Prime →
    ∃ p : ℕ, p.Prime ∧ p ≤ 2 * n ^ 2 - n + 1 ∧
      ¬ p ∣ ArithmeticFunction.sigma 1 n ∧
      sigmaPoly n p ∣ (X : (ZMod p)[X]) ^ (p ^ (n - 1)) - X ∧
      ∀ q : ℕ, q.Prime → q ∣ (n - 1) →
        IsCoprime ((X : (ZMod p)[X]) ^ (p ^ ((n - 1) / q)) - X) (sigmaPoly n p)


section Helpers

private lemma sigSum (k : ℕ) :
    ArithmeticFunction.sigma 1 k = ∑ d ∈ k.divisors, d := by
  simp [ArithmeticFunction.sigma_apply]

private lemma sigRange (k : ℕ) (hk : 0 < k) :
    ArithmeticFunction.sigma 1 k = ∑ d ∈ (Finset.Icc 1 k).filter (· ∣ k), d := by
  rw [sigSum]
  have e : k.divisors = (Finset.Icc 1 k).filter (· ∣ k) := by
    ext d
    rw [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hk, Nat.le_of_dvd hk h.1⟩, h.1⟩,
      fun h => ⟨h.2,hk.ne'⟩⟩
  rw [e]

private lemma initial (p : ℕ) : sigmaPoly 0 p = 0 := by simp [sigmaPoly]

private lemma recE (m p : ℕ) : sigmaPoly (m+1) p =
    C ((ArithmeticFunction.sigma 1 (m+1) : ℕ) : ZMod p) + X * sigmaPoly m p := by
  have e : Finset.Icc 1 (m+1) = insert (m+1) (Finset.Icc 1 m) := by
    ext i
    simp only [Finset.mem_insert,Finset.mem_Icc]
    omega
  unfold sigmaPoly
  rw [e,Finset.sum_insert (by simp),Nat.sub_self,pow_zero,mul_one,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have := (Finset.mem_Icc.mp hi).2
  rw [show m+1-i = m-i+1 by omega,pow_succ]
  ring

private lemma constant (n p : ℕ) :
    (sigmaPoly n p).coeff 0 = (ArithmeticFunction.sigma 1 n : ZMod p) := by
  cases n with
  | zero => simp [initial]
  | succ m => simp [recE]

private lemma shape {p : ℕ} [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n) :
    (sigmaPoly n p).Monic ∧ (sigmaPoly n p).natDegree = n-1 := by
  have top : (sigmaPoly n p).coeff (n-1) = 1 := by
    rw [sigmaPoly,finset_sum_coeff,Finset.sum_eq_single 1]
    · simp [coeff_C_mul_X_pow,sigSum]
    · intro i hi ne
      have := Finset.mem_Icc.mp hi
      simp [coeff_C_mul_X_pow,show n-i ≠ n-1 by omega,show n-1 ≠ n-i by omega]
    · simp [hn]
  have de : (sigmaPoly n p).natDegree = n-1 := by
    apply le_antisymm
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      rw [sigmaPoly,finset_sum_coeff]
      apply Finset.sum_eq_zero
      intro j hj
      have := Finset.mem_Icc.mp hj
      simp [coeff_C_mul_X_pow,show n-j ≠ i by omega,show i ≠ n-j by omega]
    · exact le_natDegree_of_ne_zero (by rw [top]; exact one_ne_zero)
  exact ⟨by unfold Monic leadingCoeff; rw [de,top],de⟩

-- Only odd divisors contribute. Doubling leaves their set unchanged.
private lemma doubleSig (k : ℕ) (hk : 0 < k) :
    Odd (ArithmeticFunction.sigma 1 (2*k)) ↔ Odd (ArithmeticFunction.sigma 1 k) := by
  have cut (n : ℕ) : ArithmeticFunction.sigma 1 n % 2 =
      (∑ d ∈ n.divisors.filter (fun d => ¬ 2 ∣ d), d) % 2 := by
    rw [sigSum,← Finset.sum_filter_add_sum_filter_not n.divisors (fun d => 2 ∣ d) (fun d => d)]
    have h : 2 ∣ ∑ d ∈ n.divisors.filter (fun d => 2 ∣ d), d :=
      Finset.dvd_sum fun d hd => (Finset.mem_filter.mp hd).2
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd h,zero_add,Nat.mod_mod]
  have e : (2*k).divisors.filter (fun d => ¬ 2 ∣ d) =
      k.divisors.filter (fun d => ¬ 2 ∣ d) := by
    ext d
    simp only [Finset.mem_filter,Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h,_⟩,a⟩
      exact ⟨⟨(Nat.prime_two.coprime_iff_not_dvd.mpr a).symm.dvd_of_dvd_mul_left h,hk.ne'⟩,a⟩
    · rintro ⟨⟨h,_⟩,a⟩
      exact ⟨⟨dvd_mul_of_dvd_right h _,by omega⟩,a⟩
  rw [Nat.odd_iff,Nat.odd_iff,cut,cut k,e]

private lemma oddSig (k : ℕ) (hk : 0 < k) (ho : ¬ 2 ∣ k) :
    Odd (ArithmeticFunction.sigma 1 k) ↔ ∃ m : ℕ, k = m^2 := by
  classical
  let D := k.divisors
  have prod (d : ℕ) (hd : d ∈ D) : d * (k/d) = k :=
    Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
  have inv (d : ℕ) (hd : d ∈ D) : k/(k/d) = d := by
    have pos : 0 < k/d := by
      have := prod d hd
      by_contra! z
      rw [Nat.eq_zero_of_le_zero z, mul_zero] at this
      omega
    calc
      _ = (d * (k/d))/(k/d) := congrArg (· / (k/d)) (prod d hd).symm
      _ = d := Nat.mul_div_cancel _ pos
  have mem (d : ℕ) (hd : d ∈ D) : k/d ∈ D :=
    Nat.mem_divisors.mpr ⟨⟨d,by rw [mul_comm,prod d hd]⟩,hk.ne'⟩
  let A := D.filter fun d => d < k/d
  let B := D.filter fun d => k/d < d
  let T := D.filter fun d => d = k/d
  have ab : A.card = B.card := by
    apply Finset.card_bij (fun d _ => k/d)
    · intro d hd
      obtain ⟨h,l⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr ⟨mem d h,by rwa [inv d h]⟩
    · intro d hd b hb eq
      rw [← inv d (Finset.mem_filter.mp hd).1,eq,inv b (Finset.mem_filter.mp hb).1]
    · intro d hd
      obtain ⟨h,l⟩ := Finset.mem_filter.mp hd
      exact ⟨k/d,Finset.mem_filter.mpr ⟨mem d h,by rwa [inv d h]⟩,inv d h⟩
  have count : D.card = A.card + B.card + T.card := by
    have u : D = A ∪ B ∪ T := by
      ext d
      simp only [A,B,T,Finset.mem_union,Finset.mem_filter]
      by_cases hd : d ∈ D
      · simp [hd]; omega
      · simp [hd]
    have a : Disjoint A B := by
      simp only [Finset.disjoint_left,A,B,Finset.mem_filter]
      intros; omega
    have b : Disjoint (A ∪ B) T := by
      simp only [Finset.disjoint_left,A,B,T,Finset.mem_union,Finset.mem_filter]
      intros; omega
    exact (congrArg Finset.card u).trans (by rw [Finset.card_union_of_disjoint b,
      Finset.card_union_of_disjoint a])
  have parity : ArithmeticFunction.sigma 1 k % 2 = D.card % 2 := by
    rw [sigSum]
    change (∑ d ∈ D, d) % 2 = _
    have aux (S : Finset ℕ) (hs : S ⊆ D) :
        (∑ d ∈ S, d) % 2 = S.card % 2 := by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert d S hd ih =>
        have z : ¬ 2 ∣ d := fun e => ho (dvd_trans e (Nat.mem_divisors.mp
          (hs (Finset.mem_insert_self d S))).1)
        have h := ih (fun i hi => hs (Finset.mem_insert_of_mem hi))
        rw [Finset.sum_insert hd,Finset.card_insert_of_notMem hd,Nat.add_mod,h,
          show d % 2 = 1 by omega]
        omega
    exact aux D (Finset.Subset.refl _)
  rw [Nat.odd_iff,parity,count,ab]
  have sq (d : ℕ) (hd : d ∈ T) : k = d^2 := by
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hd
    rw [pow_two,← prod d a] -- keep the two factors explicit
    exact congrArg (d * ·) b.symm
  constructor
  · intro h
    obtain ⟨d,hd⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
    exact ⟨d,sq d hd⟩
  · rintro ⟨m,hm⟩
    have pos : 0 < m := by nlinarith
    have t : T = {m} := by
      ext d
      rw [Finset.mem_singleton]
      constructor
      · intro hd
        have := sq d hd
        nlinarith
      · intro eq
        subst m
        rw [pow_two] at hm
        exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨d,hm⟩,hk.ne'⟩,
          by rw [hm,Nat.mul_div_cancel _ pos]⟩
    rw [t,Finset.card_singleton]
    omega

private theorem parity (k : ℕ) (hk : 1 ≤ k) :
    Odd (ArithmeticFunction.sigma 1 k) ↔
      (∃ m : ℕ, k = m^2) ∨ (∃ m : ℕ, k = 2*m^2) := by
  by_cases h : 2 ∣ k
  · obtain ⟨t,rfl⟩ := h
    have ht : 1 ≤ t := by omega
    rw [doubleSig t ht,parity t ht]
    constructor
    · rintro (⟨m,rfl⟩|⟨m,rfl⟩)
      · exact Or.inr ⟨m,rfl⟩
      · exact Or.inl ⟨2*m,by ring⟩
    · rintro (⟨m,e⟩|⟨m,e⟩)
      · have dv : 2 ∣ m := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ m^2 from ⟨t,e.symm⟩)
        obtain ⟨b,rfl⟩ := dv
        exact Or.inr ⟨b,by nlinarith⟩
      · exact Or.inl ⟨m,by omega⟩
  · rw [oddSig k hk h]
    exact ⟨Or.inl,fun e => e.resolve_right (fun ⟨m,hm⟩ => h ⟨_,hm⟩)⟩
termination_by k
decreasing_by omega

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


private lemma smallFactor {R : Type} [Field R] {f : R[X]} (hm : f.Monic)
    (hd : 0 < f.natDegree) (bad : ¬ Irreducible f) :
    ∃ g : R[X], g ∣ f ∧ Irreducible g ∧ 0 < g.natDegree ∧
      g.natDegree ≤ f.natDegree / 2 := by
  rw [hm.irreducible_iff_natDegree] at bad
  have ne : f ≠ 1 := by intro e; simp [e] at hd
  have b := (not_and.mp bad) ne
  push Not at b
  obtain ⟨u,v,hu,hv,e,nu,nv⟩ := b
  have sum := hu.natDegree_mul hv
  rw [e] at sum
  have pick (a c : R[X]) (ha : a.Monic) (eq : a*c = f)
      (lo : 0 < a.natDegree) (hi : a.natDegree ≤ f.natDegree/2) :
      ∃ g : R[X], g ∣ f ∧ Irreducible g ∧ 0 < g.natDegree ∧
        g.natDegree ≤ f.natDegree/2 := by
    obtain ⟨g,t,hg,ht,et,ir,pos⟩ := peel a ha lo
    have d := hg.natDegree_mul ht
    rw [et] at d
    exact ⟨g,⟨t*c,by rw [← mul_assoc,et,eq]⟩,ir,pos,by omega⟩
  by_cases h : u.natDegree ≤ f.natDegree/2
  · exact pick u v hu e (by omega) h
  · exact pick v u hv ((mul_comm _ _).trans e) (by omega) (by omega)

private lemma rootFree {R : Type} [Field R] {f : R[X]} (ir : Irreducible f)
    (hd : 1 < f.natDegree) (a : R) : f.eval a ≠ 0 := by
  intro h
  obtain ⟨g,e⟩ := dvd_iff_isRoot.mpr (show IsRoot f a from h)
  rcases ir.isUnit_or_isUnit e with u|u
  · have := natDegree_eq_zero_of_isUnit u
    simp at this
  · have nz : g ≠ 0 := u.ne_zero
    rw [e,natDegree_mul (X_sub_C_ne_zero _) nz,natDegree_X_sub_C,
      natDegree_eq_zero_of_isUnit u] at hd
    omega

private lemma necessary {p n : ℕ} [Fact p.Prime] (hn : 3 ≤ n)
    (ir : Irreducible (sigmaPoly n p)) : ¬ p ∣ ArithmeticFunction.sigma 1 n := by
  have h := rootFree ir (by rw [(shape (p := p) n (by omega)).2]; omega) 0
  rw [← coeff_zero_eq_eval_zero,constant] at h
  intro dv
  exact h ((ZMod.natCast_eq_zero_iff _ _).mpr dv)

private theorem twoObstruction {n : ℕ} (hn : 3 ≤ n) :
    ¬ 2 ∣ ArithmeticFunction.sigma 1 n ↔
      (∃ m : ℕ, n = m^2) ∨ (∃ m : ℕ, n = 2*m^2) := by
  rw [← parity n (by omega),Nat.odd_iff]
  omega

private lemma excludeTwo {n : ℕ} (hn : 3 ≤ n)
    (h : ¬ ((∃ m : ℕ, n = m^2) ∨ (∃ m : ℕ, n = 2*m^2))) :
    ¬ Irreducible (sigmaPoly n 2) :=
  fun ir => h ((twoObstruction hn).mp (necessary hn ir))

section Fields
variable {p : ℕ} [Fact p.Prime]

private lemma returns {E : Type} [Field E] {x : E} {e : ℕ}
    (h : x^(p^e) = x) (t : ℕ) : x^(p^(e*t)) = x := by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.mul_succ,pow_add,pow_mul,ih,h]

private lemma period {g : (ZMod p)[X]} (ir : Irreducible g)
    (pos : 0 < g.natDegree) (j : ℕ) :
    g ∣ X^(p^j) - X ↔ g.natDegree ∣ j := by
  classical
  let : Fact (Irreducible g) := ⟨ir⟩
  let φ := AdjoinRoot.mk g
  let x := φ X
  let pb := AdjoinRoot.powerBasis ir.ne_zero
  let equiv := pb.basis.equivFun.toEquiv
  let : Fintype (AdjoinRoot g) := Fintype.ofEquiv _ equiv.symm
  have card : Fintype.card (AdjoinRoot g) = p ^ g.natDegree := by
    rw [Fintype.card_congr equiv,Fintype.card_fun,Fintype.card_fin,ZMod.card]
    rfl
  have base : x^(p^g.natDegree) = x := by rw [← card]; exact FiniteField.pow_card _
  have iffE : g ∣ X^(p^j) - X ↔ φ (X^(p^j) - X) = 0 := by
    simp only [φ,AdjoinRoot.mk_eq_zero]
  rw [iffE,map_sub,map_pow,sub_eq_zero]
  change x^(p^j) = x ↔ _
  constructor
  · intro h
    let r := j % g.natDegree
    have fix : x^(p^r) = x := by
      have e : j = g.natDegree * (j/g.natDegree) + r := by
        unfold r
        rw [Nat.add_comm, Nat.mod_add_div]
      rw [e,pow_add,pow_mul,returns base] at h
      exact h
    apply Nat.dvd_of_mod_eq_zero
    change r = 0
    by_contra hr
    have hp : 1 < p := (Fact.out : p.Prime).one_lt
    have big : 1 < p^r := one_lt_pow₀ hp hr
    have lt : p^r < p^g.natDegree :=
      pow_lt_pow_right₀ hp (Nat.mod_lt _ pos)
    let ι : ZMod p →+* AdjoinRoot g := φ.comp C
    letI : CharP (AdjoinRoot g) p := ⟨by
      intro n
      rw [← map_natCast ι,← map_zero ι,ι.injective.eq_iff,ZMod.natCast_eq_zero_iff]⟩
    have allfix (z : AdjoinRoot g) : z^(p^r) = z := by
      obtain ⟨a,rfl⟩ := AdjoinRoot.mk_surjective z
      change (φ a)^(p^r) = φ a
      induction a using Polynomial.induction_on' with
      | add a b ha hb =>
        rw [map_add,add_pow_char_pow,ha,hb]
      | monomial i c =>
        have c0 : c^(p^1) = c := by
          simpa only [pow_one,ZMod.card] using FiniteField.pow_card c
        have c1 := returns c0 r
        rw [one_mul] at c1
        rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,mul_pow,← map_pow φ (C c),← map_pow C c,c1]
        rw [pow_right_comm,show (φ X)^(p^r) = φ X from fix]
    let F : (AdjoinRoot g)[X] := X^(p^r) - X
    have degreeF : F.natDegree = p^r := by
      unfold F
      rw [natDegree_sub_eq_left_of_natDegree_lt (by simp [big]),natDegree_X_pow]
    have nz : F ≠ 0 := by intro e; rw [e,natDegree_zero] at degreeF; omega
    have sub : (Finset.univ : Finset (AdjoinRoot g)) ⊆ F.roots.toFinset := by
      intro a _
      rw [Multiset.mem_toFinset,mem_roots nz]
      simp [IsRoot,F,allfix]
    have b := (Finset.card_le_card sub).trans
      (Multiset.toFinset_card_le _ |>.trans (Polynomial.card_roots' F))
    rw [Finset.card_univ,card,degreeF] at b
    omega
  · rintro ⟨t,rfl⟩
    exact returns base t

private lemma coprimeOf {a f : (ZMod p)[X]} (ir : Irreducible f)
    (h : ¬ f ∣ a) : IsCoprime a f := by
  classical
  let g := EuclideanDomain.gcd a f
  have ga : g ∣ a := EuclideanDomain.gcd_dvd_left _ _
  obtain ⟨b,e⟩ := (show g ∣ f from EuclideanDomain.gcd_dvd_right a f)
  rcases ir.isUnit_or_isUnit e with u|u
  · obtain ⟨v,hv⟩ := u.exists_left_inv
    refine ⟨v * EuclideanDomain.gcdA a f,v * EuclideanDomain.gcdB a f,?_⟩
    calc
      _ = v * (a * EuclideanDomain.gcdA a f + f * EuclideanDomain.gcdB a f) := by ring
      _ = 1 := by rw [← EuclideanDomain.gcd_eq_gcd_ab]; exact hv
  · obtain ⟨v,hv⟩ := u.exists_left_inv
    apply False.elim
    apply h
    apply dvd_trans _ ga
    exact ⟨v,by rw [e,mul_assoc,mul_comm b v,hv,mul_one]⟩

private theorem rabin {d : ℕ} {f : (ZMod p)[X]}
    (hm : f.Monic) (hd : f.natDegree = d) (h : 0 < d) :
    Irreducible f ↔ f ∣ X ^ (p ^ d) - X ∧
      ∀ q : ℕ, q.Prime → q ∣ d → IsCoprime (X ^ (p ^ (d / q)) - X) f := by
  constructor
  · intro ir
    have ret := period ir (by omega)
    refine ⟨(ret d).mpr (by rw [hd]),?_⟩
    intro q hq dv
    apply coprimeOf ir
    rw [ret,hd]
    exact fun bad => (Nat.div_lt_self h hq.one_lt).not_ge
      (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd h dv) hq.pos) bad)
  · rintro ⟨cl,co⟩
    by_contra bad
    obtain ⟨g,dv,ir,pos,le⟩ := smallFactor hm (by omega) bad
    obtain ⟨t,eq⟩ := (period ir pos d).mp (dvd_trans dv cl)
    have nt : t ≠ 1 := by intro e; rw [e,mul_one] at eq; omega
    obtain ⟨q,hq,qt⟩ := Nat.exists_prime_and_dvd nt
    obtain ⟨b,eb⟩ := qt
    have e : d = q * (g.natDegree*b) := by rw [eq,eb]; ring
    have div : g.natDegree ∣ d/q := by
      rw [e,Nat.mul_div_cancel_left _ hq.pos]
      exact dvd_mul_right _ _
    obtain ⟨u, v, huv⟩ := co q hq ⟨_, e⟩
    exact ir.not_isUnit (isUnit_of_dvd_one (huv ▸ dvd_add
      (dvd_mul_of_dvd_right ((period ir pos _).mpr div) u)
      (dvd_mul_of_dvd_right dv v)))

private theorem primeDegree {d : ℕ} {f : (ZMod p)[X]}
    (hm : f.Monic) (hd : f.natDegree = d) (h : d.Prime) :
    Irreducible f ↔ (∀ a : ZMod p, f.eval a ≠ 0) ∧ f ∣ X ^ (p ^ d) - X := by
  constructor
  · intro ir
    exact ⟨rootFree ir (hd.symm ▸ h.one_lt),((rabin hm hd h.pos).mp ir).1⟩
  · rintro ⟨free,cl⟩
    by_contra bad
    obtain ⟨g,dv,ir,pos,le⟩ := smallFactor hm (hd.symm ▸ h.pos) bad
    have one := ((Nat.dvd_prime h).mp ((period ir pos d).mp (dvd_trans dv cl))).resolve_right
      (by omega)
    let : Fact (Irreducible g) := ⟨ir⟩
    let pb := AdjoinRoot.powerBasis ir.ne_zero
    let equiv := pb.basis.equivFun.toEquiv
    let : Fintype (AdjoinRoot g) := Fintype.ofEquiv _ equiv.symm
    have card : Fintype.card (AdjoinRoot g) = p ^ g.natDegree := by
      rw [Fintype.card_congr equiv,Fintype.card_fun,Fintype.card_fin,ZMod.card]
      rfl
    let φ := AdjoinRoot.mk g
    let ι : ZMod p →+* AdjoinRoot g := φ.comp C
    have sur : Function.Surjective ι :=
      (Fintype.bijective_iff_injective_and_card ι).mpr
        ⟨ι.injective,by rw [card,one,pow_one,ZMod.card]⟩ |>.2
    obtain ⟨a,ha⟩ := sur (φ X)
    have eq (f : (ZMod p)[X]) : φ f = ι (f.eval a) := by
      induction f using Polynomial.induction_on' with
      | add a b ha hb => rw [map_add,eval_add,map_add,ha,hb]
      | monomial i c =>
        rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,eval_mul,eval_C,eval_pow,
          eval_X,map_mul,map_pow,ha]
        rfl
    apply free a
    apply ι.injective
    rw [← eq f,map_zero]
    simpa only [φ,AdjoinRoot.mk_eq_zero] using dv

end Fields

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


private noncomputable def raw : ℕ → List ℕ
  | 0 => []
  | n+1 => ArithmeticFunction.sigma 1 (n+1)::raw n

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
    φ (sigmaPoly n p) = ev (φ X) (raw n) := by
  induction n with
  | zero => simp [initial,raw,ev]
  | succ n ih =>
    rw [recE,map_add,map_mul,ih,raw,ev]
    simp

private def exponent : List Bool → ℕ → ℕ
  | [], e => e
  | b::bs, e => exponent bs (if b then e+1 else e+e)

private def row (p : ℕ) (f a z : List ℕ) :
    List Bool → List ℕ → List (List ℕ) → Bool
  | [], b, [v,u] => check p b z &&
      check p (plus (times b v) (times f u)) (plus [1] (times [0,1] v))
  | t::ts, b, r::q::rest =>
      check p (times b (if t then a else b)) (plus r (times f q)) &&
      row p f a z ts r rest
  | _, _, _ => false

private lemma sound {p : ℕ} {x : K} (hp : (p : K) = 0) {f : List ℕ}
    (hf : ev x f = 0) (a z : List ℕ) (ts : List Bool) (b : List ℕ)
    (w : List (List ℕ)) (e : ℕ) (hb : ev x b = ev x a ^ e)
    (ok : row p f a z ts b w = true) :
    ev x z = ev x a ^ exponent ts e ∧ ev x a ^ exponent ts e ≠ x := by
  induction ts generalizing b w e with
  | nil =>
    match w with
    | [v,u] =>
      rw [row,Bool.and_eq_true] at ok
      rw [← checked x hp b z ok.1]
      rw [exponent]
      exact ⟨hb, by rw [← hb]; exact bezout hp hf b v u ok.2⟩
    | [] => simp [row] at ok
    | [_] => simp [row] at ok
    | _::_::_::_ => simp [row] at ok
  | cons t ts ih =>
    match w with
    | [] => simp [row] at ok
    | [_] => simp [row] at ok
    | r::q::rest =>
      rw [row,Bool.and_eq_true] at ok
      rw [exponent]
      refine ih r rest _ ?_ ok.2
      rw [productStep hp hf b (if t then a else b) r q ok.1]
      cases t <;> simp [hb,pow_succ,pow_add]

private def Cert (n p : ℕ) : Prop :=
  ∀ (E : Type) [Field E] (x : E), (p : E) = 0 → ev x (raw n) = 0 →
    ∀ j : ℕ, 1 ≤ j → j ≤ (n-1)/2 → x^(p^j) ≠ x

private lemma reject {p n : ℕ} [Fact p.Prime] (cert : Cert n p)
    {P : (ZMod p)[X]} (dv : P ∣ sigmaPoly n p) (irr : Irreducible P)
    (pos : 0 < P.natDegree) (hi : P.natDegree ≤ (n-1)/2) : False := by
  classical
  let : Fact (Irreducible P) := ⟨irr⟩
  let φ := AdjoinRoot.mk P
  have hz : ev (φ X) (raw n) = 0 := by
    rw [← rawEval φ]
    simpa only [φ,AdjoinRoot.mk_eq_zero] using dv
  have hp : (p : AdjoinRoot P) = 0 := by
    have hv : (p : (ZMod p)[X]) = 0 := CharP.cast_eq_zero _ p
    rw [← map_natCast φ,hv,map_zero]
  have ne := cert (AdjoinRoot P) (φ X) hp hz P.natDegree pos hi
  let pb := AdjoinRoot.powerBasis irr.ne_zero
  let equiv := pb.basis.equivFun.toEquiv
  let : Fintype (AdjoinRoot P) := Fintype.ofEquiv _ equiv.symm
  have card : Fintype.card (AdjoinRoot P) = p ^ P.natDegree := by
    rw [Fintype.card_congr equiv,Fintype.card_fun,Fintype.card_fin,ZMod.card]
    rfl
  apply ne
  rw [← card]
  exact FiniteField.pow_card _


private lemma certified {n p : ℕ} (hn : 2 ≤ n) (hp : p.Prime)
    (bound : p ≤ 2 * n ^ 2 - n + 1) (cert : Cert n p) :
    ∃ l : ℕ, l.Prime ∧ l ≤ 2 * n ^ 2 - n + 1 ∧ Irreducible (sigmaPoly n l) := by
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨p,hp,bound,?_⟩
  obtain ⟨hm,hd⟩ := shape (p := p) n (by omega)
  by_contra bad
  obtain ⟨g,dv,ir,pos,le⟩ := smallFactor hm (by omega) bad
  exact reject cert dv ir pos (by omega)

private lemma raw0 : raw 0 = [] := rfl

private lemma raw1 : raw 1 = [1] := by
  have h : ArithmeticFunction.sigma 1 1 = 1 := by
    rw [sigRange 1 (by decide)]
    decide
  rw [raw,h,raw0]

private lemma raw2 : raw 2 = [3,1] := by
  have h : ArithmeticFunction.sigma 1 2 = 3 := by
    rw [sigRange 2 (by decide)]
    decide
  rw [raw,h,raw1]

private lemma raw3 : raw 3 = [4,3,1] := by
  have h : ArithmeticFunction.sigma 1 3 = 4 := by
    rw [sigRange 3 (by decide)]
    decide
  rw [raw,h,raw2]

private def flags3 : List Bool := [false,true]
private lemma exp3 : exponent flags3 1 = 3 := by decide

private def w3_1 : List (List ℕ) := [[2],[1],[0,2],[0],[0,2],[1]]

private lemma row3_1 :
    row 3 [4,3,1] [0,1] [0,2] flags3 [0,1] w3_1 = true := by decide

private lemma cert3 : Cert 3 3 := by
  intro E inst x hp hf j hj hi
  rw [raw3] at hf
  have start : ev x [0,1] = x^(3^(0 : ℕ) : ℕ) := by simp [ev]
  have step1 := sound hp hf [0,1] [0,2] flags3 [0,1] w3_1 1
    (pow_one _).symm row3_1
  rw [exp3,start,← pow_mul,← pow_succ] at step1
  interval_cases j
  · exact step1.2

private lemma raw4 : raw 4 = [7,4,3,1] := by
  have h : ArithmeticFunction.sigma 1 4 = 7 := by
    rw [sigRange 4 (by decide)]
    decide
  rw [raw,h,raw3]

private def flags4 : List Bool := [false]
private lemma exp4 : exponent flags4 1 = 2 := by decide

private def w4_1 : List (List ℕ) := [[0,0,1],[0],[0,1],[1]]

private lemma row4_1 :
    row 2 [7,4,3,1] [0,1] [0,0,1] flags4 [0,1] w4_1 = true := by decide

private lemma cert4 : Cert 4 2 := by
  intro E inst x hp hf j hj hi
  rw [raw4] at hf
  have start : ev x [0,1] = x^(2^(0 : ℕ) : ℕ) := by simp [ev]
  have step1 := sound hp hf [0,1] [0,0,1] flags4 [0,1] w4_1 1
    (pow_one _).symm row4_1
  rw [exp4,start,← pow_mul,← pow_succ] at step1
  interval_cases j
  · exact step1.2

private lemma raw5 : raw 5 = [6,7,4,3,1] := by
  have h : ArithmeticFunction.sigma 1 5 = 6 := by
    rw [sigRange 5 (by decide)]
    decide
  rw [raw,h,raw4]

private lemma raw6 : raw 6 = [12,6,7,4,3,1] := by
  have h : ArithmeticFunction.sigma 1 6 = 12 := by
    rw [sigRange 6 (by decide)]
    decide
  rw [raw,h,raw5]

private def flags6 : List Bool := [false,false,true]
private lemma exp6 : exponent flags6 1 = 5 := by decide

private def w6_1 : List (List ℕ) := [[0,0,1],[0],[0,0,0,0,1],[0],[3,4,3,1,2],[1],[0,0,2,2,3],[3,1,1,4]]

private lemma row6_1 :
    row 5 [12,6,7,4,3,1] [0,1] [3,4,3,1,2] flags6 [0,1] w6_1 = true := by decide

private def w6_2 : List (List ℕ) := [[3,4,3,1,3],[3,1,2,4],[3,4,4,4],[3,1,4,4],[3,0,2,2,1],[3,3,3],[0,2,4,0,3],[3,3,3,2]]

private lemma row6_2 :
    row 5 [12,6,7,4,3,1] [3,4,3,1,2] [3,0,2,2,1] flags6 [3,4,3,1,2] w6_2 = true := by decide

private lemma cert6 : Cert 6 5 := by
  intro E inst x hp hf j hj hi
  rw [raw6] at hf
  have start : ev x [0,1] = x^(5^(0 : ℕ) : ℕ) := by simp [ev]
  have step1 := sound hp hf [0,1] [3,4,3,1,2] flags6 [0,1] w6_1 1
    (pow_one _).symm row6_1
  rw [exp6,start,← pow_mul,← pow_succ] at step1
  have step2 := sound hp hf [3,4,3,1,2] [3,0,2,2,1] flags6 [3,4,3,1,2] w6_2 1
    (pow_one _).symm row6_2
  rw [exp6,step1.1,← pow_mul,← pow_succ] at step2
  interval_cases j
  · exact step1.2
  · exact step2.2

private lemma raw7 : raw 7 = [8,12,6,7,4,3,1] := by
  have h : ArithmeticFunction.sigma 1 7 = 8 := by
    rw [sigRange 7 (by decide)]
    decide
  rw [raw,h,raw6]

private def flags7 : List Bool := [false,false,true,false,true]
private lemma exp7 : exponent flags7 1 = 11 := by decide

private def w7_1 : List (List ℕ) := [[0,0,1],[0],[0,0,0,0,1],[0],[0,0,0,0,0,1],[0],[9,0,7,3,1,2],[3,1,5,8,1],[6,7,10,4,6,6],[2],[8,3,10,2,0,4],[1,4,1,4,9]]

private lemma row7_1 :
    row 11 [8,12,6,7,4,3,1] [0,1] [6,7,10,4,6,6] flags7 [0,1] w7_1 = true := by decide

private def w7_2 : List (List ℕ) := [[5,0,8,7,2,7],[8,4,4,8,3],[7,9,2,3,10,10],[5,1,10,2,5],[1,1,2,8,2],[1,3,3,6,5],[0,0,10,1,8,6],[7,9,4],[2,10,2,5,1,6],[8,6,6,9,3],[6,3,7,4,2,7],[0,9,6,8,2]]

private lemma row7_2 :
    row 11 [8,12,6,7,4,3,1] [6,7,10,4,6,6] [2,10,2,5,1,6] flags7 [6,7,10,4,6,6] w7_2 = true := by decide

private def w7_3 : List (List ℕ) := [[1,3,1,2,7],[10,2,7,3,3],[10,9,6,5,4,5],[3,2,5],[7,3,5,3,6,5],[3,3,1,5,8],[10,1,10,6,10,4],[9,4,0,7,3],[4,8,3,8,5,3],[2,6,5,3,2],[10,0,6,6,4,7],[2,2,8,5,1]]

private lemma row7_3 :
    row 11 [8,12,6,7,4,3,1] [2,10,2,5,1,6] [4,8,3,8,5,3] flags7 [2,10,2,5,1,6] w7_3 = true := by decide

private lemma cert7 : Cert 7 11 := by
  intro E inst x hp hf j hj hi
  rw [raw7] at hf
  have start : ev x [0,1] = x^(11^(0 : ℕ) : ℕ) := by simp [ev]
  have step1 := sound hp hf [0,1] [6,7,10,4,6,6] flags7 [0,1] w7_1 1
    (pow_one _).symm row7_1
  rw [exp7,start,← pow_mul,← pow_succ] at step1
  have step2 := sound hp hf [6,7,10,4,6,6] [2,10,2,5,1,6] flags7 [6,7,10,4,6,6] w7_2 1
    (pow_one _).symm row7_2
  rw [exp7,step1.1,← pow_mul,← pow_succ] at step2
  have step3 := sound hp hf [2,10,2,5,1,6] [4,8,3,8,5,3] flags7 [2,10,2,5,1,6] w7_3 1
    (pow_one _).symm row7_3
  rw [exp7,step2.1,← pow_mul,← pow_succ] at step3
  interval_cases j
  · exact step1.2
  · exact step2.2
  · exact step3.2

private lemma raw8 : raw 8 = [15,8,12,6,7,4,3,1] := by
  have h : ArithmeticFunction.sigma 1 8 = 15 := by
    rw [sigRange 8 (by decide)]
    decide
  rw [raw,h,raw7]

private def flags8 : List Bool := [false,true,false,true,false,false,true]
private lemma exp8 : exponent flags8 1 = 29 := by decide

private def w8_1 : List (List ℕ) := [[0,0,1],[0],[0,0,0,1],[0],[0,0,0,0,0,0,1],[0],[14,21,17,23,22,25,26],[1],[21,24,10,6,23,7,25],[2,23,6,2,26,9],[9,14,9,22,20,10,18],[23,25,7,26,12,16],[20,10,1,17,12,6,14],[18],[1,16,10,10,23,0,19],[20,8,7,28,17,24]]

private lemma row8_1 :
    row 29 [15,8,12,6,7,4,3,1] [0,1] [20,10,1,17,12,6,14] flags8 [0,1] w8_1 = true := by decide

private def w8_2 : List (List ℕ) := [[21,20,1,14,10,3,5],[4,0,8,7,15,22],[8,13,2,1,16,16,5],[12,16,21,4,7,12],[17,11,8,6,25,2,15],[7,21,27,3,27,25],[10,13,18,17,8,27,12],[22,25,16,20,10,7],[21,6,21,20,14,13,27],[13,10,22,16,13,28],[2,10,22,4,13,0,26],[8,8,22,28,23,4],[17,7,3,20,2,23,25],[17,9,4,19,21,16],[11,8,25,5,27,11,11],[5,9,0,13,7,15]]

private lemma row8_2 :
    row 29 [15,8,12,6,7,4,3,1] [20,10,1,17,12,6,14] [17,7,3,20,2,23,25] flags8 [20,10,1,17,12,6,14] w8_2 = true := by decide

private def w8_3 : List (List ℕ) := [[0,11,23,6,7,26,2],[27,22,10,14,0,16],[4,25,18,12,26,2,28],[21,17,8,12,24,21],[19,10,10,4,26,9,17],[23,12,20,27,22,1],[3,13,23,12,14,10,9],[2,26,26,8,8,19],[7,25,13,9,13,26,2],[4,13,23,14,24,23],[4,4,1,23,8,16,5],[3,6,23,1,5,4],[10,11,22,14,20,9,21],[0,25,18,6,24,9],[25,26,14,4,5,3,18],[24,17,7,4,10,28]]

private lemma row8_3 :
    row 29 [15,8,12,6,7,4,3,1] [17,7,3,20,2,23,25] [10,11,22,14,20,9,21] flags8 [17,7,3,20,2,23,25] w8_3 = true := by decide

private lemma cert8 : Cert 8 29 := by
  intro E inst x hp hf j hj hi
  rw [raw8] at hf
  have start : ev x [0,1] = x^(29^(0 : ℕ) : ℕ) := by simp [ev]
  have step1 := sound hp hf [0,1] [20,10,1,17,12,6,14] flags8 [0,1] w8_1 1
    (pow_one _).symm row8_1
  rw [exp8,start,← pow_mul,← pow_succ] at step1
  have step2 := sound hp hf [20,10,1,17,12,6,14] [17,7,3,20,2,23,25] flags8 [20,10,1,17,12,6,14] w8_2 1
    (pow_one _).symm row8_2
  rw [exp8,step1.1,← pow_mul,← pow_succ] at step2
  have step3 := sound hp hf [17,7,3,20,2,23,25] [10,11,22,14,20,9,21] flags8 [17,7,3,20,2,23,25] w8_3 1
    (pow_one _).symm row8_3
  rw [exp8,step2.1,← pow_mul,← pow_succ] at step3
  interval_cases j
  · exact step1.2
  · exact step2.2
  · exact step3.2

private lemma raw9 : raw 9 = [13,15,8,12,6,7,4,3,1] := by
  have h : ArithmeticFunction.sigma 1 9 = 13 := by
    rw [sigRange 9 (by decide)]
    decide
  rw [raw,h,raw8]

private def flags9 : List Bool := [false]
private lemma exp9 : exponent flags9 1 = 2 := by decide

private def w9_1 : List (List ℕ) := [[0,0,1],[0],[1,1,1,1,0,0,1],[1]]

private lemma row9_1 :
    row 2 [13,15,8,12,6,7,4,3,1] [0,1] [0,0,1] flags9 [0,1] w9_1 = true := by decide

private def w9_2 : List (List ℕ) := [[0,0,0,0,1],[0],[1,0,0,1,1],[1]]

private lemma row9_2 :
    row 2 [13,15,8,12,6,7,4,3,1] [0,0,1] [0,0,0,0,1] flags9 [0,0,1] w9_2 = true := by decide

private def w9_3 : List (List ℕ) := [[1,1,0,0,0,1,0,1],[1],[1,1,1,0,1,0,1,1],[0,1,0,0,1,0,1]]

private lemma row9_3 :
    row 2 [13,15,8,12,6,7,4,3,1] [0,0,0,0,1] [1,1,0,0,0,1,0,1] flags9 [0,0,0,0,1] w9_3 = true := by decide

private def w9_4 : List (List ℕ) := [[0,0,0,0,1,1,1],[1,1,0,0,1,1,1],[0,1,0,1,1,0,1],[1,1,0,0,1]]

private lemma row9_4 :
    row 2 [13,15,8,12,6,7,4,3,1] [1,1,0,0,0,1,0,1] [0,0,0,0,1,1,1] flags9 [1,1,0,0,0,1,0,1] w9_4 = true := by decide

private lemma cert9 : Cert 9 2 := by
  intro E inst x hp hf j hj hi
  rw [raw9] at hf
  have start : ev x [0,1] = x^(2^(0 : ℕ) : ℕ) := by simp [ev]
  have step1 := sound hp hf [0,1] [0,0,1] flags9 [0,1] w9_1 1
    (pow_one _).symm row9_1
  rw [exp9,start,← pow_mul,← pow_succ] at step1
  have step2 := sound hp hf [0,0,1] [0,0,0,0,1] flags9 [0,0,1] w9_2 1
    (pow_one _).symm row9_2
  rw [exp9,step1.1,← pow_mul,← pow_succ] at step2
  have step3 := sound hp hf [0,0,0,0,1] [1,1,0,0,0,1,0,1] flags9 [0,0,0,0,1] w9_3 1
    (pow_one _).symm row9_3
  rw [exp9,step2.1,← pow_mul,← pow_succ] at step3
  have step4 := sound hp hf [1,1,0,0,0,1,0,1] [0,0,0,0,1,1,1] flags9 [1,1,0,0,0,1,0,1] w9_4 1
    (pow_one _).symm row9_4
  rw [exp9,step3.1,← pow_mul,← pow_succ] at step4
  interval_cases j
  · exact step1.2
  · exact step2.2
  · exact step3.2
  · exact step4.2

private lemma raw10 : raw 10 = [18,13,15,8,12,6,7,4,3,1] := by
  have h : ArithmeticFunction.sigma 1 10 = 18 := by
    rw [sigRange 10 (by decide)]
    decide
  rw [raw,h,raw9]

private def flags10 : List Bool := [false,false,true,false,true,false,true,false,true]
private lemma exp10 : exponent flags10 1 = 47 := by decide

private def w10_1 : List (List ℕ) := [[0,0,1],[0],[0,0,0,0,1],[0],[0,0,0,0,0,1],[0],[7,21,32,9,28,6,15,5,5],[44,1],[4,36,40,39,43,45,18,42,37],[5],[45,2,26,17,7,30,13,45,18],[1,23,3,11,36,6,35,6],[5,46,14,23,36,40,45,35,38],[18],[39,44,23,18,36,18,10,18,4],[41,17,28,2,45,31,20,34],[22,34,31,38,17,12,37,41,6],[4],[16,42,17,42,26,34,0,25,5],[4,0,28,27,26,34,17,17]]

private lemma row10_1 :
    row 47 [18,13,15,8,12,6,7,4,3,1] [0,1] [22,34,31,38,17,12,37,41,6] flags10 [0,1] w10_1 = true := by decide

private def w10_2 : List (List ℕ) := [[37,17,18,24,22,23,12,25,11],[17,2,32,4,31,30,8,36],[14,18,6,12,35,13,1,37,17],[10,46,9,7,26,32,46,27],[10,33,5,33,15,32,20,27,29],[27,1,8,40,33,46,2,8],[21,11,34,29,11,18,22,36,22],[7,31,2,23,26,33,30,42],[20,11,4,44,17,29,33,20,5],[35,22,1,11,33,10,17,38],[39,39,18,27,18,15,14,20,39],[7,12,21,5,29,20,31,25],[7,28,33,43,18,28,6,24,35],[29,44,45,25,5,5,30,46],[1,35,4,34,9,40,34,21,19],[34,24,39,37,16,13,26,3],[33,34,46,23,22,20,30,41,35],[2,10,43,36,15,46,46,20],[31,39,18,19,13,45,16,27,33],[32,0,22,3,6,13,39,20]]

private lemma row10_2 :
    row 47 [18,13,15,8,12,6,7,4,3,1] [22,34,31,38,17,12,37,41,6] [33,34,46,23,22,20,30,41,35] flags10 [22,34,31,38,17,12,37,41,6] w10_2 = true := by decide

private def w10_3 : List (List ℕ) := [[44,6,44,35,27,31,34,24,11],[45,37,20,29,22,27,41,3],[34,44,23,13,1,27,37,41,26],[43,35,32,3,7,16,24,27],[40,21,2,30,21,3,34,23,42],[34,33,45,8,15,4,6,17],[35,32,34,45,42,15,25,27,25],[6,35,43,23,37,17,24,25],[39,15,13,37,34,46,0,35,7],[15,40,3,41,41,22,3,29],[36,3,12,21,14,34,6,3,24],[12,17,25,31,10,0,14,2],[46,33,8,15,27,3,32,35,19],[6,36,36,24,28,12,26,41],[40,11,32,40,4,21,38,45,6],[37,16,5,26,45,21,12,32],[34,30,40,16,22,34,33,32,46],[14,3,22,23,45,23,16,22],[24,46,7,40,37,19,5,17,3],[20,1,43,23,27,37,6,3]]

private lemma row10_3 :
    row 47 [18,13,15,8,12,6,7,4,3,1] [33,34,46,23,22,20,30,41,35] [34,30,40,16,22,34,33,32,46] flags10 [33,34,46,23,22,20,30,41,35] w10_3 = true := by decide

private def w10_4 : List (List ℕ) := [[32,35,32,33,38,24,28,30,25],[5,19,30,6,15,27,27,1],[44,43,6,25,14,12,0,9,43],[44,25,38,42,3,32,1,14],[17,4,44,40,37,37,46,21,33],[43,11,4,41,37,23,39,4],[25,1,18,22,17,30,26,1,36],[46,3,19,5,41,17,46,8],[13,11,0,38,4,16,40,37,42],[23,42,13,21,33,5,37,11],[21,13,16,30,3,33,23,7,13],[3,13,7,36,2,42,25,25],[32,31,26,41,32,4,16,38,10],[17,9,19,45,16,43,25,34],[5,22,1,43,27,8,3,0,46],[7,23,45,45,26,31,37,6],[34,23,41,46,46,29,20,36,24],[18,33,19,27,39,18,12,1],[39,26,34,42,6,3,33,8,31],[23,25,26,2,15,8,31,8]]

private lemma row10_4 :
    row 47 [18,13,15,8,12,6,7,4,3,1] [34,30,40,16,22,34,33,32,46] [34,23,41,46,46,29,20,36,24] flags10 [34,30,40,16,22,34,33,32,46] w10_4 = true := by decide

private lemma cert10 : Cert 10 47 := by
  intro E inst x hp hf j hj hi
  rw [raw10] at hf
  have start : ev x [0,1] = x^(47^(0 : ℕ) : ℕ) := by simp [ev]
  have step1 := sound hp hf [0,1] [22,34,31,38,17,12,37,41,6] flags10 [0,1] w10_1 1
    (pow_one _).symm row10_1
  rw [exp10,start,← pow_mul,← pow_succ] at step1
  have step2 := sound hp hf [22,34,31,38,17,12,37,41,6] [33,34,46,23,22,20,30,41,35] flags10 [22,34,31,38,17,12,37,41,6] w10_2 1
    (pow_one _).symm row10_2
  rw [exp10,step1.1,← pow_mul,← pow_succ] at step2
  have step3 := sound hp hf [33,34,46,23,22,20,30,41,35] [34,30,40,16,22,34,33,32,46] flags10 [33,34,46,23,22,20,30,41,35] w10_3 1
    (pow_one _).symm row10_3
  rw [exp10,step2.1,← pow_mul,← pow_succ] at step3
  have step4 := sound hp hf [34,30,40,16,22,34,33,32,46] [34,23,41,46,46,29,20,36,24] flags10 [34,30,40,16,22,34,33,32,46] w10_4 1
    (pow_one _).symm row10_4
  rw [exp10,step3.1,← pow_mul,← pow_succ] at step4
  interval_cases j
  · exact step1.2
  · exact step2.2
  · exact step3.2
  · exact step4.2

private lemma raw11 : raw 11 = [12,18,13,15,8,12,6,7,4,3,1] := by
  have h : ArithmeticFunction.sigma 1 11 = 12 := by
    rw [sigRange 11 (by decide)]
    decide
  rw [raw,h,raw10]

private def flags11 : List Bool := [false,false,true]
private lemma exp11 : exponent flags11 1 = 5 := by decide

private def w11_1 : List (List ℕ) := [[0,0,1],[0],[0,0,0,0,1],[0],[0,0,0,0,0,1],[0],[1,4,4,4,2,2,0,2,1],[3,1,1,4]]

private lemma row11_1 :
    row 5 [12,18,13,15,8,12,6,7,4,3,1] [0,1] [0,0,0,0,0,1] flags11 [0,1] w11_1 = true := by decide

private def w11_2 : List (List ℕ) := [[3,2,2,0,2,3,4,3,1,2],[1],[0,0,0,0,0,3,2,2,0,3],[2,3,3,0,3,3,1,2,4],[1,2,2,4,4,1,1,3,2,4],[2,1,2,1,3],[1,4,4,0,2,4,2,4,1,4],[0,0,0,2,2,2,1,1,4]]

private lemma row11_2 :
    row 5 [12,18,13,15,8,12,6,7,4,3,1] [0,0,0,0,0,1] [1,2,2,4,4,1,1,3,2,4] flags11 [0,0,0,0,0,1] w11_2 = true := by decide

private def w11_3 : List (List ℕ) := [[0,3,1,3,2,0,2,0,1,4],[3,1,0,0,1,1,0,3,1],[4,3,4,3,2,1],[3,4,2,0,1,3,2,0,1],[4,2,4,4,0,1,3,2,0,1],[0,2,4,3,4],[1,3,1,0,2,0,1,0,2,2],[1,2,0,1,0,1,2,4,3]]

private lemma row11_3 :
    row 5 [12,18,13,15,8,12,6,7,4,3,1] [1,2,2,4,4,1,1,3,2,4] [4,2,4,4,0,1,3,2,0,1] flags11 [1,2,2,4,4,1,1,3,2,4] w11_3 = true := by decide

private def w11_4 : List (List ℕ) := [[1,1,1,3,1,3,0,3,1,1],[0,0,0,0,3,4,4,2,1],[1,1,1,4,1,2,1,4,1,3],[0,3,4,4,2,0,1,4,1],[1,4,3,4,0,1,3,4,2,1],[4,0,0,1,0,2,2,2,3],[2,0,4,3,3,0,1,2,3],[2,4,1,1,2,2,1,2]]

private lemma row11_4 :
    row 5 [12,18,13,15,8,12,6,7,4,3,1] [4,2,4,4,0,1,3,2,0,1] [1,4,3,4,0,1,3,4,2,1] flags11 [4,2,4,4,0,1,3,2,0,1] w11_4 = true := by decide

private def w11_5 : List (List ℕ) := [[4,0,4,4,3,3,4,4,3,2],[1,0,0,4,4,1,0,1,1],[1,3,4,4,1,2,1,2,1,3],[0,1,0,0,2,0,4,0,4],[1,4,2,1,3,1,4,3,0,1],[0,4,0,0,4,0,0,3,3],[1,4,4,3,3,3,0,3,4,3],[0,4,0,2,1,2,0,0,2]]

private lemma row11_5 :
    row 5 [12,18,13,15,8,12,6,7,4,3,1] [1,4,3,4,0,1,3,4,2,1] [1,4,2,1,3,1,4,3,0,1] flags11 [1,4,3,4,0,1,3,4,2,1] w11_5 = true := by decide

private lemma cert11 : Cert 11 5 := by
  intro E inst x hp hf j hj hi
  rw [raw11] at hf
  have start : ev x [0,1] = x^(5^(0 : ℕ) : ℕ) := by simp [ev]
  have step1 := sound hp hf [0,1] [0,0,0,0,0,1] flags11 [0,1] w11_1 1
    (pow_one _).symm row11_1
  rw [exp11,start,← pow_mul,← pow_succ] at step1
  have step2 := sound hp hf [0,0,0,0,0,1] [1,2,2,4,4,1,1,3,2,4] flags11 [0,0,0,0,0,1] w11_2 1
    (pow_one _).symm row11_2
  rw [exp11,step1.1,← pow_mul,← pow_succ] at step2
  have step3 := sound hp hf [1,2,2,4,4,1,1,3,2,4] [4,2,4,4,0,1,3,2,0,1] flags11 [1,2,2,4,4,1,1,3,2,4] w11_3 1
    (pow_one _).symm row11_3
  rw [exp11,step2.1,← pow_mul,← pow_succ] at step3
  have step4 := sound hp hf [4,2,4,4,0,1,3,2,0,1] [1,4,3,4,0,1,3,4,2,1] flags11 [4,2,4,4,0,1,3,2,0,1] w11_4 1
    (pow_one _).symm row11_4
  rw [exp11,step3.1,← pow_mul,← pow_succ] at step4
  have step5 := sound hp hf [1,4,3,4,0,1,3,4,2,1] [1,4,2,1,3,1,4,3,0,1] flags11 [1,4,3,4,0,1,3,4,2,1] w11_5 1
    (pow_one _).symm row11_5
  rw [exp11,step4.1,← pow_mul,← pow_succ] at step5
  interval_cases j
  · exact step1.2
  · exact step2.2
  · exact step3.2
  · exact step4.2
  · exact step5.2

private lemma raw12 : raw 12 = [28,12,18,13,15,8,12,6,7,4,3,1] := by
  have h : ArithmeticFunction.sigma 1 12 = 28 := by
    rw [sigRange 12 (by decide)]
    decide
  rw [raw,h,raw11]

private def flags12 : List Bool := [false,true,false,true,false,true,false,true]
private lemma exp12 : exponent flags12 1 = 31 := by decide

private def w12_1 : List (List ℕ) := [[0,0,1],[0],[0,0,0,1],[0],[0,0,0,0,0,0,1],[0],[0,0,0,0,0,0,0,1],[0],[1,11,18,17,3,26,19,9,6,11,25],[21,5,28,1],[13,11,26,3,14,20,5,24,20,30,29],[25],[28,9,24,29,12,23,24,11,18,8,12],[15,9,13,26,14,2,19,22,23,4],[5,8,10,23,4,9,3,14,20,1,3],[12],[1,4,14,18,23,22,16,5,21,16,22],[22,4,29,9,21,9,25,12,4,27]]

private lemma row12_1 :
    row 31 [28,12,18,13,15,8,12,6,7,4,3,1] [0,1] [5,8,10,23,4,9,3,14,20,1,3] flags12 [0,1] w12_1 = true := by decide

private def w12_2 : List (List ℕ) := [[4,2,19,26,29,14,20,21,14,26],[24,8,14,4,2,7,11,24,10,9],[23,28,20,29,29,27,24,1,22,13,25],[1,20,1,17,15,13,8,20,16],[7,17,10,18,18,29,10,14,6,15,1],[12,17,30,20,14,0,15,26,15,5],[15,18,18,14,1,29,3,18,21,5,11],[14,15,13,30,10,8,0,23,6,3],[11,5,5,15,17,23,5,5,30,26,10],[1,22,4,8,0,5,4,18,26,28],[0,9,0,29,27,28,8,0,15,22,11],[23,16,30,0,8,8,21,16,29,30],[10,30,25,6,13,6,3,11,15,20,24],[24,13,12,15,25,25,17,29,28,28],[1,25,28,18,12,3,4,28,6,14],[25,11,7,17,5,21,27,2,23,10],[25,3,13,19,10,4,3,13,16,2,17],[8,16,12,2,26,23,7,26,10]]

private lemma row12_2 :
    row 31 [28,12,18,13,15,8,12,6,7,4,3,1] [5,8,10,23,4,9,3,14,20,1,3] [1,25,28,18,12,3,4,28,6,14] flags12 [5,8,10,23,4,9,3,14,20,1,3] w12_2 = true := by decide

private def w12_3 : List (List ℕ) := [[18,24,23,16,19,2,2,13,2,17,27],[16,14,5,10,30,25,14,10],[1,26,2,28,14,3,4,6,15,28,13],[15,14,19,5,14,29,26,10,6],[23,9,25,22,17,22,14,25,7,11,5],[28,15,20,18,10,27,13,21,4,14],[17,4,15,19,14,4,11,6,19,26,25],[29,26,16,28,26,28,9,5,8],[5,13,28,26,6,20,19,15,18,28,2],[19,4,26,5,6,23,8,14,14,5],[12,2,5,10,15,22,7,11,19,20,28],[23,26,7,28,5,27,24,10,28],[26,0,18,11,20,21,26,1,15,29,25],[2,23,17,18,4,13,14,9,8,9],[10,6,14,27,4,4,1,4,13,20,8],[5,12,20,28,2,20,19,2,9],[0,19,14,12,1,5,27,9,17,15,3],[10,0,4,15,1,2,22,7,16,7]]

private lemma row12_3 :
    row 31 [28,12,18,13,15,8,12,6,7,4,3,1] [1,25,28,18,12,3,4,28,6,14] [10,6,14,27,4,4,1,4,13,20,8] flags12 [1,25,28,18,12,3,4,28,6,14] w12_3 = true := by decide

private def w12_4 : List (List ℕ) := [[20,1,18,13,6,30,17,9,30,27,23],[25,19,13,22,10,2,30,30,4,2],[22,30,0,1,29,30,8,15,1,9,19],[13,29,18,18,8,14,7,2,0,29],[3,20,7,8,29,15,29,29,17,4,26],[5,0,1,24,22,20,5,30,3,20],[16,26,29,11,12,14,29,23,7,21,28],[16,0,18,15,26,8,25,0,21,22],[22,10,8,5,21,16,22,12,20,23,14],[15,3,4,18,26,9,6,16,2,9],[10,29,11,11,25,21,17,14,4,21,12],[23,14,7,0,10,27,17,1,4,19],[20,25,3,9,4,13,10,17,0,19,12],[25,8,5,7,6,1,4,24,10,20],[16,9,10,7,5,9,15,27,25,0,18],[11,27,24,27,15,3,9,26,11,3],[16,3,6,18,27,4,8,6,21,21,23],[23,6,28,4,23,22,11,2,27,20]]

private lemma row12_4 :
    row 31 [28,12,18,13,15,8,12,6,7,4,3,1] [10,6,14,27,4,4,1,4,13,20,8] [16,9,10,7,5,9,15,27,25,0,18] flags12 [10,6,14,27,4,4,1,4,13,20,8] w12_4 = true := by decide

private def w12_5 : List (List ℕ) := [[30,16,22,17,23,9,10,7,11,15,18],[28,11,3,29,25,30,23,9,20,14],[3,12,18,1,28,20,12,11,10,11,18],[27,9,11,18,18,20,5,1,11,14],[29,7,15,6,4,28,28,12,16,13,18],[17,5,12,18,18,15,21,14,13,14],[29,12,10,29,7,24,0,11,13,9,13],[10,23,30,19,6,20,29,13,6,14],[6,27,12,9,27,4,17,10,16,3,3],[11,7,22,5,11,28,14,4,6,14],[2,21,27,3,6,24,17,3,16,14,26],[10,9,2,1,9,0,0,6,16,23],[1,7,8,2,25,17,10,24,4,25,19],[30,22,5,4,17,5,11,23,2,25],[16,21,3,3,1,13,3,14,0,24,26],[0,8,28,18,29,29,30,8,13,1],[8,10,0,10,26,29,28,3,4,13,14],[1,28,17,12,19,17,1,3,15,8]]

private lemma row12_5 :
    row 31 [28,12,18,13,15,8,12,6,7,4,3,1] [16,9,10,7,5,9,15,27,25,0,18] [16,21,3,3,1,13,3,14,0,24,26] flags12 [16,9,10,7,5,9,15,27,25,0,18] w12_5 = true := by decide

private lemma cert12 : Cert 12 31 := by
  intro E inst x hp hf j hj hi
  rw [raw12] at hf
  have start : ev x [0,1] = x^(31^(0 : ℕ) : ℕ) := by simp [ev]
  have step1 := sound hp hf [0,1] [5,8,10,23,4,9,3,14,20,1,3] flags12 [0,1] w12_1 1
    (pow_one _).symm row12_1
  rw [exp12,start,← pow_mul,← pow_succ] at step1
  have step2 := sound hp hf [5,8,10,23,4,9,3,14,20,1,3] [1,25,28,18,12,3,4,28,6,14] flags12 [5,8,10,23,4,9,3,14,20,1,3] w12_2 1
    (pow_one _).symm row12_2
  rw [exp12,step1.1,← pow_mul,← pow_succ] at step2
  have step3 := sound hp hf [1,25,28,18,12,3,4,28,6,14] [10,6,14,27,4,4,1,4,13,20,8] flags12 [1,25,28,18,12,3,4,28,6,14] w12_3 1
    (pow_one _).symm row12_3
  rw [exp12,step2.1,← pow_mul,← pow_succ] at step3
  have step4 := sound hp hf [10,6,14,27,4,4,1,4,13,20,8] [16,9,10,7,5,9,15,27,25,0,18] flags12 [10,6,14,27,4,4,1,4,13,20,8] w12_4 1
    (pow_one _).symm row12_4
  rw [exp12,step3.1,← pow_mul,← pow_succ] at step4
  have step5 := sound hp hf [16,9,10,7,5,9,15,27,25,0,18] [16,21,3,3,1,13,3,14,0,24,26] flags12 [16,9,10,7,5,9,15,27,25,0,18] w12_5 1
    (pow_one _).symm row12_5
  rw [exp12,step4.1,← pow_mul,← pow_succ] at step5
  interval_cases j
  · exact step1.2
  · exact step2.2
  · exact step3.2
  · exact step4.2
  · exact step5.2

private lemma raw13 : raw 13 = [14,28,12,18,13,15,8,12,6,7,4,3,1] := by
  have h : ArithmeticFunction.sigma 1 13 = 14 := by
    rw [sigRange 13 (by decide)]
    decide
  rw [raw,h,raw12]

private def flags13 : List Bool := [false,true,false,false,true]
private lemma exp13 : exponent flags13 1 = 13 := by decide

private def w13_1 : List (List ℕ) := [[0,0,1],[0],[0,0,0,1],[0],[0,0,0,0,0,0,1],[0],[12,11,1,8,0,11,5,1,7,6,9,10],[1],[3,5,8,3,8,6,9,2,6,2,5,5],[10],[10,8,7,11,11,9,4,8,6,10,11,6],[10,7,6,11,11,12,8,10,1,5,9]]

private lemma row13_1 :
    row 13 [14,28,12,18,13,15,8,12,6,7,4,3,1] [0,1] [3,5,8,3,8,6,9,2,6,2,5,5] flags13 [0,1] w13_1 = true := by decide

private def w13_2 : List (List ℕ) := [[2,4,10,6,7,3,8,4,1,3,12],[7,12,7,3,11,2,12,10,7,1,12],[6,1,10,7,5,3,0,1,10,1,7,2],[0,8,1,1,9,11,6,2,12,8],[9,11,2,9,7,1,9,10,1,0,10,4],[1,12,5,1,6,4,3,8,2,3,4],[4,12,10,12,6,10,3,5,2,4,7,2],[12,6,4,2,6,1,7,0,5,6,3],[12,5,2,10,5,0,10,9,2,6,6,10],[0,12,5,4,2,8,3,4,0,2,10],[12,10,0,8,10,6,12,2,6,9,12,4],[0,1,12,1,5,0,0,5,7,2,12]]

private lemma row13_2 :
    row 13 [14,28,12,18,13,15,8,12,6,7,4,3,1] [3,5,8,3,8,6,9,2,6,2,5,5] [12,5,2,10,5,0,10,9,2,6,6,10] flags13 [3,5,8,3,8,6,9,2,6,2,5,5] w13_2 = true := by decide

private def w13_3 : List (List ℕ) := [[0,6,6,9,9,11,7,11,5,7,11,7],[1,8,0,7,5,9,8,11,10,2,9],[5,12,0,6,11,8,7,12,12,6,5,4],[8,5,9,0,3,2,0,10,7,7,5],[0,3,8,9,4,3,3,7,8,8,12,1],[12,2,1,4,12,6,6,3,7,5,3],[6,10,3,10,6,3,7,11,11,0,1,2],[7,2,9,0,7,1,10,7,2,8,1],[10,10,4,10,10,4,1,10,6,12,0,2],[10,3,7,1,4,9,11,2,0,1,7],[11,10,11,6,12,6,7,1,12,9,4,7],[8,6,12,10,2,4,8,6,8,8,12]]

private lemma row13_3 :
    row 13 [14,28,12,18,13,15,8,12,6,7,4,3,1] [12,5,2,10,5,0,10,9,2,6,6,10] [10,10,4,10,10,4,1,10,6,12,0,2] flags13 [12,5,2,10,5,0,10,9,2,6,6,10] w13_3 = true := by decide

private def w13_4 : List (List ℕ) := [[5,3,4,0,12,5,4,10,1,12,9,11],[4,7,10,0,2,7,10,9,3,1,4],[9,11,7,4,8,3,1,8,0,8,12,8],[2,0,7,9,2,2,1,7,4,4,9],[12,9,9,3,9,12,9,11,0,10,5,10],[4,12,10,0,1,6,6,8,3,0,12],[4,12,3,5,1,5,8,1,10,9,11,10],[10,2,1,10,9,11,6,4,9,8,9],[11,2,6,2,8,6,6,10,2,1,4],[3,9,2,0,12,5,12,7,3,1,7],[8,3,12,8,7,2,8,12,4,10,3,6],[4,3,10,11,6,2,2,9,2,2]]

private lemma row13_4 :
    row 13 [14,28,12,18,13,15,8,12,6,7,4,3,1] [10,10,4,10,10,4,1,10,6,12,0,2] [11,2,6,2,8,6,6,10,2,1,4] flags13 [10,10,4,10,10,4,1,10,6,12,0,2] w13_4 = true := by decide

private def w13_5 : List (List ℕ) := [[5,10,3,3,7,7,3,12,3,9,11,5],[12,10,8,12,4,4,8,12,3],[11,9,9,10,3,10,7,0,0,11,7,11],[5,10,7,5,1,4,6,10,2,7],[2,6,7,5,7,1,9,12,4,5,7,9],[2,6,2,5,9,10,12,11,5,12,4],[8,4,11,12,6,0,6,0,0,6,12,10],[9,2,6,11,1,2,5,0,10,0,3],[1,6,7,5,4,11,0,3,1,9,8,12],[9,10,3,5,11,8,8,4,3,1],[7,1,12,11,12,2,2,6,4,6,6,5],[7,2,2,6,4,6,4,3,1,3,5]]

private lemma row13_5 :
    row 13 [14,28,12,18,13,15,8,12,6,7,4,3,1] [11,2,6,2,8,6,6,10,2,1,4] [1,6,7,5,4,11,0,3,1,9,8,12] flags13 [11,2,6,2,8,6,6,10,2,1,4] w13_5 = true := by decide

private def w13_6 : List (List ℕ) := [[5,11,12,2,6,3,6,12,4,5,6,9],[9,9,3,11,8,8,2,5,8,7,1],[3,10,12,6,7,9,2,7,0,12,1,10],[2,1,10,11,10,10,4,4,11,2,4],[5,6,7,8,1,8,1,7,10,3,4],[4,7,12,10,2,8,12,0,5,6,9],[10,9,7,4,12,11,7,0,10,6,8,2],[2,8,7,1,4,4,6,2,3],[0,7,5,11,3,0,7,7,0,8,12,6],[10,3,0,10,2,5,10,9,3,1,11],[10,8,12,11,3,3,5,3,12,0,2,9],[1,3,1,8,12,8,7,10,7,3,11]]

private lemma row13_6 :
    row 13 [14,28,12,18,13,15,8,12,6,7,4,3,1] [1,6,7,5,4,11,0,3,1,9,8,12] [0,7,5,11,3,0,7,7,0,8,12,6] flags13 [1,6,7,5,4,11,0,3,1,9,8,12] w13_6 = true := by decide

private lemma cert13 : Cert 13 13 := by
  intro E inst x hp hf j hj hi
  rw [raw13] at hf
  have start : ev x [0,1] = x^(13^(0 : ℕ) : ℕ) := by simp [ev]
  have step1 := sound hp hf [0,1] [3,5,8,3,8,6,9,2,6,2,5,5] flags13 [0,1] w13_1 1
    (pow_one _).symm row13_1
  rw [exp13,start,← pow_mul,← pow_succ] at step1
  have step2 := sound hp hf [3,5,8,3,8,6,9,2,6,2,5,5] [12,5,2,10,5,0,10,9,2,6,6,10] flags13 [3,5,8,3,8,6,9,2,6,2,5,5] w13_2 1
    (pow_one _).symm row13_2
  rw [exp13,step1.1,← pow_mul,← pow_succ] at step2
  have step3 := sound hp hf [12,5,2,10,5,0,10,9,2,6,6,10] [10,10,4,10,10,4,1,10,6,12,0,2] flags13 [12,5,2,10,5,0,10,9,2,6,6,10] w13_3 1
    (pow_one _).symm row13_3
  rw [exp13,step2.1,← pow_mul,← pow_succ] at step3
  have step4 := sound hp hf [10,10,4,10,10,4,1,10,6,12,0,2] [11,2,6,2,8,6,6,10,2,1,4] flags13 [10,10,4,10,10,4,1,10,6,12,0,2] w13_4 1
    (pow_one _).symm row13_4
  rw [exp13,step3.1,← pow_mul,← pow_succ] at step4
  have step5 := sound hp hf [11,2,6,2,8,6,6,10,2,1,4] [1,6,7,5,4,11,0,3,1,9,8,12] flags13 [11,2,6,2,8,6,6,10,2,1,4] w13_5 1
    (pow_one _).symm row13_5
  rw [exp13,step4.1,← pow_mul,← pow_succ] at step5
  have step6 := sound hp hf [1,6,7,5,4,11,0,3,1,9,8,12] [0,7,5,11,3,0,7,7,0,8,12,6] flags13 [1,6,7,5,4,11,0,3,1,9,8,12] w13_6 1
    (pow_one _).symm row13_6
  rw [exp13,step5.1,← pow_mul,← pow_succ] at step6
  interval_cases j
  · exact step1.2
  · exact step2.2
  · exact step3.2
  · exact step4.2
  · exact step5.2
  · exact step6.2

private lemma raw14 : raw 14 = [24,14,28,12,18,13,15,8,12,6,7,4,3,1] := by
  have h : ArithmeticFunction.sigma 1 14 = 24 := by
    rw [sigRange 14 (by decide)]
    decide
  rw [raw,h,raw13]

private def flags14 : List Bool := [false,false,true,false,true,false,true,false,true,false,false,true,false,true]
private lemma exp14 : exponent flags14 1 = 379 := by decide

private def w14_1 : List (List ℕ) := [[0,0,1],[0],[0,0,0,0,1],[0],[0,0,0,0,0,1],[0],[0,0,0,0,0,0,0,0,0,0,1],[0],[0,0,0,0,0,0,0,0,0,0,0,1],[0],[283,124,257,266,1,200,187,274,368,29,73,73,209],[4,182,368,160,315,25,369,5,376,1],[290,10,336,23,294,316,97,31,40,251,82,374,204],[209],[173,221,368,75,101,13,109,48,326,191,325,10,356],[7,181,194,268,244,222,49,265,23,194,77,305],[173,116,107,265,110,21,358,293,324,85,352,38,79],[356],[329,23,40,271,280,92,361,8,226,140,86,337,376],[349,315,121,204,254,216,230,2,340,138,167,177],[336,48,74,89,138,184,282,89,293,2,308,314,374],[27,297,295,133,276,269,146,56,353,158,225,9],[120,27,188,134,179,203,259,322,149,323,37,328,329],[374],[147,216,51,206,302,69,307,277,154,130,234,224,168],[357,337,95,243,115,274,88,288,317,270,253,226],[137,69,60,309,214,13,202,100,156,283,91,320,99],[168],[143,101,3,13,350,22,193,222,370,245,115,369,276],[226,134,87,125,230,256,92,232,247,351,327,343]]

private lemma row14_1 :
    row 379 [24,14,28,12,18,13,15,8,12,6,7,4,3,1] [0,1] [137,69,60,309,214,13,202,100,156,283,91,320,99] flags14 [0,1] w14_1 = true := by decide

private def w14_2 : List (List ℕ) := [[198,31,140,279,350,378,367,269,156,279,145,362,141],[0,139,149,280,285,152,207,22,235,188,226,326],[290,313,150,128,128,123,226,180,299,372,272,339,98],[137,308,283,40,317,143,20,350,311,334,372,173],[301,183,3,149,218,230,368,147,115,71,294,342,336],[269,24,195,295,187,113,137,312,177,347,189,227],[54,357,186,118,202,26,138,237,239,68,322,27,286],[346,94,199,158,169,341,45,59,371,40,288,333],[73,289,231,20,92,219,63,166,127,126,152,248,44],[321,162,39,149,150,140,199,105,198,198,155,268],[246,44,268,351,186,66,28,62,185,250,181,225,153],[196,347,353,303,216,160,229,206,112,138,98,41],[152,246,357,302,134,93,220,4,32,91,197,270,32],[103,288,247,217,106,345,63,76,207,361,22,366],[275,243,339,210,322,15,347,360,298,170,210,350,177],[209,252,85,75,300,300,202,373,60,130,185,266],[174,53,289,377,166,249,111,191,368,283,278,114,259],[315,81,352,274,199,178,260,284,121,163,63,89],[148,290,116,8,162,375,212,300,368,257,333,166,217],[371,161,286,170,295,318,181,16,148,300,313,377],[294,354,96,280,361,113,207,327,129,153,310,211,313],[174,81,101,218,347,323,147,194,341,375,134,93],[304,211,354,184,37,85,130,195,175,148,156,83,230],[118,88,202,225,309,304,238,357,225,345,42,288],[235,179,245,351,50,198,231,188,5,51,328,294,325],[193,93,332,129,116,101,364,78,122,72,2,219],[189,151,68,218,186,36,271,119,347,353,114,144,351],[165,221,313,201,24,351,9,336,291,306,197,339],[24,378,78,272,255,306,294,224,48,374,360,169,252],[269,1,115,332,54,104,67,37,25,173,336,234]]

private lemma row14_2 :
    row 379 [24,14,28,12,18,13,15,8,12,6,7,4,3,1] [137,69,60,309,214,13,202,100,156,283,91,320,99] [189,151,68,218,186,36,271,119,347,353,114,144,351] flags14 [137,69,60,309,214,13,202,100,156,283,91,320,99] w14_2 = true := by decide

private def w14_3 : List (List ℕ) := [[95,307,261,313,377,175,225,361,100,29,9,220,88],[0,202,250,152,236,212,10,257,301,16,196,26],[43,37,39,139,95,308,131,352,217,122,113,318,21],[90,55,138,69,139,197,110,66,286,211,328,164],[65,58,40,32,184,372,299,367,200,323,149,84,90],[178,203,334,208,196,255,52,244,265,219,53,170],[43,19,168,29,72,119,204,211,136,144,283,158,198],[269,267,354,13,17,184,258,249,21,212,295,141],[322,186,57,322,194,40,192,329,235,166,307,215,120],[341,24,329,110,360,292,212,335,322,330,167,141],[292,16,131,111,353,199,45,331,337,350,65,74,92],[139,77,216,280,0,170,328,299,40,342,62,377],[25,160,71,125,292,0,359,227,265,130,27,48,132],[135,267,159,208,19,84,354,214,89,204,333,77],[335,43,272,377,285,80,137,303,140,242,278,51,246],[170,185,139,162,291,370,42,259,66,170,195,369],[355,226,30,249,235,257,210,287,262,299,326,216,31],[223,96,186,270,368,176,356,55,359,328,84,313],[255,201,373,273,198,350,208,272,252,318,346,180,240],[345,49,374,350,293,261,374,297,198,40,276,203],[195,49,265,271,143,187,86,377,316,66,311,12,13],[143,1,272,10,149,285,313,57,140,259,12,371],[346,309,177,332,46,111,25,217,362,371,26,306,181],[21,119,146,94,309,319,230,102,149,202,354,15],[275,64,20,5,198,105,84,161,119,187,96,138,269],[255,199,61,12,81,371,100,130,237,104,361,167],[302,4,160,120,108,342,312,99,252,67,312,51,210],[337,253,255,32,328,255,48,52,281,324,239,48],[336,161,120,357,171,340,25,304,96,320,156,358,124],[20,226,70,226,267,296,259,287,364,350,27,111]]

private lemma row14_3 :
    row 379 [24,14,28,12,18,13,15,8,12,6,7,4,3,1] [189,151,68,218,186,36,271,119,347,353,114,144,351] [302,4,160,120,108,342,312,99,252,67,312,51,210] flags14 [189,151,68,218,186,36,271,119,347,353,114,144,351] w14_3 = true := by decide

private def w14_4 : List (List ℕ) := [[368,336,41,146,170,265,317,68,341,10,332,212,226],[58,116,274,248,125,313,124,137,140,325,167,136],[290,355,294,48,136,353,114,63,19,83,57,329,269],[293,59,330,99,162,349,109,44,100,325,204,290],[275,173,263,36,168,352,297,218,198,116,333,235,119],[53,103,111,372,219,82,132,116,44,27,130,19],[96,368,174,60,313,45,7,43,376,332,140,16,372],[194,204,368,306,66,221,269,334,206,352,182,138],[373,3,242,158,368,235,326,224,198,117,155,131,229],[166,207,166,289,332,301,121,326,93,303,212,46],[113,256,308,96,367,142,102,328,47,164,220,32,80],[360,220,92,182,313,80,236,371,241,191,78,139],[341,266,155,192,272,265,362,340,92,232,360,179,59],[97,330,80,74,5,128,214,274,371,80,195,124],[242,143,27,85,97,87,57,338,376,42,44,78,159],[208,120,138,210,39,163,340,122,82,135,67,70],[141,319,330,33,286,52,46,357,278,133,175,121,121],[181,347,2,355,351,13,114,145,106,161,119,38],[89,123,16,62,329,188,347,49,143,1,42,369,20],[193,109,106,92,347,337,132,97,208,281,140,239],[7,267,47,110,339,324,323,199,350,89,62,216,199],[235,85,297,103,157,226,119,170,367,53,295,21],[335,124,284,172,208,194,364,376,365,316,204,152,86],[311,16,267,59,220,341,136,255,228,66,254,100],[323,378,50,275,254,293,124,262,353,278,356,37,293],[83,176,61,352,148,244,88,209,68,64,166,195],[125,145,155,0,348,32,135,178,365,0,43,103,171],[285,169,55,31,144,332,324,168,17,149,335,132],[119,18,347,45,136,94,315,126,182,233,12,214,27],[233,67,132,154,367,222,99,147,228,49,248,310]]

private lemma row14_4 :
    row 379 [24,14,28,12,18,13,15,8,12,6,7,4,3,1] [302,4,160,120,108,342,312,99,252,67,312,51,210] [125,145,155,0,348,32,135,178,365,0,43,103,171] flags14 [302,4,160,120,108,342,312,99,252,67,312,51,210] w14_4 = true := by decide

private def w14_5 : List (List ℕ) := [[366,241,198,314,173,289,262,327,161,16,49,186,191],[241,207,296,125,0,283,6,182,69,275,184,58],[156,8,104,318,199,89,362,176,29,325,264,117,199],[269,87,368,172,226,347,244,256,5,202,267,97],[281,288,339,122,366,226,261,77,38,251,229,96,247],[27,230,107,313,238,147,46,163,259,306,194,298],[227,90,366,231,353,74,232,257,316,309,72,272,363],[217,297,309,36,72,249,202,226,256,107,79,369],[15,110,176,122,186,154,320,248,143,340,31,96,297],[171,362,166,117,162,243,34,194,51,141,12,296],[275,353,63,2,276,239,98,261,310,307,182,344,278],[219,74,186,356,267,312,362,233,286,88,89,281],[194,216,165,110,349,35,276,52,282,311,65,202,24],[303,377,214,213,18,95,266,206,26,6,178,163],[257,255,122,307,195,25,43,260,64,165,205,161,341],[152,187,151,358,39,25,180,374,269,282,9,197],[351,53,122,232,42,100,342,65,287,293,214,205,298],[29,35,176,120,57,265,145,8,241,102,284,324],[205,129,261,217,96,189,122,173,361,189,147,5,52],[261,303,193,292,200,54,320,162,299,320,167,118],[165,64,229,174,196,273,141,280,313,376,118,243,323],[165,273,306,20,189,82,295,190,17,364,367,51],[141,172,102,127,246,140,137,65,319,88,353,7,315],[285,4,253,287,249,318,340,296,102,127,83,278],[188,248,247,154,221,310,320,363,254,293,369,203,39],[331,270,377,5,377,25,220,272,263,15,81,306],[77,108,72,345,105,362,206,369,259,237,329,186,3],[139,289,270,96,362,109,89,203,96,187,152,226],[264,310,338,64,334,36,233,67,99,295,251,229,318],[369,203,330,371,71,359,80,97,337,236,256,183]]

private lemma row14_5 :
    row 379 [24,14,28,12,18,13,15,8,12,6,7,4,3,1] [125,145,155,0,348,32,135,178,365,0,43,103,171] [77,108,72,345,105,362,206,369,259,237,329,186,3] flags14 [125,145,155,0,348,32,135,178,365,0,43,103,171] w14_5 = true := by decide

private def w14_6 : List (List ℕ) := [[36,70,14,150,141,125,251,336,47,126,214,26,330],[135,106,128,63,127,73,50,339,261,294,331,9],[312,303,374,287,333,67,78,323,299,175,339,336,297],[41,284,175,50,144,273,323,180,178,111,103,127],[218,105,87,115,77,183,292,363,129,291,236,225,146],[76,85,215,182,10,137,341,283,201,342,138,133],[279,38,67,52,124,338,90,64,258,241,234,24,39],[342,222,340,167,164,342,363,71,203,213,236,92],[310,136,108,368,240,91,347,355,137,92,271,258,195],[140,311,321,57,137,168,71,18,28,15,153,117],[182,190,292,365,368,376,326,270,114,240,324,263,199],[175,245,201,134,263,51,249,364,108,258,189,125],[10,8,120,117,276,180,211,83,239,346,262,213,304],[15,93,145,223,352,259,205,111,179,10,7,218],[13,138,51,19,265,299,205,126,108,4,302,312,324],[51,287,300,352,302,196,36,340,224,47,66,319],[294,340,242,238,30,352,216,335,93,20,249,120,214],[140,58,190,96,95,187,38,225,51,59,297,214],[270,244,193,239,297,335,229,152,8,16,109,344,76],[274,201,273,319,268,299,224,47,355,308,5,316],[178,286,62,181,30,64,238,165,321,249,242,367,21],[156,239,372,114,149,230,206,324,325,98,92,91],[121,315,258,153,25,264,269,18,96,328,364,13,162],[266,208,251,337,250,345,347,240,29,172,270,63],[194,373,345,47,101,313,109,47,336,63,159,31,100],[144,250,91,206,309,36,108,61,234,193,143,93],[116,366,300,322,134,74,177,153,178,309,59,222,352],[207,244,18,193,69,122,158,141,314,103,359,300],[211,39,73,94,293,171,276,141,146,355,165,350,262],[133,236,119,375,187,283,299,173,139,333,179,252]]

private lemma row14_6 :
    row 379 [24,14,28,12,18,13,15,8,12,6,7,4,3,1] [77,108,72,345,105,362,206,369,259,237,329,186,3] [116,366,300,322,134,74,177,153,178,309,59,222,352] flags14 [77,108,72,345,105,362,206,369,259,237,329,186,3] w14_6 = true := by decide

private lemma cert14 : Cert 14 379 := by
  intro E inst x hp hf j hj hi
  rw [raw14] at hf
  have start : ev x [0,1] = x^(379^(0 : ℕ) : ℕ) := by simp [ev]
  have step1 := sound hp hf [0,1] [137,69,60,309,214,13,202,100,156,283,91,320,99] flags14 [0,1] w14_1 1
    (pow_one _).symm row14_1
  rw [exp14,start,← pow_mul,← pow_succ] at step1
  have step2 := sound hp hf [137,69,60,309,214,13,202,100,156,283,91,320,99] [189,151,68,218,186,36,271,119,347,353,114,144,351] flags14 [137,69,60,309,214,13,202,100,156,283,91,320,99] w14_2 1
    (pow_one _).symm row14_2
  rw [exp14,step1.1,← pow_mul,← pow_succ] at step2
  have step3 := sound hp hf [189,151,68,218,186,36,271,119,347,353,114,144,351] [302,4,160,120,108,342,312,99,252,67,312,51,210] flags14 [189,151,68,218,186,36,271,119,347,353,114,144,351] w14_3 1
    (pow_one _).symm row14_3
  rw [exp14,step2.1,← pow_mul,← pow_succ] at step3
  have step4 := sound hp hf [302,4,160,120,108,342,312,99,252,67,312,51,210] [125,145,155,0,348,32,135,178,365,0,43,103,171] flags14 [302,4,160,120,108,342,312,99,252,67,312,51,210] w14_4 1
    (pow_one _).symm row14_4
  rw [exp14,step3.1,← pow_mul,← pow_succ] at step4
  have step5 := sound hp hf [125,145,155,0,348,32,135,178,365,0,43,103,171] [77,108,72,345,105,362,206,369,259,237,329,186,3] flags14 [125,145,155,0,348,32,135,178,365,0,43,103,171] w14_5 1
    (pow_one _).symm row14_5
  rw [exp14,step4.1,← pow_mul,← pow_succ] at step5
  have step6 := sound hp hf [77,108,72,345,105,362,206,369,259,237,329,186,3] [116,366,300,322,134,74,177,153,178,309,59,222,352] flags14 [77,108,72,345,105,362,206,369,259,237,329,186,3] w14_6 1
    (pow_one _).symm row14_6
  rw [exp14,step5.1,← pow_mul,← pow_succ] at step6
  interval_cases j
  · exact step1.2
  · exact step2.2
  · exact step3.2
  · exact step4.2
  · exact step5.2
  · exact step6.2

private lemma raw15 : raw 15 = [24,24,14,28,12,18,13,15,8,12,6,7,4,3,1] := by
  have h : ArithmeticFunction.sigma 1 15 = 24 := by
    rw [sigRange 15 (by decide)]
    decide
  rw [raw,h,raw14]

private def flags15 : List Bool := [false,false,false,true,false,false,true]
private lemma exp15 : exponent flags15 1 = 37 := by decide

private def w15_1 : List (List ℕ) := [[0,0,1],[0],[0,0,0,0,1],[0],[0,0,0,0,0,0,0,0,1],[0],[0,0,0,0,0,0,0,0,0,1],[0],[29,10,29,21,32,29,13,6,1,22,36,19,5,10],[25,27,5,34,1],[12,6,16,8,20,23,22,19,3,27,21,24,28,1],[33,31,11,7,9,11,30,16,32,9,13,22,26],[13,25,29,25,33,2,10,7,11,28,21,14,20,25],[1],[36,28,10,1,26,10,13,33,31,20,11,34,28,16],[16,13,21,5,11,5,12,26,27,10,18,32,7]]

private lemma row15_1 :
    row 37 [24,24,14,28,12,18,13,15,8,12,6,7,4,3,1] [0,1] [13,25,29,25,33,2,10,7,11,28,21,14,20,25] flags15 [0,1] w15_1 = true := by decide

private def w15_2 : List (List ℕ) := [[9,35,14,14,29,17,14,3,31,8,25,5,33,15],[19,2,33,9,23,7,24,14,36,20,4,13,33],[2,30,32,22,19,18,15,0,28,21,32,17,26,5],[11,14,29,22,20,31,33,26,3,26,23,19,3],[7,4,29,36,4,12,20,5,11,24,19,32,34,14],[23,25,14,36,22,35,28,22,29,12,6,0,25],[33,29,2,12,12,6,28,7,0,21,20,28,20,13],[24,12,30,21,5,34,20,2,8,6,36,6,17],[4,7,15,34,11,19,18,32,2,9,3,4,28,35],[19,25,10,2,26,32,26,2,25,17,6,13,21],[18,12,5,36,14,10,16,26,15,33,28,5,36,31],[3,5,34,9,10,26,9,20,21,9,14,24,4],[28,20,9,12,17,26,32,24,26,28,6,29,30,17],[24,22,16,33,20,28,32,8,14,3,2,9,35],[36,28,0,13,23,14,8,0,33,22,20,14,8,34],[12,7,12,28,33,14,26,31,26,14,2,23,14]]

private lemma row15_2 :
    row 37 [24,24,14,28,12,18,13,15,8,12,6,7,4,3,1] [13,25,29,25,33,2,10,7,11,28,21,14,20,25] [28,20,9,12,17,26,32,24,26,28,6,29,30,17] flags15 [13,25,29,25,33,2,10,7,11,28,21,14,20,25] w15_2 = true := by decide

private def w15_3 : List (List ℕ) := [[3,17,11,17,4,6,3,7,8,7,26,13,4,26],[31,35,35,17,20,14,9,15,1,13,12,5,30],[36,34,34,25,32,24,12,0,19,23,22,25,15,26],[22,24,12,18,28,24,12,34,1,24,7,30,10],[9,4,26,24,4,9,15,22,22,3,35,24,19,5],[12,22,6,8,36,19,6,16,19,9,12,10,10],[28,12,11,15,33,7,31,25,36,36,29,32,17,20],[34,27,36,33,16,29,14,27,2,5,18,33,11],[15,6,36,22,3,22,29,36,23,14,15,34,13,30],[12,25,29,6,8,20,34,27,18,12,12,35,30],[21,7,15,2,9,4,35,0,5,9,21,36,9,33],[27,28,16,34,2,17,29,21,24,10,3,4,12],[5,19,9,6,23,14,2,6,29,14,36,26,1],[32,16,27,8,3,18,32,21,27,36,31,15,6],[17,1,4,23,0,24,28,1,3,16,31,28,26,29],[15,26,2,30,36,27,21,12,14,3,10,8]]

private lemma row15_3 :
    row 37 [24,24,14,28,12,18,13,15,8,12,6,7,4,3,1] [28,20,9,12,17,26,32,24,26,28,6,29,30,17] [5,19,9,6,23,14,2,6,29,14,36,26,1] flags15 [28,20,9,12,17,26,32,24,26,28,6,29,30,17] w15_3 = true := by decide

private def w15_4 : List (List ℕ) := [[30,16,26,13,25,18,1,12,22,5,23,14,13,15],[26,9,29,21,34,19,34,17,5,12,1],[34,1,35,27,9,31,36,31,12,26,21,18,16,28],[33,27,11,27,0,6,2,29,10,23,26,11,3],[18,23,20,13,20,31,35,2,23,11,2,22,23,2],[32,30,5,36,5,32,22,26,22,2,17,24,7],[11,18,3,30,35,3,23,3,11,21,23,18,24,17],[11,15,23,29,12,27,10,1,5,33,32,2],[34,17,16,13,11,7,34,3,13,35,0,11,2,2],[36,6,4,2,23,36,5,32,26,12,0,23,30],[29,27,10,17,24,0,23,15,1,7,36,7,35,3],[30,34,7,17,2,24,9,18,19,11,7,33,4],[30,17,6,36,17,30,27,34,0,6,34,28,14,32],[31,20,33,2,16,36,15,24,16,35,30,3],[19,19,18,2,10,15,24,28,2,28,34,16,16,34],[21,32,33,21,32,22,17,15,30,22,17,19,22]]

private lemma row15_4 :
    row 37 [24,24,14,28,12,18,13,15,8,12,6,7,4,3,1] [5,19,9,6,23,14,2,6,29,14,36,26,1] [30,17,6,36,17,30,27,34,0,6,34,28,14,32] flags15 [5,19,9,6,23,14,2,6,29,14,36,26,1] w15_4 = true := by decide

private def w15_5 : List (List ℕ) := [[15,28,21,18,34,28,16,12,25,23,24,2,15,9],[23,6,16,36,2,17,5,36,25,5,17,7,25],[30,26,23,9,28,1,16,29,11,25,13,23,31,23],[22,15,7,22,24,29,13,15,33,27,4,27,7],[9,0,24,16,18,14,20,21,0,23,14,30,0,31],[14,14,7,34,17,5,33,21,34,27,16,24,11],[2,22,23,23,31,23,1,32,15,9,18,20,2,5],[5,2,31,10,12,11,18,5,3,10,10,11,30],[1,27,0,33,18,23,9,35,22,35,28,31,24,34],[14,24,35,24,0,28,12,7,6,16,10,19,25],[23,25,9,3,36,31,23,25,11,5,9,31,31,24],[33,16,4,14,32,36,11,0,11,6,16,14,9],[6,7,4,2,16,24,22,15,6,36,34,22,7,2],[10,28,30,19,16,8,32,0,0,30,30,23,28],[6,36,20,30,21,21,32,3,23,36,32,35,7,20],[34,11,22,27,9,4,14,21,1,16,36,3,34]]

private lemma row15_5 :
    row 37 [24,24,14,28,12,18,13,15,8,12,6,7,4,3,1] [30,17,6,36,17,30,27,34,0,6,34,28,14,32] [6,7,4,2,16,24,22,15,6,36,34,22,7,2] flags15 [30,17,6,36,17,30,27,34,0,6,34,28,14,32] w15_5 = true := by decide

private def w15_6 : List (List ℕ) := [[36,12,36,10,1,33,15,25,11,18,16,10,30,22],[0,3,35,34,12,22,17,6,18,22,36,16,4],[13,21,22,15,2,19,23,21,11,4,21,32,19,24],[18,31,13,21,24,1,16,19,25,6,22,16,3],[34,32,30,4,8,4,4,7,14,17,21,8,18,14],[1,5,3,29,5,32,15,5,6,32,6,35,21],[20,11,8,36,17,15,30,10,20,22,29,24,3,29],[20,36,30,13,32,23,10,27,25,10,3,13,28],[33,21,20,11,27,1,25,0,3,12,34,15,0,10],[23,33,22,25,29,34,9,9,9,36,15,19,27],[35,14,26,12,2,23,15,0,2,18,36,28,3,31],[10,4,27,33,27,31,22,12,20,1,23,33,26],[34,25,33,16,23,19,27,27,14,19,18,14,28,18],[32,30,8,14,10,23,19,15,0,13,30,0,25],[5,3,28,33,4,10,23,12,0,0,5,0,20,7],[13,24,16,16,15,5,10,22,12,32,10,7,22]]

private lemma row15_6 :
    row 37 [24,24,14,28,12,18,13,15,8,12,6,7,4,3,1] [6,7,4,2,16,24,22,15,6,36,34,22,7,2] [34,25,33,16,23,19,27,27,14,19,18,14,28,18] flags15 [6,7,4,2,16,24,22,15,6,36,34,22,7,2] w15_6 = true := by decide

private def w15_7 : List (List ℕ) := [[18,11,25,28,35,16,31,5,9,21,16,6,27,24],[32,6,26,6,15,23,18,36,17,34,32,36,28],[14,20,14,23,25,13,33,34,14,21,25,26,4,6],[16,12,16,30,11,4,28,32,14,19,9,12,21],[20,31,2,4,30,34,33,14,19,9,3,29,0,36],[32,7,35,26,10,35,8,34,36,33,31,14,36],[15,36,6,4,29,35,31,36,35,12,28,32,19,34],[20,34,9,16,31,29,24,4,15,30,21,26,19],[9,7,11,16,20,16,15,34,30,24,31,28,10,13],[9,28,17,34,11,36,11,36,9,29,1,7,9],[33,1,30,2,7,1,14,2,1,19,7,24,24,23],[2,14,17,34,11,30,33,26,32,9,5,12,21],[36,4,36,25,18,35,5,3,6,1,2,27,22,22],[36,32,19,23,0,34,23,22,8,27,9,19,7],[26,33,2,25,26,28,11,14,33,5,5,14,23,6],[15,34,36,22,2,11,31,4,0,7,19,17,16]]

private lemma row15_7 :
    row 37 [24,24,14,28,12,18,13,15,8,12,6,7,4,3,1] [34,25,33,16,23,19,27,27,14,19,18,14,28,18] [36,4,36,25,18,35,5,3,6,1,2,27,22,22] flags15 [34,25,33,16,23,19,27,27,14,19,18,14,28,18] w15_7 = true := by decide

private lemma cert15 : Cert 15 37 := by
  intro E inst x hp hf j hj hi
  rw [raw15] at hf
  have start : ev x [0,1] = x^(37^(0 : ℕ) : ℕ) := by simp [ev]
  have step1 := sound hp hf [0,1] [13,25,29,25,33,2,10,7,11,28,21,14,20,25] flags15 [0,1] w15_1 1
    (pow_one _).symm row15_1
  rw [exp15,start,← pow_mul,← pow_succ] at step1
  have step2 := sound hp hf [13,25,29,25,33,2,10,7,11,28,21,14,20,25] [28,20,9,12,17,26,32,24,26,28,6,29,30,17] flags15 [13,25,29,25,33,2,10,7,11,28,21,14,20,25] w15_2 1
    (pow_one _).symm row15_2
  rw [exp15,step1.1,← pow_mul,← pow_succ] at step2
  have step3 := sound hp hf [28,20,9,12,17,26,32,24,26,28,6,29,30,17] [5,19,9,6,23,14,2,6,29,14,36,26,1] flags15 [28,20,9,12,17,26,32,24,26,28,6,29,30,17] w15_3 1
    (pow_one _).symm row15_3
  rw [exp15,step2.1,← pow_mul,← pow_succ] at step3
  have step4 := sound hp hf [5,19,9,6,23,14,2,6,29,14,36,26,1] [30,17,6,36,17,30,27,34,0,6,34,28,14,32] flags15 [5,19,9,6,23,14,2,6,29,14,36,26,1] w15_4 1
    (pow_one _).symm row15_4
  rw [exp15,step3.1,← pow_mul,← pow_succ] at step4
  have step5 := sound hp hf [30,17,6,36,17,30,27,34,0,6,34,28,14,32] [6,7,4,2,16,24,22,15,6,36,34,22,7,2] flags15 [30,17,6,36,17,30,27,34,0,6,34,28,14,32] w15_5 1
    (pow_one _).symm row15_5
  rw [exp15,step4.1,← pow_mul,← pow_succ] at step5
  have step6 := sound hp hf [6,7,4,2,16,24,22,15,6,36,34,22,7,2] [34,25,33,16,23,19,27,27,14,19,18,14,28,18] flags15 [6,7,4,2,16,24,22,15,6,36,34,22,7,2] w15_6 1
    (pow_one _).symm row15_6
  rw [exp15,step5.1,← pow_mul,← pow_succ] at step6
  have step7 := sound hp hf [34,25,33,16,23,19,27,27,14,19,18,14,28,18] [36,4,36,25,18,35,5,3,6,1,2,27,22,22] flags15 [34,25,33,16,23,19,27,27,14,19,18,14,28,18] w15_7 1
    (pow_one _).symm row15_7
  rw [exp15,step6.1,← pow_mul,← pow_succ] at step7
  interval_cases j
  · exact step1.2
  · exact step2.2
  · exact step3.2
  · exact step4.2
  · exact step5.2
  · exact step6.2
  · exact step7.2


private lemma cert2 : Cert 2 2 := by
  intro E inst x hp hf j hj hi
  omega

private theorem finiteCases (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 15) (a : n ≠ 1) (b : n ≠ 5) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 2 * n ^ 2 - n + 1 ∧ Irreducible (sigmaPoly n p) := by
  interval_cases n
  · omega
  · exact certified (by decide) (by decide) (by decide) cert2
  · exact certified (by decide) (by decide) (by decide) cert3
  · exact certified (by decide) (by decide) (by decide) cert4
  · omega
  · exact certified (by decide) (by decide) (by decide) cert6
  · exact certified (by decide) (by decide) (by decide) cert7
  · exact certified (by decide) (by decide) (by decide) cert8
  · exact certified (by decide) (by decide) (by decide) cert9
  · exact certified (by decide) (by decide) (by decide) cert10
  · exact certified (by decide) (by decide) (by decide) cert11
  · exact certified (by decide) (by decide) (by decide) cert12
  · exact certified (by decide) (by decide) (by decide) cert13
  · exact certified (by decide) (by norm_num) (by decide) cert14
  · exact certified (by decide) (by decide) (by decide) cert15

private theorem main_iff_children : (type_of% @OMA.S_oeis_a385676.main) ↔ (H1 ∧ H2) := by
  constructor
  · intro h
    constructor
    · intro n hn pr
      obtain ⟨p,hp,b,ir⟩ := h n (by omega) (by omega) (by omega)
      let : Fact p.Prime := ⟨hp⟩
      obtain ⟨m,d⟩ := shape (p := p) n (by omega)
      exact ⟨p,hp,b,necessary (by omega) ir,(primeDegree m d pr).mp ir⟩
    · intro n hn _
      obtain ⟨p,hp,b,ir⟩ := h n (by omega) (by omega) (by omega)
      let : Fact p.Prime := ⟨hp⟩
      obtain ⟨m,d⟩ := shape (p := p) n (by omega)
      exact ⟨p,hp,b,necessary (by omega) ir,(rabin m d (by omega)).mp ir⟩
  · rintro ⟨h₁,h₂⟩ n lo a b
    by_cases hn : 15 < n
    · by_cases pr : (n-1).Prime
      · obtain ⟨p,hp,bound,_,test⟩ := h₁ n hn pr
        let : Fact p.Prime := ⟨hp⟩
        obtain ⟨m,d⟩ := shape (p := p) n (by omega)
        exact ⟨p,hp,bound,(primeDegree m d pr).mpr test⟩
      · obtain ⟨p,hp,bound,_,test⟩ := h₂ n hn pr
        let : Fact p.Prime := ⟨hp⟩
        obtain ⟨m,d⟩ := shape (p := p) n (by omega)
        exact ⟨p,hp,bound,(rabin m d (by omega)).mpr test⟩
    · exact finiteCases n lo (by omega) a b

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a385676.main :=
  fun h₁ h₂ => main_iff_children.mpr ⟨h₁,h₂⟩

end OMA.R_oeis_a385676_R1
