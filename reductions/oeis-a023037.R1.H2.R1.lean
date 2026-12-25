import OMAReductions.R_oeis_a023037_R1

-- Reduction oeis-a023037.R1.H2.R1 of step oeis-a023037.R1.H2
-- Credit: @SirMacke
--
-- Bell numbers mod p satisfy Touchard's congruence: the umbral functional `X ^ n ↦ bell n` on
-- `(ZMod p)[X]` kills every multiple of `f = X ^ p - X - 1`. If `f` is irreducible, a period `d`
-- of the Bell numbers mod p forces `f ∣ X ^ d - 1` (otherwise `f` and `X ^ d - 1` are coprime and
-- the functional would vanish on `1`, i.e. `bell 0 ≡ 0`). Since also `f ∣ X ^ (aSeq p) - 1`, the
-- minimality of the period reduces to two statements about `f` alone:
-- * H1: `X ^ p - X - 1` is irreducible over `ZMod p` (Artin–Schreier; classical, not in Mathlib);
-- * H2: for every prime `q ∣ aSeq p`, `f ∤ X ^ (aSeq p / q) - 1`, i.e. the root of `f` has
--   multiplicative order exactly `aSeq p` (the open core; a finite check for each fixed p).
--
-- The umbral lemmas below are adapted from the merged proof of oeis-a023037.R1.H1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a023037.R1.H1.lean (via LTS Wiki)

namespace OMA.R_oeis_a023037_R1_H2_R1

open Polynomial Finset


open Polynomial Finset


private lemma umbral_add (p : ℕ) (P Q : Polynomial (ZMod p)) :
    (Polynomial.sum (P + Q) fun i e => e * (Nat.bell i : ZMod p)) = (Polynomial.sum P fun i e => e * (Nat.bell i : ZMod p)) + (Polynomial.sum Q fun i e => e * (Nat.bell i : ZMod p)) := by
  exact sum_add_index P Q (fun i e => e * (Nat.bell i : ZMod p)) (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

private lemma umbral_sub (p : ℕ) (P Q : Polynomial (ZMod p)) :
    (Polynomial.sum (P - Q) fun i e => e * (Nat.bell i : ZMod p)) = (Polynomial.sum P fun i e => e * (Nat.bell i : ZMod p)) - (Polynomial.sum Q fun i e => e * (Nat.bell i : ZMod p)) := by
  have h := umbral_add p (P - Q) Q
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private lemma umbral_zero (p : ℕ) : (Polynomial.sum 0 fun i e => e * (Nat.bell i : ZMod p)) = 0 := by
  simp

private lemma umbral_monomial (p n : ℕ) (c : ZMod p) :
    (Polynomial.sum (monomial n c) fun i e => e * (Nat.bell i : ZMod p)) = c * (Nat.bell n : ZMod p) := by
  exact sum_monomial_index c (fun i a => a * (Nat.bell i : ZMod p)) (zero_mul _)

private lemma umbral_X_pow (p n : ℕ) :
    (Polynomial.sum (X ^ n) fun i e => e * (Nat.bell i : ZMod p)) = (Nat.bell n : ZMod p) := by
  rw [X_pow_eq_monomial, umbral_monomial, one_mul]

private lemma umbral_C_mul (p : ℕ) (c : ZMod p) (P : Polynomial (ZMod p)) :
    (Polynomial.sum (C c * P) fun i e => e * (Nat.bell i : ZMod p)) = c * (Polynomial.sum P fun i e => e * (Nat.bell i : ZMod p)) := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    rw [mul_add, umbral_add, umbral_add, mul_add, ihP, ihQ]
  | monomial n a =>
    rw [C_mul_monomial, umbral_monomial, umbral_monomial, mul_assoc]

private lemma umbral_comp_X_add_one (p : ℕ) (P : Polynomial (ZMod p)) :
    (Polynomial.sum (P.comp (X + 1)) fun i e => e * (Nat.bell i : ZMod p)) = (Polynomial.sum (X * P) fun i e => e * (Nat.bell i : ZMod p)) := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    rw [add_comp, mul_add, umbral_add, umbral_add, ihP, ihQ]
  | monomial n c =>
    have hmon : monomial n c = C c * X ^ n := by
      rw [C_mul_X_pow_eq_monomial]
    rw [hmon, mul_comp, C_comp, pow_comp, X_comp]
    rw [mul_left_comm, umbral_C_mul, umbral_C_mul]
    congr 1
    rw [add_pow, ← pow_succ', umbral_X_pow]
    have hsum : (Polynomial.sum (∑ m ∈ range (n + 1), X ^ m * 1 ^ (n - m) * (n.choose m : Polynomial (ZMod p))) fun i e => e * (Nat.bell i : ZMod p)) =
        ∑ m ∈ range (n + 1), (Polynomial.sum (C (n.choose m : ZMod p) * X ^ m) fun i e => e * (Nat.bell i : ZMod p)) := by
      have hlin : ∀ (s : Finset ℕ) (f : ℕ → Polynomial (ZMod p)),
          (Polynomial.sum (∑ m ∈ s, f m) fun i e => e * (Nat.bell i : ZMod p)) = ∑ m ∈ s, (Polynomial.sum (f m) fun i e => e * (Nat.bell i : ZMod p)) := by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp [umbral_zero]
        | insert a t ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, umbral_add, ih]
      rw [hlin]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp [mul_comm]
    rw [hsum]
    have hterms : ∑ m ∈ range (n + 1), (Polynomial.sum (C (n.choose m : ZMod p) * X ^ m) fun i e => e * (Nat.bell i : ZMod p)) =
        ∑ m ∈ range (n + 1), ((n.choose m * Nat.bell m : ℕ) : ZMod p) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [umbral_C_mul, umbral_X_pow, Nat.cast_mul]
    rw [hterms, ← Nat.cast_sum]
    congr 1
    rw [Nat.bell_succ, show Finset.Iic n = Finset.range (n + 1) by ext x; simp]
    rw [← Finset.sum_range_reflect (fun m => n.choose m * Nat.bell m) (n + 1)]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_range] at hm
    have hsub : n + 1 - 1 - m = n - m := by omega
    rw [hsub, Nat.choose_symm (by omega : m ≤ n)]

private lemma umbral_falling_mul (p : ℕ) :
    ∀ (k : ℕ) (P : Polynomial (ZMod p)),
      (Polynomial.sum ((∏ j ∈ range k, (X - C (j : ZMod p))) * P) fun i e => e * (Nat.bell i : ZMod p)) =
        (Polynomial.sum (P.comp (X + C (k : ZMod p))) fun i e => e * (Nat.bell i : ZMod p)) := by
  intro k
  induction k with
  | zero =>
    intro P
    simp
  | succ k ih =>
    intro P
    rw [Finset.prod_range_succ, mul_assoc]
    have hstep := ih ((X - C (k : ZMod p)) * P)
    rw [hstep, mul_comp, sub_comp, X_comp, C_comp]
    have hcancel : (X + C (k : ZMod p) - C (k : ZMod p)) = X := by ring
    rw [hcancel, ← umbral_comp_X_add_one, comp_assoc]
    have hcomp : (X + C (k : ZMod p)).comp (X + 1) = X + C ((k + 1 : ℕ) : ZMod p) := by
      simp [add_comp, X_comp, add_assoc, add_comm]
    rw [hcomp]

private lemma prod_X_sub_eq_X_pow_sub_X {p : ℕ} (hp : p.Prime) :
    ∏ j ∈ range p, (X - C (j : ZMod p)) = X ^ p - X := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : ∏ j ∈ range p, (X - C (j : ZMod p)) = ∏ a : ZMod p, (X - C a) := by
    refine Finset.prod_nbij' (fun j => (j : ZMod p)) (fun a => a.val) ?_ ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _; exact Finset.mem_range.mpr (ZMod.val_lt a)
    · intro j hj; exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)
    · intro a _; exact ZMod.natCast_zmod_val a
    · intro _ _; rfl
  rw [h1]
  have hdvd : (∏ a : ZMod p, (X - C a)) ∣ X ^ p - X := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro a _ b _ hab
      exact isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))
    · intro a _
      rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_pow, eval_X, ZMod.pow_card,
        sub_self]
  have hmon1 : (∏ a : ZMod p, (X - C a)).Monic :=
    monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
  have hmon2 : (X ^ p - X : Polynomial (ZMod p)).Monic := by
    have hlt : (X : Polynomial (ZMod p)).degree < (X ^ p : Polynomial (ZMod p)).degree := by
      rw [degree_X, degree_X_pow]; exact_mod_cast hp.one_lt
    exact (monic_X_pow p).sub_of_left hlt
  have hdeg1 : (∏ a : ZMod p, (X - C a)).natDegree = p := by
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp [ZMod.card p]
  have hdeg2 : (X ^ p - X : Polynomial (ZMod p)).natDegree ≤ p := by
    refine (natDegree_sub_le _ _).trans (max_le (natDegree_X_pow_le p) ?_)
    rw [natDegree_X]; exact hp.one_le
  exact (eq_of_monic_of_dvd_of_natDegree_le hmon1 hmon2 hdvd (by omega)).symm

private lemma umbral_touchard_mul {p : ℕ} (hp : p.Prime) (P : Polynomial (ZMod p)) :
    (Polynomial.sum ((X ^ p - X - 1) * P) fun i e => e * (Nat.bell i : ZMod p)) = 0 := by
  have h := umbral_falling_mul p p P
  rw [prod_X_sub_eq_X_pow_sub_X hp] at h
  have hp0 : (p : ZMod p) = 0 := ZMod.natCast_self p
  rw [hp0, map_zero, add_zero, comp_X] at h
  have hsub : (X ^ p - X - 1) * P = (X ^ p - X) * P - P := by ring
  rw [hsub, umbral_sub, h, sub_self]

private lemma sum_pow_eq_div {p : ℕ} (hp : 2 ≤ p) :
    ∑ k ∈ range p, p ^ k = (p ^ p - 1) / (p - 1) := by
  have hgeom : (p - 1) * ∑ k ∈ range p, p ^ k = p ^ p - 1 := by
    have h := geom_sum_mul (p : ℤ) p
    have hge1 : 1 ≤ p ^ p := Nat.one_le_pow p p (by omega)
    zify [show 1 ≤ p by omega, hge1]
    linarith
  rw [← hgeom, Nat.mul_div_cancel_left _ (by omega)]

private lemma dvd_X_pow_period_sub_one {p : ℕ} (hp : p.Prime) :
    (X ^ p - X - 1 : Polynomial (ZMod p)) ∣ X ^ ((p ^ p - 1) / (p - 1)) - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  let M : Polynomial (ZMod p) := X ^ p - X - 1
  let I : Ideal (Polynomial (ZMod p)) := Ideal.span ({M} : Set (Polynomial (ZMod p)))
  let π : Polynomial (ZMod p) →+* Polynomial (ZMod p) ⧸ I := Ideal.Quotient.mk I
  let x : Polynomial (ZMod p) ⧸ I := π X
  have hx_rel : x ^ p = x + 1 := by
    have hM0 : π M = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton M))
    have h1 : x ^ p - x - 1 = 0 := by simpa [x, M, map_sub, map_pow, map_one] using hM0
    exact eq_add_of_sub_eq' (sub_eq_zero.mp h1)
  have hchar : CharP (Polynomial (ZMod p) ⧸ I) p := by
    refine ⟨fun n => ?_⟩
    constructor
    · intro hn
      have hcast : π (C (n : ZMod p)) = 0 := by simpa [map_natCast] using hn
      have hmem : C (n : ZMod p) ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hcast
      rw [Ideal.mem_span_singleton] at hmem
      obtain ⟨Q, hQ⟩ := hmem
      by_contra hndvd
      have hc_ne0 : (n : ZMod p) ≠ 0 := by
        intro h0; exact hndvd ((ZMod.natCast_eq_zero_iff n p).mp h0)
      have hQ_ne0 : Q ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hQ; exact hc_ne0 (C_eq_zero.mp hQ)
      have hdegM : M.natDegree = p := by
        have hp2 : 2 ≤ p := hp.two_le
        have h1 : (X ^ p - X - 1 : Polynomial (ZMod p)) = X ^ p + (-(X + 1)) := by ring
        dsimp [M]; rw [h1]
        have hlt : (-(X + 1) : Polynomial (ZMod p)).natDegree < (X ^ p : Polynomial (ZMod p)).natDegree := by
          rw [natDegree_neg, natDegree_X_pow]
          have : (X + 1 : Polynomial (ZMod p)).natDegree ≤ 1 := by compute_degree!
          omega
        rw [natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
      have hM_ne0 : M ≠ 0 := by
        intro h0; rw [h0] at hdegM; simp at hdegM; have := hp.two_le; omega
      have hdeg_lhs : (C (n : ZMod p)).natDegree = 0 := natDegree_C _
      have hdeg_rhs : (M * Q).natDegree = M.natDegree + Q.natDegree :=
        natDegree_mul hM_ne0 hQ_ne0
      rw [hQ, hdeg_rhs, hdegM] at hdeg_lhs
      have := hp.two_le
      omega
    · intro hdvd
      have : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hdvd
      have h1 : ((n : ℕ) : Polynomial (ZMod p) ⧸ I) = π (C (n : ZMod p)) := by simp
      rw [h1, this, map_zero, map_zero]
  have hfrob : ∀ k : ℕ, x ^ (p ^ k) = x + (k : Polynomial (ZMod p) ⧸ I) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_mul, ih, add_pow_char, hx_rel]
      have hk_pow : ((k : Polynomial (ZMod p) ⧸ I)) ^ p = (k : Polynomial (ZMod p) ⧸ I) := by
        have h1 : ((k : ZMod p) ^ p) = (k : ZMod p) := ZMod.pow_card _
        have h2 := congrArg (fun a : ZMod p => π (C a)) h1
        rw [map_pow, map_pow, map_natCast, map_natCast] at h2
        exact h2
      rw [hk_pow]
      push_cast
      ring
  have hprod : x ^ ((p ^ p - 1) / (p - 1)) = 1 := by
    rw [← sum_pow_eq_div hp.two_le, ← Finset.prod_pow_eq_pow_sum]
    have h1 : ∏ k ∈ range p, x ^ (p ^ k) = ∏ k ∈ range p, (x + (k : Polynomial (ZMod p) ⧸ I)) :=
      Finset.prod_congr rfl fun k _ => hfrob k
    rw [h1]
    have h2 : ∏ k ∈ range p, (x + (k : Polynomial (ZMod p) ⧸ I)) =
        ∏ j ∈ range p, (x - (j : Polynomial (ZMod p) ⧸ I)) := by
      refine Finset.prod_nbij' (fun k => if k = 0 then 0 else p - k)
        (fun j => if j = 0 then 0 else p - j) ?_ ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_range] at hk ⊢; split_ifs <;> omega
      · intro j hj; rw [Finset.mem_range] at hj ⊢; split_ifs <;> omega
      · intro k hk; rw [Finset.mem_range] at hk; split_ifs <;> omega
      · intro j hj; rw [Finset.mem_range] at hj; split_ifs <;> omega
      · intro k hk
        rw [Finset.mem_range] at hk
        split_ifs with hk0
        · subst hk0; simp
        · have hsub : ((p - k : ℕ) : Polynomial (ZMod p) ⧸ I) = -(k : Polynomial (ZMod p) ⧸ I) := by
            have hadd : ((p - k : ℕ) : Polynomial (ZMod p) ⧸ I) + (k : Polynomial (ZMod p) ⧸ I) = 0 := by
              rw [← Nat.cast_add, Nat.sub_add_cancel (by omega : k ≤ p), CharP.cast_eq_zero]
            exact eq_neg_of_add_eq_zero_left hadd
          rw [hsub, sub_neg_eq_add]
    rw [h2]
    have h3 : ∏ j ∈ range p, (x - (j : Polynomial (ZMod p) ⧸ I)) =
        π (∏ j ∈ range p, (X - C (j : ZMod p))) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun j _ => by simp [x]
    rw [h3, prod_X_sub_eq_X_pow_sub_X hp]
    simp only [map_sub, map_pow, ← show x = π X from rfl]
    rw [hx_rel]
    ring
  have hzero : π (X ^ ((p ^ p - 1) / (p - 1)) - 1) = 0 := by
    simp only [map_sub, map_pow, map_one, ← show x = π X from rfl, hprod, sub_self]
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hzero)


private lemma omaBell_eq (n : Nat) : OMA.S_oeis_a023037.bell n = Nat.bell n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | m
    · rw [OMA.S_oeis_a023037.bell.eq_1, Nat.bell_zero]
    · rw [OMA.S_oeis_a023037.bell.eq_2, Nat.bell_succ]
      rw [show Finset.Iic m = Finset.range (m + 1) by ext x; simp]
      rw [Fin.sum_univ_eq_sum_range (fun k => m.choose k * OMA.S_oeis_a023037.bell k) (m + 1)]
      refine Finset.sum_bij' (fun i _ => m - i) (fun i _ => m - i) ?_ ?_ ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_range] at hi ⊢
        omega
      · intro i hi
        rw [Finset.mem_range] at hi ⊢
        omega
      · intro i hi
        rw [Finset.mem_range] at hi
        omega
      · intro i hi
        rw [Finset.mem_range] at hi
        omega
      · intro i hi
        rw [Finset.mem_range] at hi
        have hsub : m - (m - i) = i := by omega
        rw [hsub, ← Nat.choose_symm (by omega : i ≤ m), ih i (by omega)]




/-- `X ^ p - X - 1` is irreducible over `ZMod p` (Artin–Schreier). -/
def H1 : Prop :=
  ∀ p : ℕ, Nat.Prime p →
    Irreducible (Polynomial.X ^ p - Polynomial.X - 1 : Polynomial (ZMod p))

/-- The root of `X ^ p - X - 1` has no order `aSeq p / q` for a prime `q ∣ aSeq p`. -/
def H2 : Prop :=
  ∀ p : ℕ, Nat.Prime p → ∀ q : ℕ, Nat.Prime q → q ∣ OMA.S_oeis_a023037.aSeq p →
    ¬ ((Polynomial.X ^ p - Polynomial.X - 1 : Polynomial (ZMod p)) ∣
      Polynomial.X ^ (OMA.S_oeis_a023037.aSeq p / q) - 1)

private lemma umbral_period {p d : ℕ}
    (hper : ∀ n : ℕ, Nat.bell (n + d) ≡ Nat.bell n [MOD p]) (P : Polynomial (ZMod p)) :
    (Polynomial.sum ((X ^ d - 1) * P) fun i e => e * (Nat.bell i : ZMod p)) = 0 := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ => rw [mul_add, umbral_add, ihP, ihQ, add_zero]
  | monomial n c =>
    have hmon : (X ^ d - 1) * monomial n c = C c * (X ^ (n + d) - X ^ n) := by
      rw [← C_mul_X_pow_eq_monomial, pow_add]; ring
    rw [hmon, umbral_C_mul, umbral_sub, umbral_X_pow, umbral_X_pow]
    have h := (ZMod.natCast_eq_natCast_iff _ _ p).mpr (hper n)
    rw [h, sub_self, mul_zero]

private lemma dvd_of_period {p d : ℕ} (hp : p.Prime)
    (hirr : Irreducible (X ^ p - X - 1 : Polynomial (ZMod p)))
    (hper : ∀ n : ℕ, Nat.bell (n + d) ≡ Nat.bell n [MOD p]) :
    (X ^ p - X - 1 : Polynomial (ZMod p)) ∣ X ^ d - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra hnd
  obtain ⟨a, b, hab⟩ := (hirr.coprime_iff_not_dvd).2 hnd
  have h1 : (Polynomial.sum (1 : Polynomial (ZMod p)) fun i e => e * (Nat.bell i : ZMod p)) = 0 := by
    rw [← hab, umbral_add, mul_comm a, mul_comm b, umbral_touchard_mul hp, umbral_period hper,
      add_zero]
  rw [← pow_zero (X : Polynomial (ZMod p)), umbral_X_pow, Nat.bell_zero, Nat.cast_one] at h1
  exact one_ne_zero h1

theorem main : H1 → H2 → OMA.R_oeis_a023037_R1.H2 := by
  intro h1 h2 p hp d hd1 hdlt
  by_contra hcon
  push_neg at hcon
  have hper : ∀ n : ℕ, Nat.bell (n + d) ≡ Nat.bell n [MOD p] := by
    intro n
    have := hcon n
    rwa [omaBell_eq, omaBell_eq] at this
  set N := OMA.S_oeis_a023037.aSeq p with hN
  have hNeq : N = (p ^ p - 1) / (p - 1) := sum_pow_eq_div hp.two_le
  set f : Polynomial (ZMod p) := X ^ p - X - 1 with hf
  have hfd : f ∣ X ^ d - 1 := dvd_of_period hp (h1 p hp) hper
  have hfN : f ∣ X ^ N - 1 := by rw [hNeq]; exact dvd_X_pow_period_sub_one hp
  have hroot : ∀ m : ℕ, f ∣ X ^ m - 1 ↔ (AdjoinRoot.root f) ^ m = 1 := by
    intro m
    rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X, map_one, sub_eq_zero]
  have hg : (AdjoinRoot.root f) ^ (Nat.gcd d N) = 1 :=
    pow_gcd_eq_one.2 ⟨(hroot d).1 hfd, (hroot N).1 hfN⟩
  have hgle : Nat.gcd d N ≤ d := Nat.gcd_le_left N (by omega)
  obtain ⟨k, hk⟩ := Nat.gcd_dvd_right d N
  generalize Nat.gcd d N = g at hg hk hgle
  have hk1 : k ≠ 1 := by
    rintro rfl
    omega
  obtain ⟨q, hq, hqk⟩ := Nat.exists_prime_and_dvd hk1
  obtain ⟨m, hm⟩ := hqk
  have hqN : q ∣ N := ⟨g * m, by rw [hk, hm]; ring⟩
  have hdiv : N / q = g * m := by
    rw [hk, hm, show g * (q * m) = q * (g * m) by ring,
      Nat.mul_div_cancel_left _ hq.pos]
  apply h2 p hp q hq hqN
  rw [hroot, hdiv, pow_mul, hg, one_pow]

end OMA.R_oeis_a023037_R1_H2_R1
