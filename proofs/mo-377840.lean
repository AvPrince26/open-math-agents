import OMAStatements.S_mo_377840
import Mathlib.AlgebraicGeometry.Morphisms.Integral
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Order.Zorn
import Mathlib.Tactic

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open OMA.S_mo_377840
open scoped BigOperators nonZeroDivisors
universe u
namespace OMA

abbrev Compatible {R ι : Type*} [CommRing R] (f : ι → R) (n : ℕ) (b : ι → R) :=
  ∀ j k, f j ^ n * b k = f k ^ n * b j

def Partition {R ι κ : Type*} [CommRing R] [Fintype κ] (f : ι → R) (q : κ → R) : Prop :=
  ∃ (n : ℕ) (b : κ → ι → R), (∀ i, Compatible f n (b i)) ∧ ∀ j, ∑ i, q i * b i j = f j ^ n

lemma compatible_mul {R ι : Type*} [CommRing R] {f : ι → R} {n m : ℕ} {b c : ι → R}
    (hb : Compatible f n b) (hc : Compatible f m c) : Compatible f (n + m) (fun j => b j * c j) := by
  intro j k
  rw [pow_add, pow_add, mul_mul_mul_comm, mul_mul_mul_comm (f k ^ n), hb j k, hc j k]

lemma compatible_sum {R ι κ : Type*} [CommRing R] [Fintype κ] {f : ι → R} {n : ℕ}
    {b : κ → ι → R} (hb : ∀ i, Compatible f n (b i)) (q : κ → R) :
    Compatible f n (fun j => ∑ i, q i * b i j) := by
  intro j k
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => by linear_combination q i * hb i j k

lemma partition_map {R S ι κ : Type*} [CommRing R] [CommRing S] [Fintype κ]
    (g : R →+* S) {f : ι → R} {q : κ → R} (h : Partition f q) : Partition (g ∘ f) (g ∘ q) := by
  obtain ⟨n, b, hb, hp⟩ := h
  exact ⟨n, fun i j => g (b i j), fun i j k => by
    simpa only [Function.comp_apply, map_mul, map_pow] using congrArg g (hb i j k), fun j => by
    simpa only [Function.comp_apply, map_sum, map_mul, map_pow] using congrArg g (hp j)⟩

lemma partition_sq_one {R ι κ : Type*} [CommRing R] [Fintype κ] [DecidableEq κ]
    {f : ι → R} {q : κ → R} (h : Partition f q) (x : κ) :
    Partition f (fun i => if i = x then q i ^ 2 else q i) := by
  obtain ⟨n, b, hb, hp⟩ := h
  let c : κ → ι → R := fun i j => if i = x then b i j * b i j else b i j * (f j ^ n + q x * b x j)
  refine ⟨n+n, c, fun i => ?_, fun j => ?_⟩
  · by_cases hi : i = x
    · simp only [c, hi, if_true]
      exact compatible_mul (hb x) (hb x)
    · simp only [c, hi, if_false]
      refine compatible_mul (hb i) (c := fun j => f j ^ n + q x * b x j) ?_
      intro j k
      linear_combination q x * hb x j k
  · have hx := Finset.add_sum_erase Finset.univ (fun i => q i * b i j) (Finset.mem_univ x)
    rw [hp j] at hx
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)]
    simp only [c, if_pos rfl, if_true]
    have H : ∑ i ∈ Finset.univ.erase x, (if i = x then q i ^ 2 else q i) * c i j =
        (∑ i ∈ Finset.univ.erase x, q i * b i j) * (f j ^ n + q x * b x j) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi => by simp [c, Finset.ne_of_mem_erase hi, mul_assoc]
    rw [H, pow_add]
    linear_combination (f j ^ n + q x * b x j) * hx

lemma partition_sq {R ι κ : Type*} [CommRing R] [Fintype κ] {f : ι → R} {q : κ → R}
    (h : Partition f q) : Partition f (fun i => q i ^ 2) := by
  classical
  suffices ∀ t : Finset κ, Partition f (fun i => if i ∈ t then q i ^ 2 else q i) by
    simpa using this Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => simpa using h
  | @insert x t hx ih =>
    convert partition_sq_one ih x using 1
    funext i
    by_cases he : i = x
    · subst i; simp [hx]
    · simp [he]

lemma partition_powers {R ι : Type*} [CommRing R] [Fintype ι] {f : ι → R}
    (h : Partition f f) (n : ℕ) : Partition f (fun i => f i ^ n) := by
  have hh : ∀ m : ℕ, Partition f (fun i => f i ^ (2 ^ m)) := by
    intro m
    induction m with
    | zero => simpa using h
    | succ m hm => simpa only [pow_succ (2 : ℕ), pow_mul] using partition_sq hm
  have hn : n ≤ 2 ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      have H : 0 < 2 ^ n := pow_pos (by norm_num) _
      omega
  obtain ⟨m,b,hb,hp⟩ := hh n
  refine ⟨m, fun i j => f i ^ (2^n-n) * b i j, ?_, ?_⟩
  · intro i j k
    linear_combination f i ^ (2^n-n) * hb i j k
  · intro j
    rw [← hp j]
    exact Finset.sum_congr rfl fun i hi => by rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hn]

lemma partition_square_zero {R ι : Type*} [CommRing R] [Fintype ι] (J : Ideal R) (f : ι → R)
    (hJ : J * J = ⊥) (part : Partition (Ideal.Quotient.mk J ∘ f) (Ideal.Quotient.mk J ∘ f)) : Partition f f := by
  classical
  let p := Ideal.Quotient.mk J
  have hz (x y : R) (hx : p x = 0) (hy : p y = 0) : x*y = 0 := by
    have h := Ideal.mul_mem_mul (Ideal.Quotient.eq_zero_iff_mem.mp hx) (Ideal.Quotient.eq_zero_iff_mem.mp hy)
    rw [hJ] at h
    simpa using h
  obtain ⟨n, b', hb', pb'⟩ := part
  obtain ⟨m, d', hd', pd'⟩ := partition_powers (show Partition (p ∘ f) (p ∘ f) from ⟨n,b',hb',pb'⟩) n
  choose b hb using fun i j => Ideal.Quotient.mk_surjective (I := J) (b' i j)
  choose d hd using fun i j => Ideal.Quotient.mk_surjective (I := J) (d' i j)
  change ∀ i j, p (b i j) = b' i j at hb
  change ∀ i j, p (d i j) = d' i j at hd
  let A : ι → R := fun j => f j ^ n
  let B : ι → R := fun j => f j ^ m
  let E (i j k : ι) := A j * b i k - A k * b i j
  let D (j : ι) := ∑ k, A k * d k j
  let C (i j : ι) := B j * b i j + ∑ k, d k j * E i j k
  have hE (i j k : ι) : p (E i j k) = 0 := by
    simp only [E,A,map_sub,map_mul,map_pow,hb,sub_eq_zero]
    exact hb' i j k
  have hD (j : ι) : p (B j - D j) = 0 := by
    simp only [D,A,B,map_sub,map_sum,map_mul,map_pow,hd,sub_eq_zero]
    exact (pd' j).symm
  have hdiff (k j l : ι) : p (B j*d k l - B l*d k j) = 0 := by
    simp only [B,map_sub,map_mul,map_pow,hd,sub_eq_zero]
    exact hd' k j l
  have hC (i : ι) : Compatible f (n+m) (C i) := by
    intro j l
    simp only [pow_add, ← show ∀ j, A j = f j ^ n from fun _ => rfl,
      ← show ∀ j, B j = f j ^ m from fun _ => rfl]
    have he (k : ι) : B j * d k l * E i l k = B l * d k j * E i l k := by
      have := hz _ _ (hdiff k j l) (hE i l k)
      linear_combination this
    have hs : (∑ k, (A j * B j) * (d k l * E i l k)) -
        (∑ k, (A l * B l) * (d k j * E i j k)) = - B l * E i j l * D j := by
      dsimp only [D]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      dsimp only [E] at he ⊢
      linear_combination A j * he k
    have hh := hz _ _ (hD j) (hE i j l)
    simp only [C, mul_add, Finset.mul_sum]
    dsimp only [E] at hs hh
    linear_combination hs + B l * hh
  let w (j : ι) := f j ^ (n+m)
  let s (j : ι) := ∑ i, f i * C i j
  have hs (j k : ι) : w j * s k = w k * s j := compatible_sum hC f j k
  have herr (j : ι) : p (w j - s j) = 0 := by
    have he (i : ι) : p (C i j) = p (B j) * b' i j := by simp [C, map_sum, hb, hE]
    simp only [w, s, map_sub, map_sum, map_mul, he, sub_eq_zero, pow_add, map_pow, B]
    simp only [mul_left_comm (p (f _)), ← Finset.mul_sum]
    rw [show ∑ i, p (f i) * b' i j = p (f j)^n from pb' j]
    ring
  refine ⟨(n+m)+(n+m), fun i j => C i j * (2*w j - s j), ?_, ?_⟩
  · intro i
    apply compatible_mul (hC i)
    intro j k
    dsimp only [w] at hs ⊢
    linear_combination -hs j k
  · intro j
    change ∑ i, f i * (C i j * (2*w j - s j)) = _
    simp only [← mul_assoc, ← Finset.sum_mul]
    rw [pow_add (f j) (n+m) (n+m)]
    change s j * (2*w j - s j) = w j * w j
    linear_combination -hz _ _ (herr j) (herr j)

lemma lift_partition {R Q ι : Type*} [CommRing R] [CommRing Q] [Fintype ι]
    (f : ι → R) (p : R →+* Q) (hp : Function.Surjective p)
    (h : Partition f f) (n : ℕ) (b : ι → ι → Q) (hb : ∀ i, Compatible (p ∘ f) n (b i))
    (hb' : ∀ j, ∑ i, p (f i) * b i j = p (f j) ^ n) :
    ∃ (m : ℕ) (c : ι → ι → R), (∀ i, Compatible f (n+m) (c i)) ∧
      (∀ j, ∑ i, f i * c i j = f j ^ (n+m)) ∧
      ∀ i j, p (c i j) = p (f j) ^ m * b i j := by
  classical
  obtain ⟨m,d,hd,hpd⟩ := partition_powers h n
  obtain ⟨l,e,he,hpe⟩ := h
  choose v hv using fun i j => hp (b i j)
  let uu (i j : ι) := (∑ k, v i k * d k j) * f j ^ n
  have hu (i : ι) : Compatible f (n+m) (uu i) := by
    rw [Nat.add_comm]
    exact compatible_mul (compatible_sum hd (v i)) (c := fun j => f j ^ n) (fun j k => mul_comm _ _)
  have hpu (i j : ι) : p (uu i j) = p (f j)^m * b i j := by
    simp only [uu,map_mul,map_sum,map_pow,hv,Finset.sum_mul]
    calc
      _ = ∑ k, (p (f j)^n * b i k) * p (d k j) := Finset.sum_congr rfl fun k hk => by ring
      _ = b i j * ∑ k, p (f k)^n * p (d k j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        have H := hb i j k
        simp only [Function.comp_apply] at H
        rw [H]
        ring
      _ = _ := by
        have H := congrArg p (hpd j)
        simp only [map_sum,map_mul,map_pow] at H
        rw [H,mul_comm]
  let r (j : ι) := f j ^ (n+m) - ∑ i, f i * uu i j
  have hr : Compatible f (n+m) r := by
    intro j k
    have H := compatible_sum hu f j k
    dsimp only [r]
    linear_combination -H
  have hpr (j : ι) : p (r j) = 0 := by
    simp only [r,map_sub,map_sum,map_mul,hpu,map_pow,pow_add,sub_eq_zero,
      mul_left_comm (p (f _)), ← Finset.mul_sum, hb']
    ring
  let c (i j : ι) := uu i j * f j ^ l + r j * e i j
  refine ⟨m+l,c, ?_, ?_, ?_⟩
  · intro i j k
    rw [← Nat.add_assoc]
    have H := compatible_mul (hu i) (c := fun j => f j ^ l) (fun j k => mul_comm _ _) j k
    have H' := compatible_mul hr (he i) j k
    dsimp only [c]
    linear_combination H + H'
  · intro j
    simp only [c, mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
    simp_rw [mul_right_comm (f _) (r j), ← Finset.sum_mul, hpe]
    rw [← Nat.add_assoc, pow_add]
    dsimp only [r]
    ring
  · intro i j
    simp only [c,map_add,map_mul,map_pow,hpu,hpr,zero_mul,add_zero,pow_add]
    ring

lemma quotient_pair {R : Type*} [CommRing R] (I J : Ideal R) (x : R ⧸ I) (y : R ⧸ J)
    (h : Ideal.Quotient.factor (le_sup_left : I ≤ I ⊔ J) x =
         Ideal.Quotient.factor (le_sup_right : J ≤ I ⊔ J) y) :
    ∃ z : R, Ideal.Quotient.mk I z = x ∧ Ideal.Quotient.mk J z = y := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
  have hh : a - b ∈ I ⊔ J := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa only [Ideal.Quotient.factor_mk,map_sub,sub_eq_zero] using h
  obtain ⟨c,hc,d,hd,H⟩ := Submodule.mem_sup.mp hh
  refine ⟨a-c, ?_, ?_⟩
  · rw [map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr hc, sub_zero]
  · have he : a-c = b+d := by linear_combination -H
    rw [he,map_add,Ideal.Quotient.eq_zero_iff_mem.mpr hd,add_zero]

lemma partition_union {R ι : Type*} [CommRing R] [Fintype ι] (I J : Ideal R) (hIJ : I ⊓ J = ⊥)
    (f : ι → R) (hI : Partition (Ideal.Quotient.mk I ∘ f) (Ideal.Quotient.mk I ∘ f))
    (hJ : Partition (Ideal.Quotient.mk J ∘ f) (Ideal.Quotient.mk J ∘ f)) : Partition f f := by
  let pi := Ideal.Quotient.mk I
  let pj := Ideal.Quotient.mk J
  let qi := Ideal.Quotient.factor (le_sup_left : I ≤ I ⊔ J)
  let qj := Ideal.Quotient.factor (le_sup_right : J ≤ I ⊔ J)
  obtain ⟨n,b,hb,hp⟩ := hI
  have hh (i : ι) : Compatible (qj ∘ pj ∘ f) n (fun j => qi (b i j)) := by
    intro j k
    simpa only [Function.comp_apply,map_mul,map_pow,qi,qj,pj,Ideal.Quotient.factor_mk] using congrArg qi (hb i j k)
  have hhp (j : ι) : ∑ i, qj (pj (f i)) * qi (b i j) = qj (pj (f j))^n := by
    simpa only [Function.comp_apply,map_sum,map_mul,map_pow,qi,qj,pj,Ideal.Quotient.factor_mk] using congrArg qi (hp j)
  obtain ⟨m,c,hc,hcp,hcq⟩ := lift_partition (pj ∘ f) qj
    (Ideal.Quotient.factor_surjective _) hJ n _ hh hhp
  let ss (i j : ι) := b i j * pi (f j)^m
  have hq (i j : ι) : qi (ss i j) = qj (c i j) := by
    rw [hcq]
    simp only [ss,map_mul,map_pow,qi,pi,qj,pj,Function.comp_apply,Ideal.Quotient.factor_mk]
    ring
  choose z hz using fun i j => quotient_pair I J (ss i j) (c i j) (hq i j)
  have hzi (i j : ι) : pi (z i j) = ss i j := (hz i j).1
  have hzj (i j : ι) : pj (z i j) = c i j := (hz i j).2
  have hinj (x y : R) (hi : pi x = pi y) (hj : pj x = pj y) : x = y := by
    apply sub_eq_zero.mp
    have h : x - y ∈ I ⊓ J := ⟨Ideal.Quotient.eq_zero_iff_mem.mp (by change pi (x-y) = 0; rw [map_sub,hi,sub_self]),
      Ideal.Quotient.eq_zero_iff_mem.mp (by change pj (x-y) = 0; rw [map_sub,hj,sub_self])⟩
    simpa [hIJ] using h
  refine ⟨n+m,z,fun i j k => hinj _ _ ?_ ?_,fun j => hinj _ _ ?_ ?_⟩
  · have H := compatible_mul (hb i) (c := fun j => pi (f j)^m) (fun j k => mul_comm _ _) j k
    simpa only [map_mul,map_pow,hzi,Function.comp_apply] using H
  · simpa only [map_mul,map_pow,hzj,Function.comp_apply] using hc i j k
  · simp only [map_sum,map_mul,map_pow,hzi,ss,← mul_assoc,← Finset.sum_mul, pow_add]
    rw [show ∑ i, pi (f i) * b i j = pi (f j)^n from hp j]
  · simpa only [map_sum,map_mul,map_pow,hzj,Function.comp_apply] using hcp j

lemma bad_domain {R ι : Type*} [CommRing R] [Fintype ι] (f : ι → R) (h : ¬ Partition f f)
    (H : ∀ J : Ideal R, J ≠ ⊥ → Partition (Ideal.Quotient.mk J ∘ f) (Ideal.Quotient.mk J ∘ f)) : IsDomain R := by
  have hn : Nontrivial R := by
    by_contra! hh
    exact h ⟨0,fun i j => 0, fun i j k => Subsingleton.elim _ _,fun j => Subsingleton.elim _ _⟩
  have hnz (x : R) (hx : x*x = 0) : x = 0 := by
    by_contra hne
    let J : Ideal R := Ideal.span {x}
    have hJ : J ≠ ⊥ := by simpa [J,Ideal.span_singleton_eq_bot] using hne
    have hJJ : J * J = ⊥ := by simp [J, Ideal.span_singleton_mul_span_singleton, hx]
    exact h (partition_square_zero J f hJJ (H J hJ))
  have : NoZeroDivisors R := by
    constructor
    intro x y hxy
    by_contra! hxy'
    let I : Ideal R := Ideal.span {x}
    let J : Ideal R := Ideal.span {y}
    have hI : I ≠ ⊥ := by simpa [I,Ideal.span_singleton_eq_bot] using hxy'.1
    have hJ : J ≠ ⊥ := by simpa [J,Ideal.span_singleton_eq_bot] using hxy'.2
    have hh : I ⊓ J = ⊥ := by
      apply le_antisymm _ bot_le
      rintro z ⟨hz1,hz2⟩
      obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp hz1
      obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp hz2
      apply (Submodule.mem_bot R).mpr
      apply hnz
      calc
        z * z = (x*a)*(y*b) := congrArg₂ (· * ·) ha hb
        _ = (x*y)*(a*b) := by ring
        _ = 0 := by rw [hxy,zero_mul]
    exact h (partition_union I J hh f (H I hI) (H J hJ))
  exact NoZeroDivisors.to_isDomain R

lemma partition_quot_iff {R ι : Type*} [CommRing R] [Fintype ι] (f : ι → R) (I : Ideal R) :
    Partition (Ideal.Quotient.mk I ∘ f) (Ideal.Quotient.mk I ∘ f) ↔
      ∃ (n : ℕ) (b : ι → ι → R),
        (∀ i j k, f j ^ n * b i k - f k ^ n * b i j ∈ I) ∧ (∀ j, (∑ i, f i * b i j) - f j ^ n ∈ I) := by
  constructor
  · rintro ⟨n,b,hb,hp⟩
    choose c hc using fun i j => Ideal.Quotient.mk_surjective (I := I) (b i j)
    exact ⟨n,c,fun i j k => by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      simp only [map_sub,map_pow,map_mul,hc,sub_eq_zero]
      exact hb i j k,fun j => by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      simp only [map_sub,map_pow,map_sum,map_mul,hc,sub_eq_zero]
      exact hp j⟩
  · rintro ⟨n,b,hb,hp⟩
    exact ⟨n,fun i j => Ideal.Quotient.mk I (b i j),fun i j k => by
      simpa only [map_sub,map_pow,map_mul,sub_eq_zero,Function.comp_apply] using
        Ideal.Quotient.eq_zero_iff_mem.mpr (hb i j k),fun j => by
      simpa only [map_sub,map_pow,map_mul,map_sum,sub_eq_zero,Function.comp_apply] using
        Ideal.Quotient.eq_zero_iff_mem.mpr (hp j)⟩

lemma finite_subset_directed_ideal {R : Type*} [CommRing R] {s : Set (Ideal R)}
    (hs : s.Nonempty) (hd : DirectedOn (· ≤ ·) s) {t : Set R} (ht : t.Finite)
    (h : t ⊆ (↑(sSup s) : Set R)) : ∃ I ∈ s, t ⊆ (I : Set R) := by
  induction t, ht using Set.Finite.induction_on with
  | empty => obtain ⟨I,hI⟩ := hs; exact ⟨I,hI,Set.empty_subset _⟩
  | @insert x t hx ht ih =>
    obtain ⟨I,hI,hxI⟩ := (Submodule.mem_sSup_of_directed hs hd).mp (h (Set.mem_insert x t))
    obtain ⟨J,hJ,htJ⟩ := ih (Set.subset_insert _ _ |>.trans h)
    obtain ⟨K,hK,hIK,hJK⟩ := hd I hI J hJ
    exact ⟨K,hK,Set.insert_subset_iff.mpr ⟨hIK hxI,htJ.trans hJK⟩⟩

lemma maximal_bad {R ι : Type*} [CommRing R] [Fintype ι] (f : ι → R) (h : ¬ Partition f f) :
    ∃ (I : Ideal R),
      ¬ Partition (Ideal.Quotient.mk I ∘ f) (Ideal.Quotient.mk I ∘ f) ∧
        ∀ J : Ideal (R ⧸ I), J ≠ ⊥ →
          Partition (Ideal.Quotient.mk J ∘ Ideal.Quotient.mk I ∘ f)
            (Ideal.Quotient.mk J ∘ Ideal.Quotient.mk I ∘ f) := by
  classical
  let s : Set (Ideal R) := {I | ¬ Partition (Ideal.Quotient.mk I ∘ f) (Ideal.Quotient.mk I ∘ f)}
  have hb : (⊥ : Ideal R) ∈ s := by
    intro hbad
    apply h
    simpa [Function.comp_def] using partition_map (RingEquiv.quotientBot R).toRingHom hbad
  have Hchain (c : Set (Ideal R)) (hc : c ⊆ s) (ch : IsChain (· ≤ ·) c) (J : Ideal R) (hJ : J ∈ c) :
      ∃ ub ∈ s, ∀ z ∈ c, z ≤ ub := by
    refine ⟨sSup c, ?_, fun K hK => le_sSup hK⟩
    intro ht
    obtain ⟨n,b,hb,hp⟩ := (partition_quot_iff f _).mp ht
    let t : Set R := Set.range (fun p : ι × ι × ι => f p.2.1 ^ n * b p.1 p.2.2 - f p.2.2 ^ n * b p.1 p.2.1)
      ∪ Set.range (fun j => (∑ i, f i * b i j) - f j ^ n)
    have htf : t.Finite := (Set.finite_range _).union (Set.finite_range _)
    have hsub : t ⊆ (↑(sSup c) : Set R) := by
      rintro _ (⟨⟨i,j,k⟩,rfl⟩ | ⟨j,rfl⟩)
      · exact hb i j k
      · exact hp j
    obtain ⟨K,hK,hKt⟩ := finite_subset_directed_ideal ⟨J,hJ⟩ ch.directedOn htf hsub
    exact hc hK ((partition_quot_iff f K).mpr ⟨n,b,
      fun i j k => hKt (Or.inl ⟨(i,j,k),rfl⟩),fun j => hKt (Or.inr ⟨j,rfl⟩)⟩)
  obtain ⟨I, -, hI⟩ := zorn_le_nonempty₀ s Hchain ⊥ hb
  refine ⟨I,hI.prop,fun J hJ => ?_⟩
  let L := Ideal.comap (Ideal.Quotient.mk I) J
  have hil : I ≤ L := by
    intro x hx
    change Ideal.Quotient.mk I x ∈ J
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact J.zero_mem
  have hl : I ≠ L := by
    intro H
    apply hJ
    have hm : Ideal.map (Ideal.Quotient.mk I) L = J := Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective _
    rw [← H, Ideal.map_quotient_self] at hm
    exact hm.symm
  have hL : L ∉ s := fun h => hl (le_antisymm hil (hI.le_of_ge h hil))
  have pp : Partition (Ideal.Quotient.mk L ∘ f) (Ideal.Quotient.mk L ∘ f) := not_not.mp hL
  let g := (Ideal.Quotient.mk J).comp (Ideal.Quotient.mk I)
  have k : L ≤ RingHom.ker g := fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr hx
  exact partition_map (Ideal.Quotient.lift L g k) pp

lemma project_to_base {R S : Type*} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
    [Algebra R S] [Module.Finite R S] (hinj : Function.Injective (algebraMap R S)) : ∃ l : S →ₗ[R] R, l 1 ≠ 0 := by
  classical
  let K := FractionRing R
  let F := FractionRing S
  have h : Function.Injective (algebraMap R F) := by
    rw [IsScalarTower.algebraMap_eq R S F]
    exact (IsFractionRing.injective S F).comp hinj
  let g : K →+* F := IsFractionRing.lift h
  letI : Algebra K F := g.toAlgebra
  have : IsScalarTower R K F := IsScalarTower.of_algebraMap_eq fun r => by
    change algebraMap R F r = g (algebraMap R K r)
    exact (IsFractionRing.lift_algebraMap h r).symm
  obtain ⟨φ, hφ, -⟩ := Submodule.exists_le_ker_of_notMem (K := K)
    (p := (⊥ : Submodule K F)) (v := 1) (by simp)
  let ψ : S →ₗ[R] K := (φ.restrictScalars R).comp (IsScalarTower.toAlgHom R S F).toLinearMap
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := R) (M := S)
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finset R⁰ (t.image ψ)
  let L : S →ₗ[R] K := (s : R) • ψ
  have heq (x : S) : L x = algebraMap R K s * ψ x := by simp [L, Algebra.smul_def]
  have hL (x : S) : L x ∈ (Algebra.linearMap R K).range := by
    change L x ∈ (algebraMap R K).range
    rw [heq]
    have hx : x ∈ Submodule.span R (↑t : Set S) := by rw [ht]; trivial
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨r,hr⟩ := hs _ (Finset.mem_image.mpr ⟨x,hx,rfl⟩)
      exact ⟨r, by simpa only [Algebra.smul_def] using hr⟩
    | zero => simp
    | add x y hx hy ihx ihy =>
      rw [map_add, mul_add]
      exact (algebraMap R K).range.add_mem ihx ihy
    | smul r x hx ih =>
      rw [map_smul, Algebra.smul_def, mul_left_comm]
      exact (algebraMap R K).range.mul_mem ⟨r,rfl⟩ ih
  let e := LinearEquiv.ofInjective (Algebra.linearMap R K) (IsFractionRing.injective R K)
  let l : S →ₗ[R] R := e.symm.toLinearMap.comp (L.codRestrict _ hL)
  refine ⟨l, ?_⟩
  intro hh
  have he : algebraMap R K (l 1) = L 1 := congrArg Subtype.val (e.apply_symm_apply ⟨L 1,hL 1⟩)
  rw [hh, map_zero, heq, show ψ 1 = φ 1 by simp [ψ]] at he
  exact (mul_ne_zero (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.property) hφ) he.symm

lemma interpolate {R S ι : Type*} [CommRing R] [CommRing S] [Fintype ι]
    [Algebra R S] (f : ι → R) (n : ℕ) (b : ι → R) (l : S →ₗ[R] R)
    (J : Ideal R) (hb : Compatible (Ideal.Quotient.mk J ∘ f) n (Ideal.Quotient.mk J ∘ b))
    {m : ℕ} {d : ι → ι → S} (hd : ∀ i, Compatible (algebraMap R S ∘ f) m (d i))
    (hp : ∀ j, ∑ i, (algebraMap R S (f i)) ^ n * d i j = (algebraMap R S (f j)) ^ m) :
    ∃ c : ι → R, Compatible f (n + m) c ∧ ∀ j, c j - l 1 * (f j ^ m * b j) ∈ J := by
  let L : ι → ι → R := fun i j => l (d i j)
  have hL (i j k : ι) : f j ^ m * L i k = f k ^ m * L i j := by
    have h := hd i j k
    simp only [Function.comp_apply, ← map_pow, ← Algebra.smul_def] at h
    simpa only [map_smul, smul_eq_mul, L] using congrArg l h
  have hP (j : ι) : ∑ i, f i ^ n * L i j = f j ^ m * l 1 := by
    have h := hp j
    simp only [← map_pow, ← Algebra.smul_def] at h
    rw [← mul_one (algebraMap R S (f j ^ m)), ← Algebra.smul_def] at h
    simpa only [map_sum, map_smul, smul_eq_mul, L] using congrArg l h
  let c : ι → R := fun j => f j ^ n * ∑ i, b i * L i j
  refine ⟨c, ?_, ?_⟩
  · intro j k
    simp only [c, pow_add, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    calc
      _ = (f j ^ n * f k ^ n * b i) * (f j ^ m * L i k) := by ring
      _ = _ := by rw [hL i j k]; ring
  · intro j
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    let p := Ideal.Quotient.mk J
    change p (c j) = p (l 1 * (f j ^ m * b j))
    calc
      p (c j) = ∑ i, (p (f j) ^ n * p (b i)) * p (L i j) := by
        simp only [c, map_mul, map_pow, map_sum, Finset.mul_sum, mul_assoc]
      _ = ∑ i, (p (f i) ^ n * p (b j)) * p (L i j) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [show p (f j) ^ n * p (b i) = p (f i) ^ n * p (b j) from hb j i]
      _ = p (b j) * p (∑ i, f i ^ n * L i j) := by
        simp only [map_sum, map_mul, map_pow, Finset.mul_sum, mul_left_comm, mul_assoc]
      _ = _ := by rw [hP]; simp only [map_mul]; ring

lemma descend_domain {R S ι : Type*} [CommRing R] [CommRing S] [IsDomain R] [Fintype ι]
    [Algebra R S] (f : ι → R) (l : S →ₗ[R] R) (hl : l 1 ≠ 0)
    (hS : Partition (algebraMap R S ∘ f) (algebraMap R S ∘ f))
    (hR : ∀ J : Ideal R, J ≠ ⊥ → Partition (Ideal.Quotient.mk J ∘ f) (Ideal.Quotient.mk J ∘ f)) :
    Partition f f := by
  classical
  let a := l 1
  let J : Ideal R := Ideal.span {a^2}
  let p := Ideal.Quotient.mk J
  obtain ⟨n,b',hb',hp'⟩ := hR J (by simpa [J,Ideal.span_singleton_eq_bot] using pow_ne_zero 2 hl)
  obtain ⟨m,d,hd,hp⟩ := partition_powers hS n
  choose b hb using fun i j => Ideal.Quotient.mk_surjective (I := J) (b' i j)
  change ∀ i j, p (b i j) = b' i j at hb
  have hh (i : ι) : Compatible (p ∘ f) n (p ∘ b i) := by
    intro j k
    change (p (f j)) ^ n * p (b i k) = (p (f k)) ^ n * p (b i j)
    rw [hb,hb]
    exact hb' i j k
  choose c hc hcJ using fun i => interpolate f n (b i) l J (hh i) hd hp
  have ce (i j : ι) : ∃ x, c i j - a * (f j ^ m * b i j) = a^2 * x := Ideal.mem_span_singleton.mp (hcJ i j)
  choose e he using ce
  let g (i j : ι) := f j ^ m * b i j + a * e i j
  have hg (i j : ι) : c i j = a * g i j := by
    dsimp [g]
    linear_combination he i j
  have hg' (i : ι) : Compatible f (n+m) (g i) := by
    intro j k
    apply mul_left_cancel₀ hl
    have H := hc i j k
    rw [hg, hg] at H
    linear_combination H
  let w (j : ι) := f j ^ (n+m)
  let delta (j : ι) := w j - ∑ i, f i * g i j
  have he' (j : ι) : ∃ z, delta j = a * z := by
    have H : (∑ i, f i * b i j) - f j^n ∈ J := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change p _ = 0
      simp only [map_sub,map_sum,map_mul,map_pow,hb,sub_eq_zero]
      exact hp' j
    obtain ⟨t,ht⟩ := Ideal.mem_span_singleton.mp H
    refine ⟨-f j^m*(a*t) - ∑ i, f i * e i j, ?_⟩
    simp only [delta,w,g,pow_add,mul_add,Finset.sum_add_distrib]
    simp_rw [mul_left_comm (f _) (f j ^ m), mul_left_comm (f _) a, ← Finset.mul_sum]
    linear_combination -(f j ^ m) * ht
  choose z hz using he'
  have hzz : Compatible f (n+m) z := by
    intro j k
    apply mul_left_cancel₀ hl
    have HD := compatible_sum hg' f j k
    have Z : w j * delta k = w k * delta j := by
      dsimp only [delta,w]
      linear_combination -HD
    rw [hz, hz] at Z
    linear_combination Z
  obtain ⟨lN,v,hv,hs⟩ := hS
  let vv (i j : ι) := l (v i j)
  have hvv (i : ι) : Compatible f lN (vv i) := by
    intro j k
    have H := hv i j k
    simp only [Function.comp_apply, ← map_pow, ← Algebra.smul_def] at H
    simpa only [map_smul, smul_eq_mul, vv] using congrArg l H
  have hsum (j : ι) : ∑ i, f i * vv i j = f j ^ lN * a := by
    have H := hs j
    simp only [Function.comp_apply, ← map_pow] at H
    rw [← mul_one (algebraMap R S (f j ^ lN))] at H
    simp only [← Algebra.smul_def] at H
    simpa only [map_sum, map_smul, smul_eq_mul, vv] using congrArg l H
  refine ⟨(n+m)+lN, fun i j => g i j * f j ^ lN + z j * vv i j, ?_, ?_⟩
  · intro i j k
    have H := compatible_mul (hg' i) (c := fun j => f j ^ lN) (fun j k => mul_comm _ _ ) j k
    have Z := compatible_mul hzz (hvv i) j k
    linear_combination H + Z
  · intro j
    change ∑ i, f i * (g i j * f j ^ lN + z j * vv i j) = _
    simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
    simp_rw [mul_right_comm (f _) (z j), ← Finset.sum_mul, hsum, pow_add]
    have H := hz j
    dsimp only [delta,w] at H
    linear_combination -(f j ^ lN) * H

lemma descend_integral_domain {R S ι : Type*} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
    [Fintype ι] (f : ι → R) (a : R →+* S) (ha : a.IsIntegral) (inj : Function.Injective a)
    (h : Partition (a ∘ f) (a ∘ f))
    (H : ∀ J : Ideal R, J ≠ ⊥ → Partition (Ideal.Quotient.mk J ∘ f) (Ideal.Quotient.mk J ∘ f)) : Partition f f := by
  letI : Algebra R S := a.toAlgebra
  have : Algebra.IsIntegral R S := algebraMap_isIntegral_iff.mp ha
  obtain ⟨n,b,hb,hp⟩ := h
  let s : Set S := Set.range (fun p : ι × ι => b p.1 p.2)
  let T := Algebra.adjoin R s
  have : Module.Finite R T := Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range _) (fun x _ => Algebra.IsIntegral.isIntegral x)
  have hinj : Function.Injective (algebraMap R T) := fun x y h => inj (congrArg Subtype.val h)
  let bb (i j : ι) : T := ⟨b i j, Algebra.subset_adjoin ⟨(i,j),rfl⟩⟩
  have hT : Partition (algebraMap R T ∘ f) (algebraMap R T ∘ f) := by
    refine ⟨n,bb,fun i j k => Subtype.ext (hb i j k),fun j => ?_⟩
    apply Subtype.ext
    change T.val (∑ i, (algebraMap R T ∘ f) i * bb i j) = T.val (((algebraMap R T ∘ f) j)^n)
    simp only [map_sum,map_mul,map_pow]
    exact hp j
  obtain ⟨l,hl⟩ := project_to_base hinj
  exact descend_domain f l hl hT H

lemma descend_integral {R S ι : Type*} [CommRing R] [CommRing S] [Fintype ι] (f : ι → R)
    (a : R →+* S) (ha : a.IsIntegral) (hs : Function.Surjective (PrimeSpectrum.comap a))
    (h : Partition (a ∘ f) (a ∘ f)) : Partition f f := by
  by_contra hbad
  obtain ⟨I,hI,H⟩ := maximal_bad f hbad
  have : IsDomain (R ⧸ I) := bad_domain _ hI H
  have : I.IsPrime := (Ideal.Quotient.isDomain_iff_prime I).mp inferInstance
  obtain ⟨P,hP⟩ := hs ⟨I,inferInstance⟩
  let J := P.asIdeal
  have hj : Ideal.comap a J = I := congrArg PrimeSpectrum.asIdeal hP
  let p := Ideal.Quotient.mk J
  let g := p.comp a
  have hg : I ≤ RingHom.ker g := by
    intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change x ∈ Ideal.comap a J
    rwa [hj]
  let a' := Ideal.Quotient.lift I g hg
  have ha' (x : R) : a' (Ideal.Quotient.mk I x) = p (a x) := rfl
  have hinj : Function.Injective a' := by
    apply (RingHom.injective_iff_ker_eq_bot a').mpr
    apply le_antisymm _ bot_le
    intro x hx
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [RingHom.mem_ker,ha'] at hx
    have hy : y ∈ I := hj ▸ (Ideal.Quotient.eq_zero_iff_mem.mp hx : a y ∈ J)
    exact (Submodule.mem_bot _).mpr (Ideal.Quotient.eq_zero_iff_mem.mpr hy)
  have hInt : a'.IsIntegral := by
    intro x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    have H := (ha y).map p
    have hEq : p.comp a = a'.comp (Ideal.Quotient.mk I) := rfl
    rw [hEq] at H
    exact RingHom.IsIntegralElem.of_comp H
  have : J.IsPrime := P.isPrime
  exact hI (descend_integral_domain _ a' hInt hinj (partition_map p h) H)

abbrev res (X : Scheme) {U V : X.Opens} (h : V ≤ U) : Γ(X, U) →+* Γ(X, V) := (X.presheaf.map (homOfLE h).op).hom

lemma res_trans (X : Scheme) {U V W : X.Opens} (h : W ≤ V) (k : V ≤ U) (x : Γ(X,U)) :
    res X h (res X k x) = res X (h.trans k) x := by
  change ((X.presheaf.map (homOfLE k).op ≫ X.presheaf.map (homOfLE h).op) : _ ⟶ _) x = _
  rw [← Functor.map_comp]
  rfl

lemma local_unit (X : Scheme) [IsAffine X] (f : Γ(X, ⊤)) :
    IsUnit (res X (show X.basicOpen f ≤ ⊤ from le_top) f) := by
  have := (isAffineOpen_top X).isLocalization_basicOpen f
  exact IsLocalization.Away.algebraMap_isUnit f

lemma local_fraction (X : Scheme) [IsAffine X] (f : Γ(X, ⊤)) (n : ℕ) (a : Γ(X, ⊤)) :
    ∃ y : Γ(X, X.basicOpen f), (res X (show X.basicOpen f ≤ ⊤ from le_top) f) ^ n * y =
      res X (show X.basicOpen f ≤ ⊤ from le_top) a := by
  rcases (local_unit X f).pow n with ⟨u, hu⟩
  refine ⟨(↑(u⁻¹) : Γ(X, X.basicOpen f)) * res X le_top a, ?_⟩
  rw [← hu, ← mul_assoc, Units.mul_inv, one_mul]

lemma partition_sections (X : Scheme) [IsAffine X] {ι κ : Type*} [Fintype κ]
    (f : ι → Γ(X, ⊤)) (q : κ → Γ(X, ⊤)) (h : Partition f q) :
    let U := ⨆ j, X.basicOpen (f j)
    ∃ c : κ → Γ(X, U), ∑ i, res X (show U ≤ ⊤ from le_top) (q i) * c i = 1 := by
  classical
  let B := fun j => X.basicOpen (f j)
  let U := ⨆ j, B j
  obtain ⟨n, b, hb, hp⟩ := h
  choose s hs using fun i j => local_fraction X (f j) n (b i j)
  have hcomp (i : κ) : X.presheaf.IsCompatible B (s i) := by
    intro j k
    change res X inf_le_left (s i j) = res X inf_le_right (s i k)
    let r : Γ(X, ⊤) →+* Γ(X, B j ⊓ B k) := res X le_top
    have hu : IsUnit (r (f j ^ n) * r (f k ^ n)) := by
      apply IsUnit.mul
      · simpa only [r, res_trans, map_pow] using ((local_unit X (f j)).pow n).map
          (res X (inf_le_left : B j ⊓ B k ≤ B j))
      · simpa only [r, res_trans, map_pow] using ((local_unit X (f k)).pow n).map
          (res X (inf_le_right : B j ⊓ B k ≤ B k))
    apply hu.mul_left_inj.mp
    have hsj : r (f j ^ n) * res X inf_le_left (s i j) = r (b i j) := by
      simpa only [r, map_mul, map_pow, res_trans] using congrArg (res X (inf_le_left : B j ⊓ B k ≤ B j)) (hs i j)
    have hsk : r (f k ^ n) * res X inf_le_right (s i k) = r (b i k) := by
      simpa only [r, map_mul, map_pow, res_trans] using congrArg (res X (inf_le_right : B j ⊓ B k ≤ B k)) (hs i k)
    calc
      _ = r (f k ^ n) * (r (f j ^ n) * res X inf_le_left (s i j)) := by ring
      _ = r (f j ^ n) * r (b i k) := by rw [hsj, ← map_mul, ← hb i j k, map_mul]
      _ = _ := by rw [← hsk]; ring
  have hh (i : κ) : ∃ c : Γ(X,U), ∀ j, res X (le_iSup B j) c = s i j :=
    (X.sheaf.existsUnique_gluing B (s i) (hcomp i)).exists
  choose c hc using hh
  change ∃ c : κ → Γ(X,U), ∑ i, res X (show U ≤ ⊤ from le_top) (q i) * c i = 1
  refine ⟨c, ?_⟩
  apply X.sheaf.eq_of_locally_eq B
  intro j
  change res X (le_iSup B j) (∑ i, res X (show U ≤ ⊤ from le_top) (q i) * c i) = res X (le_iSup B j) 1
  simp only [map_sum, map_mul, map_one, hc, res_trans]
  apply ((local_unit X (f j)).pow n).mul_right_inj.mp
  rw [Finset.mul_sum, mul_one]
  calc
    _ = ∑ i, res X (show B j ≤ ⊤ from le_top) (q i * b i j) := by
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul, mul_left_comm, hs i j]
    _ = _ := by rw [← map_sum, hp j, map_pow]

lemma affine_of_partition (X : Scheme) [IsAffine X] {ι : Type*} [Fintype ι]
    (f : ι → Γ(X, ⊤)) (h : Partition f f) : IsAffineOpen (⨆ i, X.basicOpen (f i)) := by
  let U := ⨆ i, X.basicOpen (f i)
  let g : ι → Γ(X,U) := fun i => res X le_top (f i)
  obtain ⟨c, hc⟩ := partition_sections X f f h
  have ht : Ideal.span (Set.range g) = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← hc]
    exact Ideal.sum_mem _ (fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i,rfl⟩))
  apply isAffineOpen_of_isAffineOpen_basicOpen U _ ht
  rintro _ ⟨i,rfl⟩
  have hh : X.basicOpen (g i) = X.basicOpen (f i) := by
    rw [show g i = (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op) (f i) by rfl, Scheme.basicOpen_res]
    exact inf_eq_right.mpr (le_iSup (fun i => X.basicOpen (f i)) i)
  rw [hh]
  exact (isAffineOpen_top X).basicOpen (f i)

lemma upper_bound {ι : Type*} [Finite ι] (n : ι → ℕ) : ∃ N, ∀ i, n i ≤ N := by
  obtain ⟨N, hN⟩ := (Set.finite_range n).bddAbove
  exact ⟨N, fun i => hN ⟨i,rfl⟩⟩

lemma pow_eq_mono {R : Type*} [CommRing R] {x a b : R} {n m : ℕ}
    (h : x ^ n * a = x ^ n * b) (hm : n ≤ m) : x ^ m * a = x ^ m * b := by
  rw [← Nat.sub_add_cancel hm, pow_add, mul_assoc, mul_assoc, h]

lemma sections_partition (X : Scheme) [IsAffine X] {ι κ : Type*} [Finite ι] [Fintype κ]
    (f : ι → Γ(X, ⊤)) (q : κ → Γ(X, ⊤))
    (c : κ → Γ(X, ⨆ j, X.basicOpen (f j)))
    (hc : ∑ i, res X (show (⨆ j, X.basicOpen (f j)) ≤ ⊤ from le_top) (q i) * c i = 1) : Partition f q := by
  classical
  let B := fun j => X.basicOpen (f j)
  let r (j : ι) : Γ(X, ⊤) →+* Γ(X, B j) := res X le_top
  let s (i : κ) (j : ι) : Γ(X, B j) := res X (le_iSup B j) (c i)
  have hl (j : ι) := (isAffineOpen_top X).isLocalization_basicOpen (f j)
  have hrep (i : κ) (j : ι) : ∃ (n : ℕ) (a : Γ(X, ⊤)), s i j * (r j (f j)) ^ n = r j a := by
    have := hl j
    exact IsLocalization.Away.surj (f j) (s i j)
  choose n a ha using hrep
  obtain ⟨N, hN⟩ := upper_bound (fun p : κ × ι => n p.1 p.2)
  let b (i : κ) (j : ι) := f j ^ (N - n i j) * a i j
  have hb (i : κ) (j : ι) : r j (b i j) = r j (f j ^ N) * s i j := by
    simp only [b, map_mul, map_pow, ← ha]
    rw [← Nat.sub_add_cancel (hN (i,j)), pow_add]
    simp only [Nat.add_sub_cancel]
    ring
  have he (i : κ) (j k : ι) : ∃ m,
      (f j * f k)^m * (f j ^ N * b i k) = (f j * f k)^m * (f k ^ N * b i j) := by
    have hh : X.basicOpen (f j * f k) = B j ⊓ B k := X.basicOpen_mul _ _
    have H : res X (show X.basicOpen (f j*f k) ≤ ⊤ from le_top) (f j ^ N * b i k) =
        res X (show X.basicOpen (f j*f k) ≤ ⊤ from le_top) (f k ^ N * b i j) := by
      let bl : X.basicOpen (f j*f k) ≤ B j := hh.le.trans inf_le_left
      let br : X.basicOpen (f j*f k) ≤ B k := hh.le.trans inf_le_right
      have hleft := congrArg (res X bl) (hb i j)
      have hright := congrArg (res X br) (hb i k)
      simp only [r, s, res_trans, map_mul] at hleft hright ⊢
      rw [hleft, hright]
      ring
    have := (isAffineOpen_top X).isLocalization_basicOpen (f j * f k)
    exact IsLocalization.Away.exists_of_eq (f j*f k) H
  have hf (j : ι) : ∃ m, (f j)^m * (∑ i, q i * b i j) = (f j)^m * f j ^ N := by
    have H : r j (∑ i, q i * b i j) = r j (f j ^ N) := by
      have h := congrArg (res X (le_iSup B j)) hc
      simp only [map_mul, map_sum, map_one, res_trans] at h
      change ∑ i, r j (q i) * s i j = 1 at h
      simp only [map_sum, map_mul, hb, mul_left_comm (r j (q _)), ← Finset.mul_sum, h, mul_one]
    have := hl j
    exact IsLocalization.Away.exists_of_eq (f j) H
  choose m hm using he
  choose v hv using hf
  obtain ⟨L, hL⟩ := upper_bound (fun p : κ × ι × ι => m p.1 p.2.1 p.2.2)
  obtain ⟨K, hK⟩ := upper_bound v
  refine ⟨L+K+N, fun i j => f j ^ (L+K) * b i j, ?_, ?_⟩
  · intro i j k
    have H := pow_eq_mono (hm i j k) ((hL (i,j,k)).trans (Nat.le_add_right L K))
    rw [mul_pow] at H
    simpa only [pow_add, mul_assoc, mul_left_comm, mul_comm] using H
  · intro j
    have H := pow_eq_mono (hv j) ((hK j).trans (Nat.le_add_left K L))
    simpa only [pow_add, Finset.mul_sum, mul_left_comm] using H

lemma partition_of_affine (X : Scheme) [IsAffine X] {ι : Type*} [Fintype ι]
    (f : ι → Γ(X, ⊤)) (h : IsAffineOpen (⨆ i, X.basicOpen (f i))) : Partition f f := by
  let U := ⨆ i, X.basicOpen (f i)
  let g : ι → Γ(X,U) := fun i => res X le_top (f i)
  have hh (i : ι) : X.basicOpen (g i) = X.basicOpen (f i) := by
    rw [show g i = (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op) (f i) by rfl, Scheme.basicOpen_res]
    exact inf_eq_right.mpr (le_iSup (fun i => X.basicOpen (f i)) i)
  have ht : Ideal.span (Set.range g) = ⊤ := by
    apply h.iSup_basicOpen_eq_self_iff.mp
    apply le_antisymm
    · apply iSup_le
      rintro ⟨_,i,rfl⟩
      rw [hh]
      exact le_iSup (fun i => X.basicOpen (f i)) i
    · apply iSup_le
      intro i
      rw [← hh i]
      exact le_iSup (fun s : Set.range g => X.basicOpen s.val) ⟨g i,⟨i,rfl⟩⟩
  have h1 : (1 : Γ(X,U)) ∈ Ideal.span (Set.range g) := by rw [ht]; trivial
  obtain ⟨c,hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp h1
  exact sections_partition X f f c (by simpa only [mul_comm] using hc)

lemma finite_cover_of_open (Y : Scheme.{u}) [IsAffine Y] (U : Y.Opens) (hU : IsCompact (U : Set Y)) :
    ∃ (s : Finset Γ(Y, ⊤)), U = ⨆ f : s, Y.basicOpen f.val := by
  classical
  have he (x : U) : ∃ f : Γ(Y, ⊤), x.val ∈ Y.basicOpen f ∧ Y.basicOpen f ≤ U := by
    obtain ⟨W,⟨f,rfl⟩,hx,hle⟩ := Opens.isBasis_iff_nbhd.mp (isBasis_basicOpen Y) x.property
    exact ⟨f,hx,hle⟩
  choose f hx hu using he
  obtain ⟨t,ht⟩ := hU.elim_finite_subcover (fun i => (Y.basicOpen (f i) : Set Y))
    (fun i => (Y.basicOpen (f i)).isOpen) (fun x h => Set.mem_iUnion.mpr ⟨⟨x,h⟩, hx ⟨x,h⟩⟩)
  refine ⟨t.image f, le_antisymm (fun x h => ?_) (iSup_le fun a => ?_)⟩
  · obtain ⟨i,hi,hix⟩ := Set.mem_iUnion₂.mp (ht h)
    exact Opens.mem_iSup.mpr ⟨⟨f i,Finset.mem_image.mpr ⟨i,hi,rfl⟩⟩,hix⟩
  · obtain ⟨i,hi,hei⟩ := Finset.mem_image.mp a.property
    simpa [← hei] using hu i

lemma appTop_surj {X Y : Scheme.{u}} (g : X ⟶ Y) [IsAffine X] [IsAffine Y] [Surjective g] :
    Function.Surjective (PrimeSpectrum.comap g.appTop.hom) := by
  intro y
  obtain ⟨x,hx⟩ := (inferInstance : Surjective g).surj (Y.isoSpec.inv y)
  refine ⟨X.isoSpec.hom x, ?_⟩
  change Spec.map g.appTop (X.toSpecΓ x) = y
  rw [← Scheme.Hom.comp_apply, ← Scheme.toSpecΓ_naturality, Scheme.Hom.comp_apply, hx]
  let z : ↥(Spec Γ(Y, ⊤)) := y
  change (Y.isoSpec.inv ≫ Y.isoSpec.hom) z = z
  rw [Iso.inv_hom_id]
  rfl

lemma descent_geo {X Y T : Scheme.{u}} (j : X ⟶ Y) (g : T ⟶ Y)
    [IsAffine Y] [IsAffine T] [IsOpenImmersion j] [Surjective g] [IsIntegralHom g] [IsAffine (pullback j g)] : IsAffine X := by
  have hX : CompactSpace X := by
    constructor
    have hq : Surjective (pullback.fst j g) := inferInstance
    have h := isCompact_univ.image (pullback.fst j g).continuous
    rwa [Set.image_univ, Set.range_eq_univ.mpr hq.surj] at h
  have hf : IsAffineOpen (g ⁻¹ᵁ j.opensRange) := by
    rw [← Scheme.Hom.opensRange_pullbackSnd]
    exact isAffineOpen_opensRange (pullback.snd j g)
  obtain ⟨s,hs⟩ := finite_cover_of_open Y j.opensRange (isCompact_range j.continuous)
  have aff : IsAffineOpen j.opensRange := by
    rw [hs]
    have hg : IsAffineOpen (⨆ i : s, T.basicOpen (g.appTop (i : Γ(Y,⊤)))) := by
      rw [hs] at hf
      simpa only [Scheme.Hom.preimage_iSup, Scheme.preimage_basicOpen_top] using hf
    exact affine_of_partition Y _ (descend_integral _ g.appTop.hom (isIntegral_appTop_of_universallyClosed g)
      (appTop_surj g) (partition_of_affine T _ hg))
  have : IsAffine j.opensRange.toScheme := aff
  exact IsAffine.of_isIso (IsOpenImmersion.isoOfRangeEq j j.opensRange.ι (by simp)).hom

lemma normIntegral (A : CommRingCat) : IsIntegralHom (affineNormalization A).hom := by
  unfold affineNormalization
  change IsIntegralHom (Spec.map _)
  rw [IsIntegralHom.SpecMap_iff]
  exact algebraMap_isIntegral_iff.mpr inferInstance

lemma normSurj (A : CommRingCat) : Surjective (affineNormalization A).hom := by
  let K := (p : minimalPrimes A) → FractionRing (A ⧸ p.1)
  let g : A →+* K := Pi.ringHom fun p =>
    (algebraMap (A ⧸ p.1) (FractionRing (A ⧸ p.1))).comp (Ideal.Quotient.mk p.1)
  letI : Algebra A K := g.toAlgebra
  let B := integralClosure A K
  let f : A →+* B := algebraMap A B
  constructor
  change Function.Surjective (PrimeSpectrum.comap f)
  have hd : DenseRange (PrimeSpectrum.comap f) := by
    apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical f).2
    unfold nilradical
    rw [← Ideal.sInf_minimalPrimes]
    apply le_sInf
    intro p hp x hx
    have h0 : f x = 0 := hx
    have hh := congrArg (fun z : B => z.val ⟨p, hp⟩) h0
    change algebraMap (A ⧸ p) (FractionRing (A ⧸ p)) (Ideal.Quotient.mk p x) = 0 at hh
    have hinj := IsFractionRing.injective (A ⧸ p) (FractionRing (A ⧸ p))
    exact Ideal.Quotient.eq_zero_iff_mem.mp (hinj (by simpa using hh))
  have hc := PrimeSpectrum.isClosedMap_comap_of_isIntegral f
    (algebraMap_isIntegral_iff.mpr (inferInstance : Algebra.IsIntegral A B))
  have hr := hd.closure_range
  rw [hc.isClosed_range.closure_eq] at hr
  exact Set.range_eq_univ.mp hr
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_377840.main := by
  intro A k X j hj h
  let Y := AffineSpace (ULift (Fin k)) (Spec A)
  let q := CategoryTheory.over Y (Spec A)
  let f := (affineNormalization A).hom
  let g := pullback.fst q f
  have : IsAffine Y := by dsimp [Y]; infer_instance
  have : IsIntegralHom f := OMA.normIntegral A
  have : Surjective f := OMA.normSurj A
  have : IsIntegralHom g := by dsimp [g]; infer_instance
  have : Surjective g := by dsimp [g]; infer_instance
  have : IsAffine (pullback q f) := isAffine_of_isAffineHom g
  have : IsAffine (pullback j g) := IsAffine.of_isIso (pullbackRightPullbackFstIso q f j).hom
  exact OMA.descent_geo j g
