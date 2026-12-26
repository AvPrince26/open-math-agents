import OMAReductions.R_Erdos568_erdos_568_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @Brian-Otten

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/373685
-- Source: https://mathweb.ucsd.edu/~erdosproblems/erdos/newproblems/SizeRamseyLinear.html
-- The sparsity consequence of Erdős, Faudree, Rousseau and Schelp (1993).
-- We give a finite weighted argument. Avoid all copies of a fixed set of 2v-2 edges,
-- then show that some avoiding set hits every candidate blue clique. The final
-- Ramsey embedding lemma is from the imported reduction #373685.

section
namespace SparseRamsey

-- For t = k (D+1), the polynomial is strictly below k^(D+1).
-- The elementary inequality k ≤ 2^k then gives the exponential bound.
private lemma large_exponent (A D L : ℕ) :
    ∃ t : ℕ, L < t ∧ A * t^D < 2^t := by
  let k := A * (D + 1)^D + L + 1
  have hA : A * (D + 1)^D < k := by unfold k; omega
  have hL : L < k := by unfold k; omega
  have hk : 0 < k := Nat.zero_lt_of_lt hL
  refine ⟨k * (D + 1), ?_, ?_⟩
  · rw [mul_add, mul_one]
    omega
  calc
    A * (k * (D + 1))^D = A * (D + 1)^D * k^D := by rw [mul_pow]; ring
    _ < k * k^D := mul_lt_mul_of_pos_right hA (pow_pos hk _)
    _ = k^(D + 1) := (pow_succ' k D).symm
    _ ≤ (2^k)^(D + 1) := Nat.pow_le_pow_left (Nat.lt_two_pow_self : k < 2 ^ k).le _
    _ = 2^(k * (D + 1)) := (pow_mul (2 : ℕ) k (D + 1)).symm

-- A block of 2K pairs contributes a factor of at least two by Bernoulli.
-- There are enough pairs for tn such blocks when n = 8Kt.
private lemma pairs_bound (K t n N : ℕ) (hk : 0 < K) (hn : n = 8 * (K * t))
    (hn2 : 2 ≤ n) (hN : N < 2^t) :
    ((N^n : ℕ) : ℝ) < (1 + 1 / (K : ℝ) / 2)^(n.choose 2) := by
  have hkR : 0 < (K : ℝ) := by exact_mod_cast hk
  have hp : 0 < 1 / (K : ℝ) / 2 := by positivity
  have hb : (2 : ℝ) ≤ (1 + 1 / (K : ℝ) / 2)^(2 * K) := by
    calc
      (2 : ℝ) = 1 + ((2 * K : ℕ) : ℝ) * (1 / (K : ℝ) / 2) := by
        push_cast
        field_simp
        ring
      _ ≤ _ := one_add_mul_le_pow (by linarith only [hp]) (2 * K)
  have he : 2 * K * (t * n) ≤ n.choose 2 := by
    have hhalf : 4 * (K * t) ≤ n - 1 := by omega
    rw [Nat.choose_two_right, Nat.le_div_iff_mul_le Nat.zero_lt_two]
    calc
      2 * K * (t * n) * 2 = n * (4 * (K * t)) := by ring
      _ ≤ n * (n - 1) := Nat.mul_le_mul_left n hhalf
  have hNR : (N : ℝ) < (2 : ℝ)^t := by exact_mod_cast hN
  rw [Nat.cast_pow]
  calc
    (N : ℝ)^n < ((2 : ℝ)^t)^n := pow_lt_pow_left₀ hNR (by positivity) (by omega)
    _ = (2 : ℝ)^(t * n) := (pow_mul _ _ _).symm
    _ ≤ ((1 + 1 / (K : ℝ) / 2)^(2 * K))^(t * n) :=
      pow_le_pow_left₀ (by norm_num) hb _
    _ = (1 + 1 / (K : ℝ) / 2)^(2 * K * (t * n)) := (pow_mul _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ (le_add_of_nonneg_right hp.le) he

-- The threshold exponent is d = 2v-3. With K = t^d and n = 8Kt,
-- N = Cn² is a constant times t^D for D = 2(d+1). The identity
-- D(v-2) + 1 = d² leaves one factor t to absorb all fixed constants.
theorem parameters (v : ℕ) (hv : 3 ≤ v) (a : ℝ) (ha : 0 < a) :
    ∃ n N : ℕ, ∃ p : ℝ, 2 ≤ n ∧ a * (n : ℝ)^2 < N ∧ 0 < p ∧
      2 * ((v^2 * N^(v-2) : ℕ) : ℝ) * p^(2*v-2-1) ≤ 1 ∧
      ((N^n : ℕ) : ℝ) < (1+p/2)^(n.choose 2) := by
  obtain ⟨C, hC⟩ := exists_nat_gt |a|
  rw [abs_of_pos ha] at hC
  let d := 2 * v - 3
  let D := (d + 1) * 2
  let A := C * 8^2
  obtain ⟨t, hlt, hpow⟩ := large_exponent A D (2 * v^2 * A^(v-2))
  have ht : 0 < t := Nat.zero_lt_of_lt hlt
  let K := t^d
  let n := 8 * (K * t)
  let N := C * n^2
  have hk : 0 < K := pow_pos ht d
  have hkR : 0 < (K : ℝ) := by exact_mod_cast hk
  have hn : 2 ≤ n := by
    have hkt := Nat.mul_pos hk ht
    unfold n
    omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hN : N = A * t^D := by
    change C * (8 * (t^d * t))^2 = C * 8^2 * t^((d + 1) * 2)
    rw [pow_mul t (d + 1) 2, pow_succ t d, mul_pow]
    ring
  have hnat : 2 * (v^2 * N^(v-2)) ≤ K^d := by
    have hd : d = 2 * (v - 2) + 1 := by unfold d; omega
    have he : D * (v - 2) + 1 = d * d := by
      unfold D
      rw [hd]
      ring
    calc
      2 * (v^2 * N^(v-2)) = (2 * v^2 * A^(v-2)) * t^(D * (v-2)) := by
        rw [hN, mul_pow, pow_mul t D]
        ring
      _ ≤ t * t^(D * (v-2)) := Nat.mul_le_mul_right _ hlt.le
      _ = t^(D * (v-2) + 1) := (pow_succ' _ _).symm
      _ = K^d := by rw [he, pow_mul t d]
  refine ⟨n, N, 1 / (K : ℝ), hn, ?_, by positivity, ?_, ?_⟩
  · unfold N
    rw [Nat.cast_mul C (n ^ 2), Nat.cast_pow]
    exact mul_lt_mul_of_pos_right hC (pow_pos hnR _)
  · have hd : 2 * v - 2 - 1 = d := by unfold d; omega
    have hr : 2 * ((v^2 * N^(v-2) : ℕ) : ℝ) ≤ (K : ℝ)^d := by
      exact_mod_cast hnat
    rw [hd, div_pow, one_pow, ← mul_div_assoc, mul_one, div_le_iff₀ (pow_pos hkR d), one_mul]
    exact hr
  · exact pairs_bound K t n N hk rfl hn (hN.le.trans_lt hpow)

end SparseRamsey
end

section
namespace SparseRamsey

open scoped Classical
open Finset

variable {V : Type} [Fintype V] {N : ℕ}

noncomputable def red (E : Finset (Sym2 V)) (N : ℕ) : Finset (Finset (Sym2 (Fin N))) :=
  univ.image (fun i : V ↪ Fin N => E.image (Sym2.map i))

-- Once the images of a and b are fixed, the remaining values determine
-- the embedding. Allow arbitrary functions on the remaining vertices.
private lemma fixed_pair_bound (a b : V) (hab : a ≠ b) (u v : Fin N) :
    (univ.filter (fun i : V ↪ Fin N => i a = u ∧ i b = v)).card ≤
      N^(Fintype.card V - 2) := by
  let S : Finset V := ({a, b} : Finset V)ᶜ
  let r : (V ↪ Fin N) → (↥S → Fin N) := fun i z => i z.val
  calc
    _ ≤ (univ : Finset (↥S → Fin N)).card := by
      apply card_le_card_of_injOn r (fun _ _ => mem_univ _)
      intro i hi j hj heq
      obtain ⟨hia, hib⟩ := (mem_filter.mp hi).2
      obtain ⟨hja, hjb⟩ := (mem_filter.mp hj).2
      apply Function.Embedding.ext
      intro z
      by_cases hza : z = a
      · subst z
        exact hia.trans hja.symm
      by_cases hzb : z = b
      · subst z
        exact hib.trans hjb.symm
      have hz : z ∈ S := by simp [S, hza, hzb]
      exact congrFun heq ⟨z, hz⟩
    _ = _ := by
      rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
      unfold S
      rw [card_compl, card_pair hab]

-- Order the ends of the source edge to match the chosen order of u and v.
-- The source is loopless, so the two pinned vertices are always distinct.
omit [Fintype V] in
private lemma hit_pair (E : Finset (Sym2 V)) (he : ∀ a ∈ E, ¬ a.IsDiag)
    (u v : Fin N) (i : V ↪ Fin N) (hi : s(u, v) ∈ E.image (Sym2.map i)) :
    ∃ a b : V, a ≠ b ∧ i a = u ∧ i b = v := by
  obtain ⟨e, heE, heq⟩ := mem_image.mp hi
  induction e using Sym2.inductionOn with | hf a b
  have hab : a ≠ b := fun h => he _ heE (Sym2.mk_isDiag_iff.mpr h)
  rw [Sym2.map_mk] at heq
  rcases Sym2.eq_iff.mp heq with h | h
  · exact ⟨a, b, hab, h.1, h.2⟩
  · exact ⟨b, a, hab.symm, h.2, h.1⟩

theorem red_le (E : Finset (Sym2 V)) (he : ∀ a ∈ E, ¬ a.IsDiag) (x : Sym2 (Fin N)) :
    ((red E N).filter (fun f => x ∈ f)).card ≤
      (Fintype.card V)^2 * N^(Fintype.card V - 2) := by
  induction x using Sym2.inductionOn with | hf u v
  let P : Finset (V × V) := univ.filter fun z : V × V => z.1 ≠ z.2
  let F : V × V → Finset (V ↪ Fin N) :=
    fun z => univ.filter fun i : V ↪ Fin N => i z.1 = u ∧ i z.2 = v
  let edges : (V ↪ Fin N) → Finset (Sym2 (Fin N)) := fun i => E.image (Sym2.map i)
  have hsub : (red E N).filter (fun f => s(u, v) ∈ f) ⊆ (P.biUnion F).image edges := by
    intro f hf
    obtain ⟨hr, hx⟩ := mem_filter.mp hf
    unfold red at hr
    obtain ⟨i, _, rfl⟩ := mem_image.mp hr
    obtain ⟨a, b, hab, ha, hb⟩ := hit_pair E he u v i hx
    have hp : (a, b) ∈ P := mem_filter.mpr ⟨mem_univ _, hab⟩
    have hi : i ∈ F (a, b) := mem_filter.mpr ⟨mem_univ _, ha, hb⟩
    exact mem_image.mpr ⟨i, mem_biUnion.mpr ⟨(a, b), hp, hi⟩, rfl⟩
  have hP : P.card ≤ (Fintype.card V)^2 := by
    simpa only [Fintype.card_prod, sq] using P.card_le_univ
  calc
    _ ≤ ((P.biUnion F).image edges).card := card_le_card hsub
    _ ≤ (P.biUnion F).card := card_image_le
    _ ≤ P.card * N^(Fintype.card V - 2) := by
      apply card_biUnion_le_card_mul
      intro z hz
      exact fixed_pair_bound z.1 z.2 (mem_filter.mp hz).2 u v
    _ ≤ _ := Nat.mul_le_mul_right _ hP

end SparseRamsey
end

section
noncomputable section

namespace SparseRamsey

open Finset
open scoped Classical

variable {α : Type} [DecidableEq α]

/-- Red subsets of S that contain no forbidden pattern. -/
private def allowed (F : Finset (Finset α)) (S : Finset α) : Finset (Finset α) :=
  S.powerset.filter fun A => ∀ f ∈ F, ¬ f ⊆ A

private lemma mem_allowed {F : Finset (Finset α)} {S A : Finset α} :
    A ∈ allowed F S ↔ A ⊆ S ∧ ∀ f ∈ F, ¬ f ⊆ A := by
  rw [allowed, mem_filter, mem_powerset]

private def mass (p : ℝ) (U : Finset (Finset α)) : ℝ := ∑ A ∈ U, p ^ A.card

omit [DecidableEq α] in
private lemma mass_nonneg {p : ℝ} (hp : 0 < p) (U : Finset (Finset α)) :
    0 ≤ mass p U :=
  Finset.sum_nonneg fun _ _ => pow_nonneg hp.le _

omit [DecidableEq α] in
private lemma mass_mono {p : ℝ} (hp : 0 < p) {U W : Finset (Finset α)}
    (h : U ⊆ W) : mass p U ≤ mass p W :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => pow_nonneg hp.le _

/-- A union bound with weights. Overlaps are allowed. -/
private lemma mass_cover {p : ℝ} (hp : 0 < p) (U J : Finset (Finset α))
    (W : Finset α → Finset (Finset α)) (h : ∀ A ∈ U, ∃ j ∈ J, A ∈ W j) :
    mass p U ≤ ∑ j ∈ J, mass p (W j) := by
  calc
    _ ≤ ∑ A ∈ U, ∑ j ∈ J, if A ∈ W j then p ^ A.card else 0 := by
      refine Finset.sum_le_sum fun A hA => ?_
      obtain ⟨j, hj, hjA⟩ := h A hA
      have hh := Finset.single_le_sum
        (f := fun i => if A ∈ W i then p ^ A.card else 0)
        (fun _ _ => ite_nonneg (pow_nonneg hp.le _) le_rfl) hj
      simpa only [if_pos hjA] using hh
    _ = ∑ j ∈ J, ∑ A ∈ U, if A ∈ W j then p ^ A.card else 0 := Finset.sum_comm
    _ ≤ ∑ j ∈ J, mass p (W j) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← Finset.sum_filter]
      exact mass_mono hp fun _ ha => (Finset.mem_filter.mp ha).2

/-- Deleting all elements of t gives an injection on sets containing t.
The weight of each set is multiplied by the same factor on restoring t. -/
private lemma mass_containing {p : ℝ} (hp : 0 < p) (F : Finset (Finset α))
    (S t : Finset α) :
    mass p ((allowed F S).filter fun A => t ⊆ A) ≤ p ^ t.card * mass p (allowed F S) := by
  let V := (allowed F S).filter fun A => t ⊆ A
  have ht : ∀ A ∈ V, t ⊆ A := fun _ hA => (mem_filter.mp hA).2
  have hi : Set.InjOn (fun A => A \ t) (V : Set (Finset α)) := by
    intro A hA B hB he
    exact (sdiff_union_of_subset (ht A hA)).symm.trans <|
      (congrArg (fun D => D ∪ t) he).trans (sdiff_union_of_subset (ht B hB))
  have hs : V.image (fun A => A \ t) ⊆ allowed F S := by
    intro A hA
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hA
    obtain ⟨hBS, hBF⟩ := mem_allowed.mp (mem_filter.mp hB).1
    exact mem_allowed.mpr ⟨sdiff_subset.trans hBS,
      fun f hf hsub => hBF f hf (hsub.trans sdiff_subset)⟩
  calc
    mass p V = p ^ t.card * mass p (V.image fun A => A \ t) := by
      unfold mass
      rw [Finset.sum_image hi, Finset.mul_sum]
      refine Finset.sum_congr rfl fun A hA => ?_
      rw [mul_comm, ← pow_add, Finset.card_sdiff_add_card_eq_card (ht A hA)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (mass_mono hp hs) (pow_nonneg hp.le _)

/-- Subsets that can be extended by one new red coordinate. -/
private def extendible (F : Finset (Finset α)) (S : Finset α) (x : α) : Finset (Finset α) :=
  (allowed F S).filter fun A => insert x A ∈ allowed F (insert x S)

private lemma blocked_cover (F : Finset (Finset α)) (S : Finset α) (x : α) :
    ∀ A ∈ allowed F S \ extendible F S x, ∃ f ∈ F.filter (fun f => x ∈ f),
      A ∈ (allowed F S).filter (fun A => f.erase x ⊆ A) := by
  intro A hA
  obtain ⟨ha, hn⟩ := mem_sdiff.mp hA
  obtain ⟨hs, hgood⟩ := mem_allowed.mp ha
  by_contra h
  apply hn
  refine mem_filter.mpr ⟨ha, mem_allowed.mpr ⟨insert_subset_insert x hs, ?_⟩⟩
  intro f hf hsub
  apply h
  have hx : x ∈ f := by
    by_contra hnx
    apply hgood f hf
    intro y hy
    exact (mem_insert.mp (hsub hy)).resolve_left fun he => hnx (he ▸ hy)
  refine ⟨f, mem_filter.mpr ⟨hf, hx⟩, mem_filter.mpr ⟨ha, ?_⟩⟩
  intro y hy
  obtain ⟨hne, hyf⟩ := mem_erase.mp hy
  exact (mem_insert.mp (hsub hyf)).resolve_left hne

private lemma half_extendible {F : Finset (Finset α)} {e L : ℕ} {p : ℝ}
    (hp : 0 < p) (hF : ∀ f ∈ F, f.card = e)
    (hL : ∀ x : α, (F.filter (fun f => x ∈ f)).card ≤ L)
    (hcost : 2 * (L : ℝ) * p ^ (e-1) ≤ 1) (S : Finset α) (x : α) :
    mass p (allowed F S) / 2 ≤ mass p (extendible F S x) := by
  let J := F.filter fun f => x ∈ f
  let U := allowed F S
  let W := extendible F S x
  have hblock : mass p (U \ W) ≤ 1/2 * mass p U := by
    calc
      _ ≤ ∑ f ∈ J, mass p (U.filter fun A => f.erase x ⊆ A) :=
        mass_cover hp (U \ W) J (fun f => U.filter fun A => f.erase x ⊆ A)
          (blocked_cover F S x)
      _ ≤ ∑ _f ∈ J, p ^ (e-1) * mass p U := by
        refine Finset.sum_le_sum fun f hf => ?_
        obtain ⟨hff, hxf⟩ := mem_filter.mp hf
        have hbound := mass_containing hp F S (f.erase x)
        rw [Finset.card_erase_of_mem hxf, hF f hff] at hbound
        exact hbound
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
        have hj : (J.card : ℝ) ≤ L := by exact_mod_cast hL x
        apply mul_le_mul_of_nonneg_right _ (mass_nonneg hp U)
        exact (mul_le_mul_of_nonneg_right hj (pow_nonneg hp.le _)).trans (by linarith)
  have hw : W ⊆ U := Finset.filter_subset _ _
  have heq : mass p (U \ W) + mass p W = mass p U := by
    unfold mass
    rw [← Finset.sum_union sdiff_disjoint, Finset.sdiff_union_of_subset hw]
  change mass p U / 2 ≤ mass p W
  linarith only [hblock, heq]

private lemma mass_insert {F : Finset (Finset α)} {e L : ℕ} {p : ℝ}
    (hp : 0 < p) (hF : ∀ f ∈ F, f.card = e)
    (hL : ∀ x : α, (F.filter (fun f => x ∈ f)).card ≤ L)
    (hcost : 2 * (L : ℝ) * p ^ (e-1) ≤ 1)
    (S : Finset α) (x : α) (hx : x ∉ S) :
    (1+p/2) * mass p (allowed F S) ≤ mass p (allowed F (insert x S)) := by
  let U := allowed F S
  let W := extendible F S x
  let V := W.image (fun A => insert x A)
  have hxU : ∀ A ∈ U, x ∉ A := fun _ ha hxa => hx ((mem_allowed.mp ha).1 hxa)
  have hxW : ∀ A ∈ W, x ∉ A := fun A ha => hxU A (mem_filter.mp ha).1
  have hi : Set.InjOn (fun A => insert x A) (W : Set (Finset α)) := by
    intro A hA B hB he
    have := congrArg (fun D : Finset α => D.erase x) he
    simpa only [erase_insert (hxW A hA), erase_insert (hxW B hB)] using this
  have hV : mass p V = p * mass p W := by
    unfold V mass
    rw [Finset.sum_image hi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [Finset.card_insert_of_notMem (hxW A hA), pow_succ']
  have hd : Disjoint U V := by
    refine Finset.disjoint_left.mpr ?_
    intro A ha hv
    obtain ⟨B, _, rfl⟩ := mem_image.mp hv
    exact hxU _ ha (mem_insert_self _ _)
  have hs : U ∪ V ⊆ allowed F (insert x S) := by
    intro A hA
    rcases mem_union.mp hA with ha | hv
    · obtain ⟨hAS, hg⟩ := mem_allowed.mp ha
      exact mem_allowed.mpr ⟨hAS.trans (Finset.subset_insert _ _), hg⟩
    · obtain ⟨B, hB, rfl⟩ := mem_image.mp hv
      exact (mem_filter.mp hB).2
  have hh : mass p U / 2 ≤ mass p W := half_extendible hp hF hL hcost S x
  calc
    (1+p/2) * mass p U ≤ mass p U + p * mass p W := by
      linarith only [mul_le_mul_of_nonneg_left hh hp.le]
    _ = mass p U + mass p V := by rw [hV]
    _ = mass p (U ∪ V) := (Finset.sum_union hd).symm
    _ ≤ _ := mass_mono hp hs

private lemma mass_complement [Fintype α] {F : Finset (Finset α)} {e L : ℕ} {p : ℝ}
    (hp : 0 < p) (hF : ∀ f ∈ F, f.card = e)
    (hL : ∀ x : α, (F.filter (fun f => x ∈ f)).card ≤ L)
    (hcost : 2 * (L : ℝ) * p ^ (e-1) ≤ 1) (b : Finset α) :
    (1+p/2)^b.card * mass p (allowed F (univ \ b)) ≤ mass p (allowed F univ) := by
  induction b using Finset.induction_on with
  | empty => simp
  | @insert x b hx ih =>
    let S := univ \ insert x b
    have hxs : x ∉ S := by simp [S]
    have hs : insert x S = univ \ b := by
      ext y
      by_cases hy : y = x
      · simp [hy, hx]
      · simp [S, hy]
    rw [Finset.card_insert_of_notMem hx, pow_succ, mul_assoc]
    have hstep := mass_insert hp hF hL hcost S x hxs
    rw [hs] at hstep
    exact (mul_le_mul_of_nonneg_left hstep (by positivity)).trans ih

/-- A weighted avoidance criterion. Red patterns in F must never be contained
in the chosen subset. Each blue pattern in B must be hit at least once. -/
theorem weighted [Fintype α] (F B : Finset (Finset α)) (e m L D : ℕ) (p : ℝ)
    (he : 1 ≤ e) (hp : 0 < p) (hF : ∀ f ∈ F, f.card = e)
    (hL : ∀ x : α, (F.filter (fun f => x ∈ f)).card ≤ L)
    (hB : ∀ b ∈ B, m ≤ b.card) (hD : B.card ≤ D)
    (hcost : 2 * (L : ℝ) * p ^ (e-1) ≤ 1) (hroom : (D : ℝ) < (1+p/2)^m) :
    ∃ A : Finset α, (∀ f ∈ F, ¬ f ⊆ A) ∧ ∀ b ∈ B, ∃ x ∈ b, x ∈ A := by
  have hzero : (∅ : Finset α) ∈ allowed F univ := by
    refine mem_allowed.mpr ⟨empty_subset _, fun f hf hsub => ?_⟩
    have hh := card_le_card hsub
    rw [hF f hf, card_empty] at hh
    omega
  have hz : 0 < mass p (allowed F univ) :=
    Finset.sum_pos (fun _ _ => pow_pos hp _) ⟨∅, hzero⟩
  by_contra hn
  have hc : ∀ A ∈ allowed F univ, ∃ b ∈ B, A ∈ allowed F (univ \ b) := by
    intro A ha
    have hg := (mem_allowed.mp ha).2
    by_contra h
    apply hn
    refine ⟨A, hg, ?_⟩
    intro b hb
    by_contra hm
    apply h
    refine ⟨b, hb, mem_allowed.mpr ⟨?_, hg⟩⟩
    intro x hxa
    exact mem_sdiff.mpr ⟨mem_univ _, fun hxb => hm ⟨x, hxb, hxa⟩⟩
  have hw := mass_cover hp (allowed F univ) B (fun b => allowed F (univ \ b)) hc
  have hext : (1+p/2)^m * mass p (allowed F univ) ≤ D * mass p (allowed F univ) := by
    calc
      _ ≤ (1+p/2)^m * ∑ b ∈ B, mass p (allowed F (univ \ b)) :=
        mul_le_mul_of_nonneg_left hw (by positivity)
      _ = ∑ b ∈ B, (1+p/2)^m * mass p (allowed F (univ \ b)) := Finset.mul_sum _ _ _
      _ ≤ ∑ _b ∈ B, mass p (allowed F univ) := by
        refine Finset.sum_le_sum fun b hb => ?_
        refine le_trans ?_ (mass_complement hp hF hL hcost b)
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by linarith : 1 ≤ 1+p/2) (hB b hb)) (mass_nonneg hp _)
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hD) hz.le
  exact (not_lt_of_ge hext) (mul_lt_mul_of_pos_right hroom hz)

end SparseRamsey

end
end

section
namespace SparseRamsey

open SimpleGraph Finset
open scoped Classical

/-- Count both endpoints of each edge in the subgraph induced by s. -/
lemma induced_sum {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Finset V) :
    (∑ x ∈ s, (s.filter (G.Adj x)).card) = 2 * (G.induce (s : Set V)).edgeFinset.card := by
  rw [← (G.induce (s : Set V)).sum_degrees_eq_twice_card_edges,
    ← Finset.sum_finset_coe (fun x => (s.filter (G.Adj x)).card) s]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  symm
  refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
  · intro y hy
    rw [mem_neighborFinset] at hy
    exact mem_filter.mpr ⟨y.property, hy⟩
  · intro y _ z _ h
    exact Subtype.ext h
  · intro y hy
    obtain ⟨hys, hxy⟩ := mem_filter.mp hy
    refine ⟨⟨y, hys⟩, ?_, rfl⟩
    rw [mem_neighborFinset]
    exact hxy

end SparseRamsey
end

section
namespace SparseRamsey

open Finset SimpleGraph
open scoped Classical

variable {V : Type} [Fintype V] {n N : ℕ}

lemma pattern_size (E : Finset (Sym2 V)) (b : Finset (Sym2 (Fin N))) (hb : b ∈ red E N) :
    b.card = E.card := by
  obtain ⟨i, _, rfl⟩ := mem_image.mp hb
  exact card_image_of_injective _ (Sym2.map.injective i.injective)

lemma pattern_number (E : Finset (Sym2 (Fin n))) : (red E N).card ≤ N^n := by
  have le : Fintype.card (Fin n ↪ Fin N) ≤ Fintype.card (Fin n → Fin N) :=
    Fintype.card_le_of_injective (fun i : Fin n ↪ Fin N => (i : Fin n → Fin N))
      (fun i j h => Function.Embedding.ext (congrFun h))
  exact card_image_le.trans (by simpa [Fintype.card_fun] using le)

omit [Fintype V] in
lemma forbid_red (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Finset V) (E : Finset (Sym2 (↥s)))
    (hE : E ⊆ (G.induce (s : Set V)).edgeFinset)
    (A : Finset (Sym2 (Fin N))) (hA : ∀ F ∈ red E N, ¬ F ⊆ A) :
    ¬ G.IsContained (fromEdgeSet (A : Set (Sym2 (Fin N)))) := by
  rintro ⟨f⟩
  let i : (↥s) ↪ Fin N := ⟨fun x => f x.val, f.injective.comp Subtype.val_injective⟩
  apply hA _ (mem_image.mpr ⟨i, mem_univ _, rfl⟩)
  intro x hx
  obtain ⟨e, he, rfl⟩ := mem_image.mp hx
  induction e using Sym2.inductionOn with
  | _ u v =>
    have h : G.Adj u.val v.val := mem_edgeFinset.mp (hE he)
    exact (f.toHom.map_rel' h).1

lemma forbid_blue (A : Finset (Sym2 (Fin N)))
    (hA : ∀ b ∈ red (completeGraph (Fin n)).edgeFinset N, ∃ x ∈ b, x ∈ A) :
    ¬ (completeGraph (Fin n)).IsContained (fromEdgeSet (A : Set (Sym2 (Fin N))))ᶜ := by
  rintro ⟨f⟩
  obtain ⟨x, hx, hxA⟩ := hA _ (mem_image.mpr ⟨f.toEmbedding, mem_univ _, rfl⟩)
  obtain ⟨e, he, rfl⟩ := mem_image.mp hx
  induction e using Sym2.inductionOn with
  | _ u v =>
    have h : (completeGraph (Fin n)).Adj u v := mem_edgeFinset.mp he
    obtain ⟨hne, hn⟩ := (compl_adj _ _ _).mp (f.toHom.map_rel' h)
    exact hn ⟨hxA, hne⟩

end SparseRamsey
end

section
open Finset SimpleGraph SparseRamsey
open scoped Classical

theorem OMA.solution : OMA.R_Erdos568_erdos_568_R2_H2_R1_H2_R1.H1 := by
  intro V _ G _ a ha hR s hs
  rw [induced_sum G s]
  by_contra! hbad
  let v := s.card
  let e := 2 * v - 2
  have he : 1 ≤ e := by unfold e v; omega
  have he' : e ≤ (G.induce (s : Set V)).edgeFinset.card := by unfold e v; omega
  obtain ⟨E, hE, hsize⟩ := Finset.exists_subset_card_eq he'
  have hnodiag : ∀ x ∈ E, ¬ x.IsDiag := fun x hx =>
    (G.induce (s : Set V)).not_isDiag_of_mem_edgeFinset (hE hx)
  obtain ⟨n, N, p, _, hN, hp, hcost, hroom⟩ := parameters v hs a ha
  let U := (completeGraph (Fin n)).edgeFinset
  have hU : U.card = n.choose 2 := by
    simpa [U, completeGraph] using (card_edgeFinset_top_eq_card_choose_two (V := Fin n))
  have hL (x : Sym2 (Fin N)) : ((red E N).filter (fun f => x ∈ f)).card ≤ v^2 * N^(v-2) := by
    simpa [v] using red_le E hnodiag x
  obtain ⟨A, hred, hblue⟩ := weighted (red E N) (red U N)
    e (n.choose 2) (v^2 * N^(v-2)) (N^n) p he hp
    (fun f hf => (pattern_size E f hf).trans hsize) hL
    (fun b hb => ((pattern_size U b hb).trans hU).ge)
    (pattern_number U) hcost hroom
  have hle : graphRamsey G (completeGraph (Fin n)) ≤ N := by
    exact_mod_cast (hR n).trans hN.le
  let R := fromEdgeSet (A : Set (Sym2 (Fin N)))
  rcases OMA.R_Erdos568_erdos_568_R2_H2_R1_H2_R1.ramsey_embed_of_le
      G (completeGraph (Fin n)) R (by
        have aux (l : ℕ) (hl : l = n) :
            graphRamsey G (completeGraph (Fin l)) ≤ Fintype.card (Fin N) := by
          subst l
          simpa using hle
        exact aux _ (Fintype.card_fin n)) with h | h
  · exact forbid_red G s E hE A hred h
  · exact forbid_blue A hblue h
end
