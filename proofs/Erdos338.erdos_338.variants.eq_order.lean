import FormalConjectures.ErdosProblems.«338»

/-!
用普通表示函数的有限交错卷积判别两种阶是否相等。

记 C(h,n) 为至多 h 项的普通无序表示数。用 C 的一阶差分作卷积核，
将两个坐标都放大两倍，并删去常数项，得到算子 T。判据只用 C 的数值。
其依据是把每个重数唯一写成两倍的商加上余数，从而得到 C = D + T D，
其中 D 是不重复表示数。每作用一次 T 至少消耗两项，故逆变换是有限和。
-/

open Filter
open scoped Classical

noncomputable section
namespace PairSieve

def box (A : Set ℕ) (h n : ℕ) : Finset (Multiset ℕ) :=
  (h • (Finset.range (n + 1)).val).powerset.toFinset.filter fun s =>
    (∀ x ∈ s, x ∈ A) ∧ s.card ≤ h ∧ s.sum ≤ n

def reps (A : Set ℕ) (h n : ℕ) : Finset (Multiset ℕ) :=
  (box A h n).filter fun s => s.sum = n

def ordinary (A : Set ℕ) (h n : ℕ) : ℤ := (reps A h n).card

def indices (h n : ℕ) : Finset (ℕ × ℕ) :=
  Finset.Icc 1 (h / 2) ×ˢ Finset.range (n / 2 + 1)

def step (c f : ℕ → ℕ → ℤ) (h n : ℕ) : ℤ :=
  ∑ p ∈ indices h n, (c p.1 p.2 - c (p.1 - 1) p.2) * f (h - 2 * p.1) (n - 2 * p.2)

def alternating (c : ℕ → ℕ → ℤ) (h n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (h / 2 + 1), (-1 : ℤ) ^ j * (step c)^[j] c h n

end PairSieve

/-- 每当某一行普通表示数最终为正，该行的交错卷积也最终为正。 -/
def OMA.answer : Set ℕ → Prop := fun A =>
  ∀ h : ℕ, (∀ᶠ n in atTop, 0 < PairSieve.ordinary A h n) →
    ∀ᶠ n in atTop, 0 < PairSieve.alternating (PairSieve.ordinary A) h n

namespace PairSieve

variable {A : Set ℕ} {h n : ℕ} {s : Multiset ℕ}

lemma mem_box : s ∈ box A h n ↔ (∀ x ∈ s, x ∈ A) ∧ s.card ≤ h ∧ s.sum ≤ n := by
  refine ⟨fun hs => (Finset.mem_filter.mp hs).2, fun hs => Finset.mem_filter.mpr ⟨?_, hs⟩⟩
  rw [Multiset.mem_toFinset, Multiset.mem_powerset, Multiset.le_iff_count]
  intro x
  by_cases hx : x ∈ s
  · have hx' : x ∈ (Finset.range (n + 1)).val :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le ((Multiset.le_sum_of_mem hx).trans hs.2.2))
    rw [Multiset.count_nsmul]
    exact (Multiset.count_le_card x s).trans (hs.2.1.trans
      (Nat.le_mul_of_pos_right h (Multiset.count_pos.mpr hx')))
  · simp [Multiset.count_eq_zero_of_notMem hx]

lemma mem_reps : s ∈ reps A h n ↔ (∀ x ∈ s, x ∈ A) ∧ s.card ≤ h ∧ s.sum = n := by
  rw [reps, Finset.mem_filter, mem_box]
  exact ⟨fun ⟨⟨ha, hc, _⟩, he⟩ => ⟨ha, hc, he⟩,
    fun ⟨ha, hc, he⟩ => ⟨⟨ha, hc, he.le⟩, he⟩⟩

def pairs (A : Set ℕ) (h n : ℕ) :=
  (box A (h / 2) (n / 2)).filter fun q => 1 ≤ q.card

def simple (A : Set ℕ) (h n : ℕ) := (reps A h n).filter Multiset.Nodup

def distinctCount (A : Set ℕ) (h n : ℕ) : ℤ := (simple A h n).card

lemma mem_pairs : s ∈ pairs A h n ↔
    (∀ x ∈ s, x ∈ A) ∧ s.card ≤ h / 2 ∧ s.sum ≤ n / 2 ∧ 1 ≤ s.card := by
  simp only [pairs, Finset.mem_filter, mem_box, and_assoc]

lemma mem_simple : s ∈ simple A h n ↔
    (∀ x ∈ s, x ∈ A) ∧ s.card ≤ h ∧ s.sum = n ∧ s.Nodup := by
  simp only [simple, Finset.mem_filter, mem_reps, and_assoc]

lemma decompose (s : Multiset ℕ) :
    ∃ q r : Multiset ℕ, r.Nodup ∧ q + q + r = s := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, 0, by simp, by simp⟩
  | cons x s ih =>
    obtain ⟨q, r, hr, rfl⟩ := ih
    by_cases hx : x ∈ r
    · obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hx
      exact ⟨x ::ₘ q, t, (Multiset.nodup_cons.mp hr).2,
        by simp only [Multiset.cons_add, Multiset.add_cons]⟩
    · exact ⟨q, x ::ₘ r, Multiset.nodup_cons.mpr ⟨hx, hr⟩, Multiset.add_cons _ _ _⟩

lemma unique_pair {q r u v : Multiset ℕ} (hr : r.Nodup) (hv : v.Nodup)
    (he : q + q + r = u + u + v) : q = u ∧ r = v := by
  have hc (x : ℕ) : q.count x = u.count x ∧ r.count x = v.count x := by
    have hx := Multiset.ext.mp he x
    simp only [Multiset.count_add] at hx
    have := Multiset.nodup_iff_count_le_one.mp hr x
    have := Multiset.nodup_iff_count_le_one.mp hv x
    omega
  exact ⟨Multiset.ext.mpr fun x => (hc x).1, Multiset.ext.mpr fun x => (hc x).2⟩

lemma repeated_iff (q r : Multiset ℕ) (hr : r.Nodup) :
    ¬ (q + q + r).Nodup ↔ 1 ≤ q.card := by
  constructor
  · intro hn
    by_contra! hq
    have he : q = 0 := Multiset.card_eq_zero.mp (by omega)
    subst q
    exact hn (by simpa using hr)
  · intro hq hn
    obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp hq
    have hc := Multiset.nodup_iff_count_le_one.mp hn x
    simp only [Multiset.count_add] at hc
    have := Multiset.count_pos.mpr hx
    omega

lemma join_iff (q r : Multiset ℕ) (hr : r.Nodup) :
    q + q + r ∈ (reps A h n).filter (fun t => ¬ t.Nodup) ↔
      q ∈ pairs A h n ∧ r ∈ simple A (h - 2 * q.card) (n - 2 * q.sum) := by
  rw [Finset.mem_filter, mem_reps, repeated_iff q r hr, mem_pairs, mem_simple]
  have ha : (∀ x ∈ q + q + r, x ∈ A) ↔ (∀ x ∈ q, x ∈ A) ∧ (∀ x ∈ r, x ∈ A) := by
    simp only [Multiset.mem_add, or_self]
    exact ⟨fun h => ⟨fun x hx => h x (.inl hx), fun x hx => h x (.inr hx)⟩,
      fun ⟨a, b⟩ x hx => hx.elim (a x) (b x)⟩
  rw [ha, Multiset.card_add, Multiset.card_add, Multiset.sum_add, Multiset.sum_add]
  constructor
  · rintro ⟨⟨⟨a, b⟩, hc, he⟩, hp⟩
    exact ⟨⟨a, by omega, by omega, hp⟩, b, by omega, by omega, hr⟩
  · rintro ⟨⟨a, hc, hs, hp⟩, b, hc', he, _⟩
    exact ⟨⟨⟨a, b⟩, by omega, by omega⟩, hp⟩

lemma count_repeated (A : Set ℕ) (h n : ℕ) :
    (∑ q ∈ pairs A h n, (simple A (h - 2 * q.card) (n - 2 * q.sum)).card) =
      ((reps A h n).filter fun t => ¬ t.Nodup).card := by
  rw [← Finset.card_sigma (σ := fun _ => Multiset ℕ)]
  refine Finset.card_bij (fun p _ => p.1 + p.1 + p.2) ?_ ?_ ?_
  · intro p hp
    have hm := Finset.mem_sigma.mp hp
    exact (join_iff _ _ (Finset.mem_filter.mp hm.2).2).mpr hm
  · rintro ⟨q, r⟩ hp ⟨u, v⟩ hp' he
    have hr := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
    have hv := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp').2).2
    obtain ⟨rfl, rfl⟩ := unique_pair hr hv he
    rfl
  · intro s hs
    obtain ⟨q, r, hr, rfl⟩ := decompose s
    exact ⟨⟨q, r⟩, Finset.mem_sigma.mpr ((join_iff q r hr).mp hs), rfl⟩

/-- 固定成对部分的项数与和。其表示数是普通表示数沿项数方向的一阶差分。 -/
lemma fiber_count {k m : ℕ} (hp : (k, m) ∈ indices h n) :
    (((pairs A h n).filter fun q => (q.card, q.sum) = (k, m)).card : ℤ) =
      ordinary A k m - ordinary A (k - 1) m := by
  simp only [indices, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hp
  have he : ((pairs A h n).filter fun q => (q.card, q.sum) = (k, m)) =
      (reps A k m).filter fun q => q.card = k := by
    ext q
    simp only [Finset.mem_filter, mem_pairs, mem_reps, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨a, _, _, _⟩, hc, hs⟩
      exact ⟨⟨a, hc.le, hs⟩, hc⟩
    · rintro ⟨⟨a, _, hs⟩, hc⟩
      exact ⟨⟨a, by omega, by omega, by omega⟩, hc, hs⟩
  have hl : ((reps A k m).filter fun q => ¬ q.card = k) = reps A (k - 1) m := by
    ext q
    simp only [Finset.mem_filter, mem_reps]
    exact ⟨fun ⟨⟨a, hc, hs⟩, hn⟩ => ⟨a, by omega, hs⟩,
      fun ⟨a, hc, hs⟩ => ⟨⟨a, by omega, hs⟩, by omega⟩⟩
  have hc := Finset.card_filter_add_card_filter_not (s := reps A k m) (fun q => q.card = k)
  rw [hl] at hc
  rw [he, ordinary, ordinary]
  omega

lemma step_eq_sum (A : Set ℕ) (f : ℕ → ℕ → ℤ) (h n : ℕ) :
    step (ordinary A) f h n =
      ∑ q ∈ pairs A h n, f (h - 2 * q.card) (n - 2 * q.sum) := by
  have hm : ∀ q ∈ pairs A h n, (q.card, q.sum) ∈ indices h n := by
    intro q hq
    obtain ⟨_, hc, hs, hp⟩ := mem_pairs.mp hq
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp, hc⟩,
      Finset.mem_range.mpr (Nat.lt_succ_of_le hs)⟩
  refine Eq.trans ?_ (Finset.sum_fiberwise_of_maps_to' (g := fun q : Multiset ℕ => (q.card, q.sum))
    hm (fun p => f (h - 2 * p.1) (n - 2 * p.2)))
  unfold step
  refine Finset.sum_congr rfl ?_
  rintro ⟨k, m⟩ hp
  rw [Finset.sum_const, nsmul_eq_mul, fiber_count hp]

lemma convolution (A : Set ℕ) :
    ordinary A = distinctCount A + step (ordinary A) (distinctCount A) := by
  funext h n
  simp only [Pi.add_apply, step_eq_sum, distinctCount, ordinary]
  rw [← Nat.cast_sum, count_repeated, ← Nat.cast_add]
  exact congrArg (Nat.cast : ℕ → ℤ)
    (Finset.card_filter_add_card_filter_not (s := reps A h n) Multiset.Nodup).symm

lemma step_add (c f g : ℕ → ℕ → ℤ) :
    step c (f + g) = step c f + step c g := by
  funext h n
  simp only [step, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma layer (A : Set ℕ) (j : ℕ) :
    (step (ordinary A))^[j] (ordinary A) =
      (step (ordinary A))^[j] (distinctCount A) +
        (step (ordinary A))^[j+1] (distinctCount A) := by
  induction j with
  | zero => exact convolution A
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, step_add]
    rw [← Function.iterate_succ_apply' (step (ordinary A)),
      ← Function.iterate_succ_apply' (step (ordinary A))]

lemma telescope (A : Set ℕ) (h n d : ℕ) :
    (∑ j ∈ Finset.range (d + 1), (-1 : ℤ) ^ j * (step (ordinary A))^[j] (ordinary A) h n) =
      distinctCount A h n +
        (-1 : ℤ) ^ d * (step (ordinary A))^[d+1] (distinctCount A) h n := by
  induction d with
  | zero =>
    rw [Finset.sum_range_one, pow_zero, one_mul, one_mul, layer, Pi.add_apply, Pi.add_apply,
      Function.iterate_zero_apply]
  | succ d ih =>
    rw [Finset.sum_range_succ, ih, layer, Pi.add_apply, Pi.add_apply, pow_succ]
    ring

lemma vanishing (c f : ℕ → ℕ → ℤ) (j : ℕ) (hj : h < 2 * j) :
    (step c)^[j] f h n = 0 := by
  induction j generalizing h n with
  | zero => omega
  | succ j ih =>
    rw [Function.iterate_succ_apply', step]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hk := (Finset.mem_Icc.mp (Finset.mem_product.mp hp).1)
    rw [ih (h := h - 2 * p.1) (by omega), mul_zero]

lemma inversion (A : Set ℕ) (h n : ℕ) :
    alternating (ordinary A) h n = distinctCount A h n := by
  rw [alternating, telescope, vanishing _ _ (h / 2 + 1) (by omega), mul_zero, add_zero]

lemma ordinary_pos :
    0 < ordinary A h n ↔ ∃ s : Multiset ℕ, (∀ x ∈ s, x ∈ A) ∧ s.card ≤ h ∧ s.sum = n := by
  rw [ordinary, Nat.cast_pos, Finset.card_pos]
  exact exists_congr fun _ => mem_reps

lemma distinct_pos :
    0 < distinctCount A h n ↔
      ∃ S : Finset ℕ, (∀ x ∈ S, x ∈ A) ∧ S.card ≤ h ∧ ∑ x ∈ S, x = n := by
  rw [distinctCount, Nat.cast_pos, Finset.card_pos]
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨ha, hc, he, hd⟩ := mem_simple.mp hs
    let S : Finset ℕ := ⟨s, hd⟩
    exact ⟨S, ha, hc, (Finset.sum_val S).symm.trans he⟩
  · rintro ⟨S, ha, hc, he⟩
    exact ⟨S.val, mem_simple.mpr ⟨ha, hc, (Finset.sum_val S).trans he, S.nodup⟩⟩

lemma criterion (A : Set ℕ) : OMA.answer A ↔
    ∀ h : ℕ, Erdos338.HasOrder A h → Erdos338.HasRestrictedOrder A h := by
  simp only [OMA.answer, inversion, ordinary_pos, distinct_pos,
    Erdos338.HasOrder, Erdos338.HasRestrictedOrder]

lemma forget_restriction (hr : Erdos338.HasRestrictedOrder A h) : Erdos338.HasOrder A h := by
  apply Filter.Eventually.mono hr
  rintro n ⟨S, ha, hc, he⟩
  exact ⟨S.val, ha, hc, (Finset.sum_val S).trans he⟩

lemma restricted_of_bound (hr : Erdos338.restrictedOrder A ≤ (h : ℕ∞)) :
    Erdos338.HasRestrictedOrder A h := by
  have ht : Erdos338.restrictedOrder A < ((h + 1 : ℕ) : ℕ∞) :=
    lt_of_le_of_lt hr (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self h))
  simp only [Erdos338.restrictedOrder, iInf_lt_iff, ENat.natCast_lt_natCast] at ht
  obtain ⟨k, hk, hkh⟩ := ht
  apply Filter.Eventually.mono hk
  rintro n ⟨S, ha, hc, he⟩
  exact ⟨S, ha, hc.trans (Nat.le_of_lt_succ hkh), he⟩

end PairSieve

theorem OMA.solution : Erdos338.erdos_338.variants.eq_order.answer = OMA.answer →
    type_of% @Erdos338.erdos_338.variants.eq_order := by
  intro h
  rw [h]
  intro A _
  rw [PairSieve.criterion]
  constructor
  · intro he k hk
    apply PairSieve.restricted_of_bound
    rw [he, Erdos338.basisOrder]
    exact iInf_le_of_le k (iInf_le _ hk)
  · intro hc
    unfold Erdos338.restrictedOrder Erdos338.basisOrder
    apply le_antisymm
    · exact le_iInf fun k => le_iInf fun hk => iInf_le_of_le k (iInf_le _ (hc k hk))
    · exact le_iInf fun k => le_iInf fun hk =>
        iInf_le_of_le k (iInf_le _ (PairSieve.forget_restriction hk))

end
