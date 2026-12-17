import OMAStatements.S_mo_378950
import Mathlib

open OMA.S_mo_378950 Filter Finset
open scoped BigOperators Topology Classical

namespace OMA.Had

noncomputable def av {α : Type*} [Fintype α] (f : α → ℝ) : ℝ := (∑ x, f x) / Fintype.card α
noncomputable def prob {α : Type*} [Fintype α] (p : α → Prop) : ℝ := av (fun x => if p x then 1 else 0)
lemma av_mono {α : Type*} [Fintype α] {p q : α → ℝ} (h : ∀ x, p x ≤ q x) : av p ≤ av q :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)
lemma av_sum {α ι : Type*} [Fintype α] [Fintype ι] (p : ι → α → ℝ) :
    av (fun x => ∑ i, p i x) = ∑ i, av (p i) := by
  unfold av
  simp_rw [← Finset.sum_div]
  rw [Finset.sum_comm]
lemma av_add {α : Type*} [Fintype α] (p q : α → ℝ) : av (p + q) = av p + av q := by
  simp [av, Finset.sum_add_distrib, add_div]
lemma av_const {α : Type*} [Fintype α] [Nonempty α] (a : ℝ) : av (fun _ : α => a) = a := by
  have h : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  simp [av, h]
lemma av_mul {α : Type*} [Fintype α] (a : ℝ) (p : α → ℝ) : av (fun x => a * p x) = a * av p := by
  simp [av, ← Finset.mul_sum, mul_div_assoc]
lemma prob_congr {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (p : β → Prop) :
    prob (p ∘ e) = prob p := by
  unfold prob av
  rw [Fintype.card_congr e]
  congr 1
  exact Equiv.sum_comp e (fun x => if p x then (1 : ℝ) else 0)
lemma prob_mono {α : Type*} [Fintype α] {p q : α → Prop} (h : ∀ x, p x → q x) :
    prob p ≤ prob q := by
  apply av_mono
  intro x
  by_cases hp : p x
  · simp [hp, h x hp]
  · simp [hp]; split <;> norm_num
lemma prob_or {α : Type*} [Fintype α] (p q : α → Prop) :
    prob (fun x => p x ∨ q x) ≤ prob p + prob q := by
  unfold prob
  rw [← av_add]
  apply av_mono
  intro x
  by_cases hp : p x <;> by_cases hq : q x <;> simp [hp,hq,Pi.add_apply]
lemma prob_exists {α ι : Type*} [Fintype α] [Fintype ι] (p : ι → α → Prop) :
    prob (fun x => ∃ i, p i x) ≤ ∑ i, prob (p i) := by
  unfold prob
  rw [← av_sum]
  apply av_mono
  intro x
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    have hh := Finset.single_le_sum (f := fun j => if p j x then (1 : ℝ) else 0)
      (s := Finset.univ) (fun j _ => by split <;> norm_num) (Finset.mem_univ i)
    simpa [hi] using hh
  · exact Finset.sum_nonneg fun j _ => by split <;> norm_num
lemma prob_eq_card {α : Type*} [Fintype α] (p : α → Prop) [Fintype {x // p x}] :
    prob p = (Fintype.card {x // p x} : ℝ) / Fintype.card α := by
  unfold prob av
  congr 1
  rw [Fintype.card_subtype]
  simp
noncomputable def bitSplit {α β : Type*} (f : α → β) (hf : Function.Injective f) :
    (β → Bool) ≃ (α → Bool) × ({x : β // x ∉ Set.range f} → Bool) := by
  let e : α ⊕ {x : β // x ∉ Set.range f} ≃ β :=
    (Equiv.sumCongr (Equiv.ofInjective f hf) (Equiv.refl _)).trans
      (@Equiv.sumCompl β (Set.range f) (fun _ => Classical.propDecidable _))
  exact (Equiv.arrowCongr e.symm (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
lemma prob_restrict {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (p : (α → Bool) → Prop) :
    prob (fun g => p (g ∘ f)) = prob p := by
  rw [show (fun g => p (g ∘ f)) = (fun z => p z.1) ∘ bitSplit f hf from rfl, prob_congr]
  let e : {z : (α → Bool) × ({x : β // x ∉ Set.range f} → Bool) // p z.1} ≃
    {x // p x} × ({x : β // x ∉ Set.range f} → Bool) :=
    ⟨fun z => (⟨z.1.1, z.2⟩, z.1.2), fun z => ⟨(z.1.1, z.2), z.1.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [prob_eq_card, prob_eq_card, Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod]
  push_cast
  exact mul_div_mul_right _ _ (by exact_mod_cast Fintype.card_pos.ne')
lemma prob_pi {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, α i → Prop) : prob (fun x : ∀ i, α i => ∀ i, p i (x i)) = ∏ i, prob (p i) := by
  let e : {x : (∀ i, α i) // ∀ i, p i (x i)} ≃ (∀ i, {a // p i a}) :=
    ⟨fun x i => ⟨x.1 i, x.2 i⟩, fun x => ⟨fun i => (x i).1, fun i => (x i).2⟩,
      fun _ => rfl, fun _ => rfl⟩
  simp_rw [prob_eq_card]
  rw [Fintype.card_congr e, Fintype.card_pi, Fintype.card_pi]
  push_cast
  rw [Finset.prod_div_distrib]
set_option maxHeartbeats 1000000 in
lemma prob_group {ι β : Type*} [Fintype ι] [Fintype β] [DecidableEq ι] [DecidableEq β]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (f : (Σ i, α i) → β) (hf : Function.Injective f) (p : ∀ i, (α i → Bool) → Prop) :
    prob (fun g : β → Bool => ∀ i, p i (fun j => g (f ⟨i,j⟩))) = ∏ i, prob (p i) := by
  let e : (Sigma α → Bool) ≃ (∀ i, α i → Bool) :=
    ⟨fun g i j => g ⟨i,j⟩, fun g z => g z.1 z.2, fun _ => rfl, fun _ => rfl⟩
  calc
    _ = prob (fun g : Sigma α → Bool => ∀ i, p i (e g i)) :=
      prob_restrict f hf (fun g => ∀ i, p i (e g i))
    _ = prob (fun g : ∀ i, α i → Bool => ∀ i, p i (g i)) := prob_congr e (fun g => ∀ i, p i (g i))
    _ = _ := prob_pi p
lemma prob_fixed {α : Type*} [Fintype α] [DecidableEq α] (a : α → Bool) :
    prob (fun g : α → Bool => g = a) = (1 / 2 : ℝ) ^ Fintype.card α := by
  rw [prob_eq_card]
  have h : Fintype.card {g // g = a} = 1 := Fintype.card_unique
  rw [h, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow]
  norm_num [div_pow]
lemma prob_not {α : Type*} [Fintype α] [Nonempty α] (p : α → Prop) :
    prob (fun x => ¬ p x) = 1 - prob p := by
  have he : prob (fun x => ¬ p x) + prob p = 1 := by
    unfold prob
    rw [← av_add]
    calc
      _ = av (fun _ : α => 1) := by
        congr 1
        funext x
        by_cases h : p x <;> simp [h, Pi.add_apply]
      _ = 1 := av_const 1
  linarith

abbrev Ed (V : Type*) := {e : Sym2 V // ¬ e.IsDiag}
def edge {V : Type*} (x y : V) (h : x ≠ y) : Ed V := ⟨s(x,y), by simpa using h⟩
lemma edge_eq {V : Type*} {x y u v : V} {h : x ≠ y} {h' : u ≠ v}
    (he : edge x y h = edge u v h') : (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  have hh : s(x,y) = s(u,v) := congrArg Subtype.val he
  exact Sym2.eq_iff.mp hh
noncomputable def graphEquiv (V : Type*) : (Ed V → Bool) ≃ SimpleGraph V where
  toFun f := SimpleGraph.fromEdgeSet {e | ∃ h : ¬ e.IsDiag, f ⟨e,h⟩ = true}
  invFun G e := decide (e.1 ∈ G.edgeSet)
  left_inv f := by
    funext ⟨e,he⟩
    simp [SimpleGraph.edgeSet_fromEdgeSet, he]
  right_inv G := by
    apply SimpleGraph.edgeSet_injective
    ext e
    simp only [SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_ofPred_eq, decide_eq_true_eq]
    exact ⟨fun h => h.1.choose_spec, fun h => ⟨⟨G.not_isDiag_of_mem_edgeSet h, h⟩, G.not_isDiag_of_mem_edgeSet h⟩⟩
lemma graph_adj {V : Type*} (f : Ed V → Bool) {x y : V} (h : x ≠ y) :
    (graphEquiv V f).Adj x y ↔ f (edge x y h) = true := by
  simp [graphEquiv, edge, h]
def joins {V : Type*} (G : SimpleGraph V) (A B : Finset V) : Prop :=
  ∃ x ∈ A, ∃ y ∈ B, G.Adj x y
lemma joins_bits {V : Type} {A B : Finset V} (d : Disjoint A B) (g : Ed V → Bool) :
    joins (graphEquiv V g) A B ↔ ¬ (fun z : ↥A × ↥B =>
      g (edge z.1.val z.2.val (fun h => Finset.disjoint_left.mp d z.1.property (h ▸ z.2.property)))) = fun _ => false := by
  simp only [funext_iff, not_forall, Bool.not_eq_false]
  constructor
  · rintro ⟨x,hx,y,hy,hxy⟩
    exact ⟨(⟨x,hx⟩,⟨y,hy⟩), (graph_adj g _).1 hxy⟩
  · rintro ⟨⟨x,y⟩,h⟩
    exact ⟨x,x.property,y,y.property,(graph_adj g _).2 h⟩
set_option maxHeartbeats 1000000 in
lemma prob_no_join {V : Type} [Fintype V] [DecidableEq V] (A B : Finset V) (d : Disjoint A B) :
    prob (fun G : SimpleGraph V => ¬ joins G A B) = (1/2 : ℝ) ^ (A.card * B.card) := by
  let e : ↥A × ↥B → Ed V := fun z => edge z.1.val z.2.val
    (fun h => Finset.disjoint_left.mp d z.1.property (h ▸ z.2.property))
  have hi : Function.Injective e := by
    intro a b h
    rcases edge_eq h with h | h
    · exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
    · exact (Finset.disjoint_left.mp d a.1.property (h.1 ▸ b.2.property)).elim
  rw [← prob_congr (graphEquiv V)]
  change prob (fun g : Ed V → Bool => ¬ joins (graphEquiv V g) A B) = _
  simp_rw [joins_bits d, not_not]
  calc
    _ = prob (fun g : ↥A × ↥B → Bool => g = fun _ => false) :=
      prob_restrict e hi (fun g => g = fun _ => false)
    _ = _ := by rw [prob_fixed]; simp

lemma bags_bound {n k : ℕ} {G : SimpleGraph (Fin n)} (h : HasCompleteMinor G k) : k ≤ n := by
  obtain ⟨b, hc, hd⟩ := h
  have he (i : Fin k) : ∃ x, x ∈ b i := by
    have hn := (hc i).nonempty
    exact ⟨hn.some.val, hn.some.property⟩
  choose f hf using he
  have hi : Function.Injective f := by
    intro i j hij
    by_contra hn
    exact Finset.disjoint_left.mp (hd i j hn).1 (hf i) (hij ▸ hf j)
  simpa using Fintype.card_le_of_injective f hi
lemma had_mem {n : ℕ} (G : SimpleGraph (Fin n)) : HasCompleteMinor G (hadwiger G) := by
  unfold hadwiger
  refine @Nat.sSup_mem {k | HasCompleteMinor G k} ?_ ?_
  · exact ⟨0, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩
  · exact ⟨n, fun j hj => bags_bound hj⟩
lemma had_bound {n : ℕ} (G : SimpleGraph (Fin n)) : hadwiger G ≤ n := bags_bound (had_mem G)
lemma had_ge {n k : ℕ} {G : SimpleGraph (Fin n)} (h : HasCompleteMinor G k) : k ≤ hadwiger G := by
  unfold hadwiger
  exact @le_csSup _ _ {k | HasCompleteMinor G k} k ⟨n, fun j hj => bags_bound hj⟩ h
lemma expected_eq (n : ℕ) : expected n = av (fun G : SimpleGraph (Fin n) => (hadwiger G : ℝ)) := by
  change @av (SimpleGraph (Fin n)) (Fintype.ofFinite _) _ = _
  rw [Subsingleton.elim (Fintype.ofFinite (SimpleGraph (Fin n))) (inferInstance : Fintype (SimpleGraph (Fin n)))]

noncomputable def B {n r : ℕ} (f : Fin n → Option (Fin r ⊕ Fin r)) (i : Fin r ⊕ Fin r) : Finset (Fin n) :=
  Finset.univ.filter (fun v => f v = some i)
lemma mem_B {n r : ℕ} (f : Fin n → Option (Fin r ⊕ Fin r)) (i : Fin r ⊕ Fin r) (v : Fin n) :
    v ∈ B f i ↔ f v = some i := by simp [B]
def upperEvt {n : ℕ} (s r : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ f : Fin n → Option (Fin r ⊕ Fin r), (∀ i, (B f i).card ≤ s) ∧
    ∀ i j, joins G (B f (.inl i)) (B f (.inr j))
lemma B_disj {n r : ℕ} (f : Fin n → Option (Fin r ⊕ Fin r)) {i j : Fin r ⊕ Fin r} (h : i ≠ j) :
    Disjoint (B f i) (B f j) := by
  apply Finset.disjoint_left.mpr
  intro v hi hj
  exact h (Option.some.inj ((mem_B _ _ _).1 hi |>.symm.trans ((mem_B _ _ _).1 hj)))
lemma labeled {n : ℕ} {ι : Type*} (b : ι → Finset (Fin n))
    (hd : ∀ i j, i ≠ j → Disjoint (b i) (b j)) :
    ∃ f : Fin n → Option ι, ∀ i v, (f v = some i ↔ v ∈ b i) := by
  let f : Fin n → Option ι := fun v => if h : ∃ i, v ∈ b i then some h.choose else none
  refine ⟨f, fun i v => ?_⟩
  unfold f
  split_ifs with h
  · simp only [Option.some.injEq]
    exact ⟨fun eq => eq ▸ h.choose_spec, fun hv => by
      by_contra hn
      exact Finset.disjoint_left.mp (hd _ _ hn) h.choose_spec hv⟩
  · simp only [false_iff]
    exact fun hv => h ⟨i,hv⟩
lemma no_upper {n s r : ℕ} {G : SimpleGraph (Fin n)} (h : ¬ upperEvt s r G) :
    hadwiger G ≤ n / (s+1) + 2*r := by
  obtain ⟨b, hc, hd⟩ := had_mem G
  let small := Finset.univ.filter (fun i : Fin (hadwiger G) => (b i).card ≤ s)
  let big := Finset.univ.filter (fun i : Fin (hadwiger G) => s < (b i).card)
  have hb : big.card ≤ n / (s+1) := by
    apply (Nat.le_div_iff_mul_le (by omega)).2
    calc
      big.card * (s+1) = ∑ i ∈ big, (s+1) := by simp
      _ ≤ ∑ i ∈ big, (b i).card := Finset.sum_le_sum fun i hi => Nat.succ_le_of_lt (Finset.mem_filter.mp hi).2
      _ = (big.biUnion b).card := (Finset.card_biUnion (fun i _ j _ hij => (hd i j hij).1)).symm
      _ ≤ n := by simpa using Finset.card_le_univ (big.biUnion b)
  have hcover : small.card + big.card = hadwiger G := by
    have hh := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (hadwiger G))))
      (p := fun i => (b i).card ≤ s)
    simpa [small, big, not_le] using hh
  suffices small.card < 2*r by omega
  by_contra! hcount
  have hcc : Fintype.card (Fin r ⊕ Fin r) ≤ Fintype.card ↥small := by simpa [two_mul] using hcount
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcc
  let bs : (Fin r ⊕ Fin r) → Finset (Fin n) := fun i => b (e i).val
  have he : Function.Injective (fun i => (e i).val) := Subtype.val_injective.comp e.injective
  obtain ⟨f,hf⟩ := labeled bs (fun i j hij => (hd _ _ (he.ne hij)).1)
  have hF (i : Fin r ⊕ Fin r) : B f i = bs i := by
    ext v
    rw [mem_B, hf]
  apply h
  refine ⟨f,fun i => ?_, fun i j => ?_⟩
  · rw [hF]
    exact (Finset.mem_filter.mp (e i).property).2
  · rw [hF,hF]
    exact (hd _ _ (he.ne (by simp))).2
set_option maxHeartbeats 1500000 in
lemma prob_upper {n s r : ℕ} :
    prob (upperEvt (n := n) s r) ≤ (2*(r : ℝ)+1)^n * (1-(1/2 : ℝ)^(s*s))^(r*r) := by
  unfold upperEvt
  apply (prob_exists _).trans
  have hb (f : Fin n → Option (Fin r ⊕ Fin r)) :
      prob (fun G : SimpleGraph (Fin n) => (∀ i, (B f i).card ≤ s) ∧
        ∀ i j, joins G (B f (.inl i)) (B f (.inr j))) ≤ (1-(1/2 : ℝ)^(s*s))^(r*r) := by
    by_cases hs : ∀ i, (B f i).card ≤ s
    swap
    · have hh : 0 ≤ (1-(1/2 : ℝ)^(s*s)) := sub_nonneg.mpr (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
      simp only [eq_false hs, false_and, prob, av, if_false, Finset.sum_const_zero, zero_div]
      exact pow_nonneg hh (r*r)
    let T := fun ij : Fin r × Fin r => ↥(B f (.inl ij.1)) × ↥(B f (.inr ij.2))
    have hd (ij : Fin r × Fin r) : Disjoint (B f (.inl ij.1)) (B f (.inr ij.2)) := B_disj f (by simp)
    let e : Sigma T → Ed (Fin n) := fun z => edge z.2.1.val z.2.2.val
      (fun h => Finset.disjoint_left.mp (hd z.1) z.2.1.property (h ▸ z.2.2.property))
    have hi : Function.Injective e := by
      rintro ⟨⟨i,j⟩,x,y⟩ ⟨⟨i',j'⟩,x',y'⟩ h
      have hx := (mem_B _ _ _).1 x.property
      have hy := (mem_B _ _ _).1 y.property
      have hx' := (mem_B _ _ _).1 x'.property
      have hy' := (mem_B _ _ _).1 y'.property
      rcases edge_eq h with ⟨he,hf⟩ | ⟨he,hf⟩
      · have h1 : i = i' := by rw [he,hx'] at hx; simpa using hx.symm
        have h2 : j = j' := by rw [hf,hy'] at hy; simpa using hy.symm
        subst i'; subst j'
        have h3 : x = x' := Subtype.ext he
        have h4 : y = y' := Subtype.ext hf
        subst x'; subst y'; rfl
      · rw [he,hy'] at hx
        simp at hx
    have hh : (∀ i, (B f i).card ≤ s) = True := eq_true hs
    simp only [hh, true_and]
    rw [← prob_congr (graphEquiv (Fin n))]
    change prob (fun g : Ed (Fin n) → Bool => ∀ i j, joins (graphEquiv _ g) (B f (.inl i)) (B f (.inr j))) ≤ _
    have heq : (fun g : Ed (Fin n) → Bool => ∀ i j, joins (graphEquiv _ g) (B f (.inl i)) (B f (.inr j))) =
        (fun g => ∀ ij, (fun z : T ij => g (e ⟨ij,z⟩)) ≠ fun _ => false) := by
      funext g
      apply propext
      exact ⟨fun h ij => (joins_bits (hd ij) g).1 (h ij.1 ij.2),
        fun h i j => (joins_bits (hd (i,j)) g).2 (h (i,j))⟩
    rw [heq, prob_group e hi (fun _ g => g ≠ fun _ => false)]
    simp_rw [ne_eq, prob_not, prob_fixed]
    have hrr : (Finset.univ : Finset (Fin r × Fin r)).card = r*r := by simp
    rw [← hrr, ← Finset.prod_const]
    apply Finset.prod_le_prod
    · intro ij _
      exact sub_nonneg.mpr (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    · intro ij _
      simp only [Fintype.card_prod, Fintype.card_coe, sub_le_sub_iff_left, ← Real.rpow_natCast (1/2 : ℝ)]
      apply Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
      exact_mod_cast Nat.mul_le_mul (hs (.inl ij.1)) (hs (.inr ij.2))
  refine (Finset.sum_le_sum (fun f _ => hb f)).trans_eq ?_
  simp [two_mul, add_assoc]
lemma upper_expect (n s r : ℕ) :
    expected n ≤ (n : ℝ)/((s : ℝ)+1) + 2*r + (n : ℝ)*prob (upperEvt (n := n) s r) := by
  let p := upperEvt (n := n) s r
  let K := (n : ℝ)/((s : ℝ)+1) + 2*r
  have hk : 0 ≤ K := by dsimp [K]; positivity
  have hh : expected n ≤ av ((fun _ => K) + (fun G => (n : ℝ) * (if p G then 1 else 0))) := by
    rw [expected_eq]
    apply av_mono
    intro G
    by_cases h : p G
    · simp only [Pi.add_apply,h,if_true,mul_one]
      linarith [show (hadwiger G : ℝ) ≤ n by exact_mod_cast had_bound G]
    · simp only [Pi.add_apply,h,if_false,mul_zero,add_zero]
      have hK : (hadwiger G : ℝ) ≤ ((n / (s+1) : ℕ) : ℝ) + 2*r := by exact_mod_cast no_upper h
      have hD : ((n / (s+1) : ℕ) : ℝ) ≤ (n : ℝ)/((↑(s+1 : ℕ)):ℝ) := Nat.cast_div_le
      push_cast at hD
      dsimp [K]
      linarith
  rw [av_add,av_const,av_mul] at hh
  exact hh

lemma connected_common {V : Type*} [DecidableEq V] {G : SimpleGraph V} {A : Finset V} (hA : A.Nonempty)
    (h : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∃ w ∈ (A.erase x).erase y, G.Adj x w ∧ G.Adj y w) :
    (G.induce (A : Set V)).Connected := by
  refine (SimpleGraph.connected_iff _).2 ⟨?_, ?_⟩
  · intro x y
    by_cases hxy : x = y
    · subst y
      exact SimpleGraph.Reachable.rfl
    have hv : x.val ≠ y.val := fun he => hxy (Subtype.ext he)
    obtain ⟨w, hw, hx, hy⟩ := h x.val x.property y.val y.property hv
    let w' : (A : Set V) := ⟨w, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)⟩
    have hx' : (G.induce (A : Set V)).Adj x w' := hx
    have hy' : (G.induce (A : Set V)).Adj w' y := hy.symm
    exact hx'.reachable.trans hy'.reachable
  · obtain ⟨x,hx⟩ := hA
    exact ⟨⟨x,hx⟩⟩
set_option maxHeartbeats 1000000 in
lemma prob_no_common {V : Type} [Fintype V] [DecidableEq V] (A : Finset V) {x y : V}
    (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) :
    prob (fun G : SimpleGraph V => ¬ ∃ w ∈ (A.erase x).erase y, G.Adj x w ∧ G.Adj y w) =
      (3/4 : ℝ)^(A.card-2) := by
  let W := (A.erase x).erase y
  let u : Bool → V := fun b => bif b then x else y
  have hu : Function.Injective u := by
    intro a b h
    cases a <;> cases b <;> simp_all [u, hxy.symm]
  have hne (b : Bool) (w : ↥W) : u b ≠ w.val := by
    have hw := Finset.mem_erase.mp w.property
    cases b
    · exact Ne.symm hw.1
    · exact Ne.symm (Finset.mem_erase.mp hw.2).1
  let e : (Σ _ : ↥W, Bool) → Ed V := fun z => edge (u z.2) z.1.val (hne z.2 z.1)
  have hi : Function.Injective e := by
    rintro ⟨w,b⟩ ⟨w',b'⟩ h
    rcases edge_eq h with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · have hw : w = w' := Subtype.ext h2
      have hb : b = b' := hu h1
      cases hw; cases hb; rfl
    · exact (hne _ _ h1).elim
  rw [← prob_congr (graphEquiv V)]
  have heq : (fun G : SimpleGraph V => ¬ ∃ w ∈ W, G.Adj x w ∧ G.Adj y w) ∘ graphEquiv V =
      (fun g : Ed V → Bool => ∀ w : ↥W, (fun b => g (e ⟨w,b⟩)) ≠ fun _ : Bool => true) := by
    funext g
    apply propext
    constructor
    · intro h w hh
      apply h
      exact ⟨w.val,w.property,(graph_adj g (hne true w)).2 (congrFun hh true),
        (graph_adj g (hne false w)).2 (congrFun hh false)⟩
    · rintro h ⟨v,hv,h1,h2⟩
      apply h ⟨v,hv⟩
      funext b
      cases b
      · exact (graph_adj g (hne false ⟨v,hv⟩)).1 h2
      · exact (graph_adj g (hne true ⟨v,hv⟩)).1 h1
  change prob ((fun G : SimpleGraph V => ¬ ∃ w ∈ W, G.Adj x w ∧ G.Adj y w) ∘ graphEquiv V) = _
  rw [heq, prob_group e hi (fun _ g => g ≠ fun _ => true)]
  have hc : prob (fun g : Bool → Bool => g ≠ fun _ => true) = (3/4 : ℝ) := by
    rw [prob_not (fun g : Bool → Bool => g = fun _ => true), prob_fixed]
    norm_num
  simp_rw [hc]
  have hw : W.card = A.card - 2 := by
    show ((A.erase x).erase y).card = _
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm,hy⟩), Finset.card_erase_of_mem hx]
    omega
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_coe, hw]
lemma prob_disconnected {V : Type} [Fintype V] [DecidableEq V] (A : Finset V) (ha : A.Nonempty) :
    prob (fun G : SimpleGraph V => ¬ (G.induce (A : Set V)).Connected) ≤
      (A.card : ℝ)^2 * (3/4 : ℝ)^(A.card-2) := by
  let p := fun (z : ↥A × ↥A) (G : SimpleGraph V) => z.1.val ≠ z.2.val ∧
    ¬ ∃ w ∈ (A.erase z.1.val).erase z.2.val, G.Adj z.1.val w ∧ G.Adj z.2.val w
  have hp (G : SimpleGraph V) (h : ¬ (G.induce (A : Set V)).Connected) : ∃ z, p z G := by
    by_contra hh
    apply h
    apply connected_common ha
    intro x hx y hy hxy
    exact not_not.mp (fun hn => hh ⟨(⟨x,hx⟩,⟨y,hy⟩),hxy,hn⟩)
  have hq (z : ↥A × ↥A) : prob (p z) ≤ (3/4 : ℝ)^(A.card-2) := by
    by_cases h : z.1.val = z.2.val
    · simp only [p, ne_eq, h, not_true_eq_false, false_and, prob, av, if_false, Finset.sum_const_zero, zero_div]
      positivity
    · have hh : p z = (fun G => ¬ ∃ w ∈ (A.erase z.1.val).erase z.2.val, G.Adj z.1.val w ∧ G.Adj z.2.val w) := by
        funext G
        exact propext ⟨And.right, fun he => ⟨h, he⟩⟩
      rw [hh, prob_no_common A z.1.property z.2.property h]
  refine (prob_mono hp).trans ((prob_exists p).trans ((Finset.sum_le_sum (fun z _ => hq z)).trans_eq ?_))
  simp [pow_two]
noncomputable def blocks (n r s : ℕ) (h : r*s ≤ n) (i : Fin r) : Finset (Fin n) :=
  Finset.univ.map ⟨fun j : Fin s => ⟨(i : ℕ)*s+j, by
    have hi := Nat.mul_le_mul_right s (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at hi
    have hj := j.isLt
    omega⟩, fun a b he => Fin.ext (by have hh := congrArg Fin.val he; dsimp at hh; omega)⟩
lemma blocks_card (n r s : ℕ) (h : r*s ≤ n) (i : Fin r) : (blocks n r s h i).card = s := by simp [blocks]
lemma blocks_disj (n r s : ℕ) (h : r*s ≤ n) {i j : Fin r} (hij : i ≠ j) :
    Disjoint (blocks n r s h i) (blocks n r s h j) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  rcases Finset.mem_map.mp hx with ⟨a, _, ha⟩
  rcases Finset.mem_map.mp hy with ⟨b, _, hb⟩
  have hh := congrArg Fin.val (ha.trans hb.symm)
  change (i : ℕ)*s + a.val = (j : ℕ)*s + b.val at hh
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have horder (u v : ℕ) (hv : u < v) : u*s+s ≤ v*s := by
    simpa [Nat.succ_mul] using Nat.mul_le_mul_right s (Nat.succ_le_of_lt hv)
  have ha' := a.isLt
  have hb' := b.isLt
  rcases lt_or_gt_of_ne hne with hl | hg
  · have hp := horder _ _ hl
    omega
  · have hp := horder _ _ hg
    omega
def bad {V : Type*} {r : ℕ} (b : Fin r → Finset V) (i : Fin r) (G : SimpleGraph V) : Prop :=
  ¬ (G.induce (b i : Set V)).Connected ∨ ∃ j, j ≠ i ∧ ¬ joins G (b i) (b j)
lemma good_minor {n r : ℕ} (b : Fin r → Finset (Fin n))
    (hd : ∀ i j, i ≠ j → Disjoint (b i) (b j)) (G : SimpleGraph (Fin n)) :
    HasCompleteMinor G ((Finset.univ.filter (fun i => ¬ bad b i G)).card) := by
  let t := Finset.univ.filter (fun i => ¬ bad b i G)
  let e : Fin t.card ≃ ↥t := (Fintype.equivFinOfCardEq (by simp : Fintype.card ↥t = t.card)).symm
  have hgood (i : Fin t.card) : ¬ bad b (e i).val G := (Finset.mem_filter.mp (e i).property).2
  refine ⟨fun i => b (e i).val, fun i => ?_, fun i j hij => ?_⟩
  · exact not_not.mp fun h => hgood i (Or.inl h)
  · have hn : (e i).val ≠ (e j).val := fun h => hij (e.injective (Subtype.ext h))
    exact ⟨hd _ _ hn, not_not.mp fun h => hgood i (Or.inr ⟨_, hn.symm, h⟩)⟩
lemma lower_bound (n r s : ℕ) (hs : 0 < s) (h : r*s ≤ n) :
    (r : ℝ) * (1-((s : ℝ)^2*(3/4 : ℝ)^(s-2)+(r : ℝ)*(1/2 : ℝ)^(s*s))) ≤ expected n := by
  let b := blocks n r s h
  have hd (i j : Fin r) (hij : i ≠ j) := blocks_disj n r s h hij
  have hc (i : Fin r) : (b i).card = s := blocks_card n r s h i
  have hb (i : Fin r) : prob (bad b i) ≤ (s : ℝ)^2*(3/4 : ℝ)^(s-2)+(r : ℝ)*(1/2 : ℝ)^(s*s) := by
    refine (prob_or _ _).trans (add_le_add ?_ ?_)
    · have hne : (b i).Nonempty := Finset.card_pos.mp (by rwa [hc])
      simpa only [hc] using prob_disconnected (b i) hne
    · refine (prob_exists _).trans ?_
      calc
        _ ≤ ∑ j : Fin r, (1/2 : ℝ)^(s*s) := by
          apply Finset.sum_le_sum
          intro j _
          by_cases hij : j = i
          · simp [hij, prob, av]
          · have hP : (fun G => j ≠ i ∧ ¬ joins G (b i) (b j)) = fun G => ¬ joins G (b i) (b j) := by
              funext G
              exact propext ⟨And.right, fun he => ⟨hij,he⟩⟩
            rw [hP]
            have H := prob_no_join (b i) (b j) (hd i j (Ne.symm hij))
            rw [hc i, hc j] at H
            exact H.le
        _ = _ := by simp
  have he : (∑ i : Fin r, prob (fun G => ¬ bad b i G)) ≤ expected n := by
    rw [expected_eq]
    unfold prob
    rw [← av_sum]
    apply av_mono
    intro G
    calc
      _ = ∑ i : Fin r, if ¬ bad b i G then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        split_ifs <;> rfl
      _ ≤ _ := by
        rw [← Finset.sum_filter]
        simpa using (show (↑(Finset.univ.filter (fun i => ¬ bad b i G)).card : ℝ) ≤ hadwiger G by
          exact_mod_cast had_ge (good_minor b hd G))
  refine le_trans ?_ he
  calc
    _ = ∑ i : Fin r, (1-((s : ℝ)^2*(3/4 : ℝ)^(s-2)+(r : ℝ)*(1/2 : ℝ)^(s*s))) := by
      rw [Finset.sum_const]; simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => by rw [prob_not]; exact sub_le_sub_left (hb i) 1

noncomputable def L (n : ℕ) : ℝ := Real.sqrt (Real.logb 2 n)
noncomputable def S (n : ℕ) : ℝ := (n : ℝ) / L n
lemma natTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
lemma evnat (m : ℕ) : ∀ᶠ n : ℕ in atTop, m ≤ n := eventually_ge_atTop m
lemma Ltop : Tendsto L atTop atTop :=
  Real.tendsto_sqrt_atTop.comp ((Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp natTop)
lemma Ldiv (d : ℝ) (hd : 0 < d) : Tendsto (fun n : ℕ => L n / (n : ℝ) ^ d) atTop (𝓝 0) := by
  have h := (((isLittleO_log_rpow_rpow_atTop (1/2) hd).tendsto_div_nhds_zero).comp natTop).div_const
    (Real.sqrt (Real.log 2))
  apply (by simpa using h : Tendsto (fun n : ℕ => (Real.log n ^ (1/2 : ℝ)) / (n : ℝ)^d / Real.sqrt (Real.log 2)) atTop (𝓝 0)).congr'
  filter_upwards [evnat 1] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [L, Real.logb, Real.sqrt_div (Real.log_nonneg hn'), Real.sqrt_eq_rpow (Real.log (n : ℝ))]
  ring
lemma LdivN : Tendsto (fun n : ℕ => L n / n) atTop (𝓝 0) := by simpa using Ldiv 1 one_pos
lemma Stop : Tendsto S atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [LdivN.eventually_lt_const (show 0 < (max b 1)⁻¹ by positivity),
    Ltop.eventually_gt_atTop 0, evnat 1] with n hn hL hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hb : 0 < max b 1 := by positivity
  have hh := (div_lt_iff₀ hn0).1 hn
  have e : (max b 1)⁻¹ * (n : ℝ) = (n : ℝ) / max b 1 := by ring
  rw [e] at hh
  have hh' := (lt_div_iff₀ hb).1 hh
  exact (le_max_left _ _).trans ((le_div_iff₀ hL).2 (by linarith))
lemma floor_ratio {f : ℕ → ℝ} (h : Tendsto f atTop atTop) :
    Tendsto (fun n => (⌊f n⌋₊ : ℝ) / f n) atTop (𝓝 1) := by
  have hinv : Tendsto (fun n => (f n)⁻¹) atTop (𝓝 0) := h.inv_tendsto_atTop
  have hl : Tendsto (fun n => 1 - (f n)⁻¹) atTop (𝓝 1) := by simpa using tendsto_const_nhds.sub hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [h.eventually_gt_atTop 0] with n hn
    apply (le_div_iff₀ hn).2
    have he : (1-(f n)⁻¹)*f n = f n - 1 := by field_simp
    rw [he]
    linarith [Nat.lt_floor_add_one (f n)]
  · filter_upwards [h.eventually_gt_atTop 0] with n hn
    exact (div_le_iff₀ hn).2 (by simpa using Nat.floor_le hn.le)
lemma ceil_ratio {f : ℕ → ℝ} (h : Tendsto f atTop atTop) :
    Tendsto (fun n => (⌈f n⌉₊ : ℝ) / f n) atTop (𝓝 1) := by
  have hinv : Tendsto (fun n => (f n)⁻¹) atTop (𝓝 0) := h.inv_tendsto_atTop
  have hl : Tendsto (fun n => 1 + (f n)⁻¹) atTop (𝓝 1) := by simpa using tendsto_const_nhds.add hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl ?_ ?_
  · filter_upwards [h.eventually_gt_atTop 0] with n hn
    exact (le_div_iff₀ hn).2 (by simpa using Nat.le_ceil (f n))
  · filter_upwards [h.eventually_gt_atTop 0] with n hn
    apply (div_le_iff₀ hn).2
    have he : (1+(f n)⁻¹)*f n = f n + 1 := by field_simp
    rw [he]
    exact (Nat.ceil_lt_add_one hn.le).le
lemma rpowG {d : ℝ} (hd : 0 < d) : Tendsto (fun n : ℕ => (n : ℝ) ^ d) atTop atTop :=
  (tendsto_rpow_atTop hd).comp natTop
lemma Rhalf {x : ℝ} (hx : 0 < x) (t : ℝ) : (1/2 : ℝ) ^ (t * Real.logb 2 x) = x ^ (-t) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1/2), Real.rpow_def_of_pos hx,
    Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0), Real.log_one, zero_sub, Real.logb]
  congr 1
  have h : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp
set_option maxHeartbeats 1000000 in
lemma upper_exp (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    let a := (3+t^2)/4
    ∀ᶠ n : ℕ in atTop,
      let s := ⌊t*L n⌋₊
      let r := ⌊(n : ℝ)^a⌋₊
      (2*(r : ℝ)+1)^n * (1-(1/2 : ℝ)^(s*s))^(r*r) ≤ Real.exp (-(n : ℝ)) := by
  dsimp only
  let a := (3+t^2)/4
  let d := 2*a-t^2-1
  have hts : t^2 < 1 := by nlinarith
  have ha : 0 < a := by dsimp [a]; positivity
  have ha' : a ≤ 1 := by dsimp [a]; linarith
  have hd : 0 < d := by dsimp [a,d]; linarith
  have hl := ((isLittleO_log_rpow_atTop hd).tendsto_div_nhds_zero).comp natTop
  have hsum : Tendsto (fun n : ℕ => (Real.log n + (Real.log 3 + 1)) / (n : ℝ)^d) atTop (𝓝 0) := by
    simpa [Function.comp_def, div_eq_mul_inv, add_mul] using hl.add (tendsto_const_nhds.mul (rpowG hd).inv_tendsto_atTop :
      Tendsto (fun n : ℕ => (Real.log 3 + 1) * ((n : ℝ)^d)⁻¹) atTop (𝓝 ((Real.log 3 + 1) * 0)))
  filter_upwards [hsum.eventually_lt_const (show (0:ℝ)<1/4 by norm_num), (rpowG ha).eventually_ge_atTop 2,
    evnat 2] with n hdom hn2 hn
  let s := ⌊t*L n⌋₊
  let r := ⌊(n : ℝ)^a⌋₊
  change (2*(r : ℝ)+1)^n * (1-(1/2 : ℝ)^(s*s))^(r*r) ≤ _
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 : (0 : ℝ) < n := by positivity
  have hnp : 0 < (n : ℝ)^d := Real.rpow_pos_of_pos hn0 _
  have hp : (n : ℝ)^a ≤ n := by simpa using Real.rpow_le_rpow_of_exponent_le hn' ha'
  have hr : (r : ℝ) ≤ n := (Nat.floor_le (by positivity)).trans hp
  have hr2 : (n : ℝ)^a / 2 ≤ (r : ℝ) := by dsimp [r]; linarith [Nat.lt_floor_add_one ((n : ℝ)^a)]
  have hs : (s : ℝ) ≤ t*L n := Nat.floor_le (by unfold L; positivity)
  have hsq : ((s*s : ℕ) : ℝ) ≤ t^2 * Real.logb 2 n := by
    rw [Nat.cast_mul, ← Real.sq_sqrt (show 0 ≤ Real.logb 2 (n : ℝ) from
      div_nonneg (Real.log_nonneg hn') (Real.log_pos (by norm_num)).le)]
    change (s : ℝ) * s ≤ t^2 * L n ^ 2
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ t*L n + s by unfold L; positivity)]
  let q := (1/2 : ℝ)^(s*s)
  have hq : (n : ℝ)^(-(t^2)) ≤ q := by
    calc
      _ = (1/2:ℝ) ^ (t^2 * Real.logb 2 n) := (Rhalf hn0 (t^2)).symm
      _ ≤ (1/2:ℝ) ^ ((s*s:ℕ):ℝ) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hsq
      _ = q := Real.rpow_natCast _ _
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hE : (n : ℝ) ^ (d+1) / 4 ≤ q * (r : ℝ)^2 := by
    have hrr := pow_le_pow_left₀ (by positivity : 0 ≤ (n : ℝ)^a / 2) hr2 2
    have hh : (n : ℝ)^(-(t^2)) * ((n : ℝ)^a / 2)^2 ≤ q * (r : ℝ)^2 :=
      mul_le_mul hq hrr (by positivity) hq0
    refine le_trans ?_ hh
    apply le_of_eq
    have hexp : d+1 = -(t^2) + a * ((2 : ℕ) : ℝ) := by push_cast; dsimp [d]; ring
    rw [div_pow, ← Real.rpow_natCast ((n : ℝ)^a) 2, ← Real.rpow_mul hn0.le, ← mul_div_assoc,
      ← Real.rpow_add hn0, hexp]
    congr 1
    norm_num
  have hdom' : Real.log (3*(n : ℝ)) + 1 ≤ (n : ℝ)^d / 4 := by
    rw [Real.log_mul (by norm_num) hn0.ne']
    exact le_of_lt (by linarith [(div_lt_iff₀ hnp).1 hdom])
  have hmain : (n : ℝ) * Real.log (3*(n : ℝ)) - q*(r : ℝ)^2 ≤ -(n : ℝ) := by
    rw [Real.rpow_add hn0, Real.rpow_one] at hE
    nlinarith [mul_le_mul_of_nonneg_right hdom' hn0.le]
  calc
    _ ≤ (3*(n : ℝ))^n * (Real.exp (-q))^(r*r) := by
      gcongr
      · linarith
      · linarith [Real.add_one_le_exp (-q)]
    _ = Real.exp ((n : ℝ) * Real.log (3*(n : ℝ)) - q*(r : ℝ)^2) := by
      nth_rw 1 [← Real.exp_log (show 0 < 3*(n : ℝ) by positivity)]
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      push_cast
      congr 1
      ring
    _ ≤ _ := Real.exp_le_exp.mpr hmain
lemma exp_small : Tendsto (fun n : ℕ => L n * Real.exp (-(n : ℝ))) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ) * Real.exp (-(n : ℝ))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 one_pos).comp natTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h (Eventually.of_forall (fun n => by unfold L; positivity)) ?_
  filter_upwards [LdivN.eventually_lt_const (show (0 : ℝ)<1 by norm_num), evnat 1] with n hn hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  exact mul_le_mul_of_nonneg_right (by linarith [(div_lt_iff₀ hn0).1 hn]) (Real.exp_pos _).le
lemma divS (x : ℝ) (n : ℕ) : x / S n = x * L n / n := by rw [S, div_div_eq_mul_div]
lemma upper_control {a : ℝ} (ha : a < 1) :
    Tendsto (fun n : ℕ => 2 * (n : ℝ)^a / S n + L n * Real.exp (-(n : ℝ))) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 2 * (L n / (n : ℝ)^(1-a))) atTop (𝓝 0) := by
    simpa using (Ldiv (1-a) (by linarith)).const_mul 2
  apply (by simpa using h.add exp_small : Tendsto (fun n => 2 * (L n / (n : ℝ)^(1-a)) + L n * Real.exp (-(n : ℝ))) atTop (𝓝 0)).congr'
  filter_upwards [evnat 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [divS, Real.rpow_sub hn0, Real.rpow_one, div_div_eq_mul_div]
  ring
lemma upper_asym (b : ℝ) (hb : 1 < b) : ∀ᶠ n : ℕ in atTop, expected n / S n < b := by
  let c := (b+1)/2
  let t := c⁻¹
  have hc : 1 < c := by dsimp [c]; linarith
  have ht : 0 < t := inv_pos.mpr (by linarith)
  have ht1 : t < 1 := inv_lt_one_of_one_lt₀ hc
  let a := (3+t^2)/4
  have ha : a < 1 := by dsimp [a]; nlinarith
  have hcb : c < b := by dsimp [c]; linarith
  filter_upwards [upper_exp t ht ht1, (upper_control ha).eventually_lt_const (sub_pos.mpr hcb),
    Ltop.eventually_gt_atTop 0, evnat 1] with n hp he hl hn1
  let s := ⌊t*L n⌋₊
  let r := ⌊(n : ℝ)^a⌋₊
  have hn : expected n ≤ (n : ℝ)/((s:ℝ)+1) + 2*r + (n : ℝ)*Real.exp (-(n : ℝ)) :=
    (upper_expect n s r).trans (add_le_add_right (mul_le_mul_of_nonneg_left (prob_upper.trans hp) (Nat.cast_nonneg n)) _)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hs0 : 0 < S n := div_pos hn0 hl
  have hs := Nat.lt_floor_add_one (t*L n)
  have h1 : (n : ℝ)/((s : ℝ) + 1) ≤ c * S n := by
    calc
      _ ≤ (n : ℝ) / (t * L n) := div_le_div_of_nonneg_left hn0.le (mul_pos ht hl) hs.le
      _ = _ := by dsimp [S,t]; rw [mul_comm c⁻¹, div_mul_eq_div_div, div_inv_eq_mul, mul_comm]
  have h2 : (r : ℝ) ≤ (n : ℝ)^a := Nat.floor_le (by positivity)
  have h3 : (n : ℝ) * Real.exp (-(n : ℝ)) / S n = L n * Real.exp (-(n : ℝ)) := by
    rw [divS]; field_simp
  rw [div_lt_iff₀ hs0]
  have hh := (div_lt_iff₀ hs0).1 (show (2 * (n : ℝ)^a + (n : ℝ)*Real.exp (-(n : ℝ))) / S n < b-c by
    rw [add_div, h3]; exact he)
  linarith
lemma LceilTop {t : ℝ} (ht : 0 < t) : Tendsto (fun n => t * L n) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [Ltop.eventually_ge_atTop (b/t)] with n hn
  linarith [(div_le_iff₀ ht).1 hn]
lemma lower_R {t : ℝ} (ht : 0 < t) : Tendsto (fun n : ℕ => (↑(n / ⌈t*L n⌉₊) : ℝ) / S n) atTop (𝓝 t⁻¹) := by
  let s := fun n => ⌈t*L n⌉₊
  have h := ((ceil_ratio (LceilTop ht)).inv₀ one_ne_zero).const_mul t⁻¹
  have hLs : Tendsto (fun n => L n / (s n : ℝ)) atTop (𝓝 t⁻¹) := by
    apply (by simpa [Pi.inv_apply] using h : Tendsto (fun n => t⁻¹ * ((s n : ℝ)/(t*L n))⁻¹) atTop (𝓝 t⁻¹)).congr'
    filter_upwards with n
    rw [inv_div, ← mul_div_assoc]
    congr 1
    field_simp
  have hlo : Tendsto (fun n => L n / (s n : ℝ) - L n / n) atTop (𝓝 t⁻¹) := by simpa using hLs.sub LdivN
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hLs ?_ ?_
  · filter_upwards [Ltop.eventually_gt_atTop 0, evnat 1] with n hL hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hs : (0 : ℝ) < s n := by exact_mod_cast Nat.ceil_pos.mpr (mul_pos ht hL)
    have h := Nat.lt_floor_add_one ((n : ℝ) / (s n : ℝ))
    rw [Nat.floor_div_natCast, Nat.floor_natCast] at h
    change L n / ↑(s n) - L n / ↑n ≤ ↑(n / s n) / S n
    calc
      _ = ((n : ℝ) / (s n : ℝ) - 1) * (L n / n) := by field_simp
      _ ≤ (↑(n / s n) : ℝ) * (L n / n) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by rw [divS, mul_div_assoc]
  · filter_upwards [Ltop.eventually_gt_atTop 0, evnat 1] with n hl hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hs : (0 : ℝ) < s n := by exact_mod_cast Nat.ceil_pos.mpr (mul_pos ht hl)
    change (↑(n / s n) : ℝ) / S n ≤ L n / ↑(s n)
    calc
      _ ≤ ((n : ℝ)/(s n : ℝ)) / S n := div_le_div_of_nonneg_right Nat.cast_div_le (by unfold S; positivity)
      _ = _ := by rw [divS]; field_simp
lemma loss_small {t : ℝ} (ht : 1 < t) :
    let s := fun n : ℕ => ⌈t*L n⌉₊
    Tendsto (fun n => (s n : ℝ)^2*(3/4 : ℝ)^(s n-2) + (↑(n / s n) : ℝ)*(1/2 : ℝ)^(s n*s n)) atTop (𝓝 0) := by
  let s := fun n : ℕ => ⌈t*L n⌉₊
  have ht0 : 0 < t := by linarith
  have hS : Tendsto (fun n : ℕ => (s n : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_ceil (t*L n)) (LceilTop ht0)
  have he0 : 0 < -Real.log (3/4) := neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))
  have he := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (-Real.log (3/4)) he0).comp hS).div_const ((3/4 : ℝ)^2)
  have h1 : Tendsto (fun n => (s n : ℝ)^2*(3/4 : ℝ)^(s n-2)) atTop (𝓝 0) := by
    have he' : Tendsto (fun n => ((s n : ℝ)^2 * Real.exp (Real.log (3/4) * (s n : ℝ))) / (3/4)^2) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.rpow_two, neg_neg, zero_div] using he
    refine he'.congr' ?_
    filter_upwards [hS.eventually_ge_atTop 2] with n hn
    have hnn : 2 ≤ s n := by exact_mod_cast hn
    rw [mul_comm (Real.log (3/4)) (s n : ℝ), Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<3/4),
      mul_div_assoc, pow_sub₀ (3/4 : ℝ) (by norm_num) hnn]
    simp only [div_eq_mul_inv]
  have ht2 : 0 < t^2 - 1 := by nlinarith
  have hp : Tendsto (fun n : ℕ => (n : ℝ)^(-(t^2-1))) atTop (𝓝 0) := by
    refine (rpowG ht2).inv_tendsto_atTop.congr' ?_
    filter_upwards with n using (Real.rpow_neg (Nat.cast_nonneg n) (t^2-1)).symm
  have h2 : Tendsto (fun n => (↑(n / s n) : ℝ)*(1/2 : ℝ)^(s n*s n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hp (Eventually.of_forall (fun _ => by positivity)) ?_
    filter_upwards [evnat 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have hl : 0 ≤ L n := Real.sqrt_nonneg _
    have hs := Nat.le_ceil (t*L n)
    have hsq : t^2 * Real.logb 2 n ≤ ((s n*s n : ℕ) : ℝ) := by
      rw [Nat.cast_mul, ← Real.sq_sqrt (show 0 ≤ Real.logb 2 (n : ℝ) from
        div_nonneg (Real.log_nonneg hn') (Real.log_pos (by norm_num)).le)]
      change t^2 * L n ^ 2 ≤ (s n : ℝ) * s n
      nlinarith [mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ (s n : ℝ) + t*L n by positivity)]
    have hq : (1/2 : ℝ)^(s n*s n) ≤ (n : ℝ)^(-(t^2)) := by
      rw [← Real.rpow_natCast, ← Rhalf hn0 (t^2)]
      exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hsq
    calc
      _ ≤ (n : ℝ)*(n : ℝ)^(-(t^2)) := mul_le_mul (by exact_mod_cast Nat.div_le_self n (s n)) hq (by positivity) hn0.le
      _ = _ := by
        nth_rw 1 [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn0]
        congr 1
        ring
  simpa using h1.add h2
lemma lower_asym (a : ℝ) (ha : a < 1) : ∀ᶠ n : ℕ in atTop, a < expected n / S n := by
  let c := (max a 0 + 1)/2
  have hc1 : c < 1 := by dsimp [c]; have hh : max a 0 < 1 := max_lt ha (by norm_num); linarith
  have hc0 : 0 < c := by dsimp [c]; positivity
  have hca : a < c := by dsimp [c]; linarith [le_max_left a 0]
  let t := c⁻¹
  have ht : 1 < t := (one_lt_inv₀ hc0).2 hc1
  have ht0 : 0 < t := by linarith
  let s := fun n => ⌈t*L n⌉₊
  let r := fun n => n / s n
  have h := (lower_R ht0).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub (loss_small ht))
  have hlim : Tendsto (fun n => (r n : ℝ) / S n * (1-((s n : ℝ)^2*(3/4 : ℝ)^(s n-2)+
        (r n : ℝ)*(1/2 : ℝ)^(s n*s n)))) atTop (𝓝 c) := by
    simpa [t, s, r] using h
  filter_upwards [hlim.eventually_const_lt hca, Ltop.eventually_gt_atTop 0, Stop.eventually_gt_atTop 0] with n hn hl hs
  refine hn.trans_le ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (lower_bound n (r n) (s n) (Nat.ceil_pos.mpr (mul_pos ht0 hl)) (Nat.div_mul_le_self _ _)) hs.le
lemma mono_scale : Monotone scale := by
  intro m n h
  unfold scale
  apply max_le_max le_rfl
  apply Nat.floor_mono
  have hmono : MonotoneOn (fun x : ℝ => x / Real.sqrt (Real.logb 2 x)) (Set.Ici 3) := by
    intro x hx y hy hxy
    have hx' : (3 : ℝ) ≤ x := hx
    have hy' : (3 : ℝ) ≤ y := hy
    have hex : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have hlog := Real.log_div_self_antitoneOn (hex.trans hx') (hex.trans hy') hxy
    have hx0 : 0 < x := by linarith
    have hy0 : 0 < y := by linarith
    have hlx : 0 < Real.log x := Real.log_pos (by linarith)
    have hly : 0 < Real.log y := Real.log_pos (by linarith)
    have hb : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hrat : Real.logb 2 y / y ^ 2 ≤ Real.logb 2 x / x ^ 2 := by
      have hh := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hlog hb.le) hy0.le
      have hh' := div_le_div_of_nonneg_left (show 0 ≤ Real.log x / x / Real.log 2 by positivity) hx0 hxy
      calc
        _ = Real.log y / y / Real.log 2 / y := by unfold Real.logb; ring
        _ ≤ Real.log x / x / Real.log 2 / x := hh.trans hh'
        _ = _ := by unfold Real.logb; ring
    have hxlog : 0 < Real.logb 2 x := div_pos hlx hb
    have hylog : 0 < Real.logb 2 y := div_pos hly hb
    have hr := Real.sqrt_le_sqrt hrat
    rw [Real.sqrt_div hylog.le, Real.sqrt_div hxlog.le, Real.sqrt_sq hy0.le, Real.sqrt_sq hx0.le] at hr
    rw [div_le_div_iff₀ (Real.sqrt_pos.2 hxlog) (Real.sqrt_pos.2 hylog)]
    linarith [(div_le_div_iff₀ hy0 hx0).1 hr]
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast h
  by_cases hm : (3 : ℝ) ≤ m
  · have hn := hm.trans hmn
    rw [max_eq_right hm, max_eq_right hn]
    exact hmono (Set.mem_Ici.mpr hm) (Set.mem_Ici.mpr hn) hmn
  · have hm' : (m : ℝ) ≤ 3 := le_of_not_ge hm
    rw [max_eq_left hm']
    by_cases hn : (3 : ℝ) ≤ n
    · rw [max_eq_right hn]
      exact (div_le_div_of_nonneg_right hm' (Real.sqrt_nonneg _)).trans (hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hn) hn)
    · rw [max_eq_left (le_of_not_ge hn)]
      exact div_le_div_of_nonneg_right hmn (Real.sqrt_nonneg _)
lemma finish (h : Tendsto (fun n => expected n / S n) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => expected n / (n : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => expected n / (scale n : ℝ)) atTop (𝓝 1) := by
  constructor
  · apply (by simpa using h.mul Ltop.inv_tendsto_atTop : Tendsto (fun n => expected n / S n * (L n)⁻¹) atTop (𝓝 0)).congr'
    filter_upwards [Ltop.eventually_gt_atTop 0, evnat 1] with n hn hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [divS]; field_simp
  · have hsc : Tendsto (fun n => (scale n : ℝ) / S n) atTop (𝓝 1) := by
      refine (floor_ratio Stop).congr' ?_
      filter_upwards [evnat 3, Stop.eventually_ge_atTop 1] with n hn hs
      have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
      have hfl : 1 ≤ ⌊S n⌋₊ := Nat.le_floor (by simpa using hs)
      unfold scale
      rw [max_eq_right hn']
      change (⌊S n⌋₊ : ℝ) / S n = (max 1 ⌊S n⌋₊ : ℕ) / S n
      rw [max_eq_right hfl]
    have hd := h.div hsc one_ne_zero
    rw [div_one] at hd
    refine hd.congr' ?_
    filter_upwards [Stop.eventually_gt_atTop 0] with n hn
    change (expected n / S n) / ((scale n : ℝ) / S n) = _
    exact div_div_div_cancel_right₀ hn.ne' _ _

end OMA.Had

theorem OMA.solution : type_of% @OMA.S_mo_378950.main := by
  have h : Tendsto (fun n => expected n / OMA.Had.S n) atTop (𝓝 1) :=
    tendsto_order.2 ⟨OMA.Had.lower_asym, OMA.Had.upper_asym⟩
  exact ⟨(OMA.Had.finish h).1, OMA.Had.mono_scale, (OMA.Had.finish h).2⟩