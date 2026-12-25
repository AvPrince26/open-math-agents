import OMAStatements.S_mo_21520
import Mathlib

/-!
Reduction mo-21520.R2: the multiply intersecting problem, with part of the range `r ≥ 3` settled.
Credit: @SirMacke

If `F` is `r`-wise `t`-intersecting and has no common `t`-set, then dropping one member of the tuple
at a time gains one common point each time, so `F` is pairwise `(t + r - 2)`-intersecting.
The Ahlswede-Khachatrian theorem (`H1`) bounds `F` by a pairwise candidate for `t + r - 2`.
Its candidate of index 1 is exactly the candidate of index 1 for `(r, t)`, and the one of index 0
lies in a `t`-star. A double count (`mono`) shows that no later index is larger as soon as
`(t + r - 1) * (k - (t + r - 1)) + 2 * k + 4 ≤ 2 * n`. So for `r ≥ 3` only the range below that
bound is left (`H2`), and there the family may be assumed to have no common `t`-set and to satisfy
all the derived intersection conditions.
-/

namespace OMA.R_mo_21520_R2

open OMA.S_mo_21520
open scoped Classical

private lemma card_pre {n m : ℕ} (hmn : m ≤ n) :
    (Finset.univ.filter (fun x : Fin n => x.val < m)).card = m := by
  have hmap : (Finset.univ : Finset (Fin m)).map (Fin.castLEEmb hmn) =
      Finset.univ.filter (fun x : Fin n => x.val < m) := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Fin.coe_castLEEmb, Finset.mem_filter]
    exact ⟨fun ⟨y, hy⟩ => by rw [← hy]; exact y.isLt, fun hx => ⟨⟨x.val, hx⟩, Fin.ext rfl⟩⟩
  rw [← hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- A family all of whose members contain a common `t`-set is at most the index-0 candidate. -/
private lemma star_le {n k r t : ℕ} (htn : t ≤ n) (T : Finset (Fin n)) (hT : T.card = t)
    (F : Finset (Finset (Fin n))) (hcard : ∀ A ∈ F, A.card = k) (hsub : ∀ A ∈ F, T ⊆ A) :
    F.card ≤ (frankl n k r t 0).card := by
  let S : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => x.val < t)
  have hS : S.card = t := card_pre htn
  let e : {x // x ∈ T} ≃ {x // x ∈ S} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hT, hS])
  let σ : Equiv.Perm (Fin n) := e.extendSubtype
  refine Finset.card_le_card_of_injOn (fun A => A.map σ.toEmbedding) ?_
    (fun A _ B _ h => Finset.map_injective _ h)
  intro A hA
  have hA' : A ∈ F := hA
  have goal : A.map σ.toEmbedding ∈ frankl n k r t 0 := by
    rw [frankl, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, by rw [Finset.card_map]; exact hcard A hA'⟩, ?_⟩
    rw [mul_zero, mul_zero, add_zero]
    calc t = (T.map σ.toEmbedding).card := by rw [Finset.card_map, hT]
      _ ≤ _ := by
        apply Finset.card_le_card
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
        have hxS : σ x ∈ S := e.extendSubtype_mem x hx
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_map_of_mem _ (hsub A hA' hx), (Finset.mem_filter.mp hxS).2⟩
  exact goal

/-- Dropping one member from the tuple gains a common point, unless the family is a star. -/
private lemma step {n m t : ℕ} {F : Finset (Finset (Fin n))} (hF : F.Nonempty)
    (h : multiInter (m + 1) t F) :
    multiInter m (t + 1) F ∨ ∃ T : Finset (Fin n), T.card = t ∧ ∀ A ∈ F, T ⊆ A := by
  by_cases hm : multiInter m (t + 1) F
  · exact Or.inl hm
  right
  unfold multiInter at hm
  push Not at hm
  obtain ⟨a, ha, hlt⟩ := hm
  let T : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => ∀ j, x ∈ a j)
  have hTle : T.card ≤ t := Nat.lt_succ_iff.mp hlt
  have key : ∀ A ∈ F, t ≤ (T ∩ A).card := by
    intro A hA
    have h1 := h (Fin.cons A a) (by
      intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · simpa using hA
      · simpa using ha j)
    refine le_trans h1 (Finset.card_le_card ?_)
    intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩, ?_⟩
    · simpa using hx' j.succ
    · simpa using hx' 0
  obtain ⟨A₀, hA₀⟩ := hF
  refine ⟨T, le_antisymm hTle ((key A₀ hA₀).trans (Finset.card_le_card Finset.inter_subset_left)),
    fun A hA => ?_⟩
  have : T ∩ A = T := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
    (hTle.trans (key A hA))
  rw [← this]
  exact Finset.inter_subset_right

private lemma climb {n m : ℕ} {F : Finset (Finset (Fin n))} (hF : F.Nonempty) (d : ℕ) :
    ∀ t : ℕ, multiInter (m + d) t F →
      (¬ ∃ T : Finset (Fin n), T.card = t ∧ ∀ A ∈ F, T ⊆ A) → multiInter m (t + d) F := by
  induction d with
  | zero => intro t h _; exact h
  | succ d ih =>
    intro t h hs
    rcases step hF (show multiInter ((m + d) + 1) t F from h) with h' | h'
    · have := ih (t + 1) h' (by
        rintro ⟨T, hT, hTA⟩
        obtain ⟨U, hU, hUc⟩ := Finset.exists_subset_card_eq (show t ≤ T.card by omega)
        exact hs ⟨U, hUc, fun A hA => hU.trans (hTA A hA)⟩)
      rwa [show t + (d + 1) = t + 1 + d by omega]
    · exact absurd h' hs

private lemma split_card {n m : ℕ} (p q : Fin n) (hp : p.val = m) (hq : q.val = m + 1)
    (A : Finset (Fin n)) :
    (A.filter (fun x => x.val < m + 2)).card = (A.filter (fun x => x.val < m)).card +
      (if p ∈ A then 1 else 0) + (if q ∈ A then 1 else 0) := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_ite_eq' A p (fun _ => 1),
    ← Finset.sum_ite_eq' A q (fun _ => 1), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Fin.ext_iff, hp, hq]
  split_ifs <;> omega

private lemma split_card' {n m : ℕ} (A : Finset (Fin n)) :
    A.card = (A.filter (fun x => x.val < m)).card + (A.filter (fun x => m ≤ x.val)).card := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> omega

/-- Consecutive pairwise candidates: explicit condition for the size to be non-increasing. -/
private lemma mono {n k t i : ℕ} (hti : 1 ≤ t + i) (hn : t + 2 * (i + 1) ≤ n)
    (hdeg : t + i + 1 ≤ k → (t + i) * (k - (t + i)) ≤ (i + 1) * (n - k - (i + 1))) :
    (frankl n k 2 t (i + 1)).card ≤ (frankl n k 2 t i).card := by
  obtain ⟨m, hm⟩ : ∃ m, m = t + 2 * i := ⟨_, rfl⟩
  let p : Fin n := ⟨m, by omega⟩
  let q : Fin n := ⟨m + 1, by omega⟩
  have hp : p.val = m := rfl
  have hq : q.val = m + 1 := rfl
  have memI : ∀ A : Finset (Fin n), A ∈ frankl n k 2 t i ↔
      A.card = k ∧ t + i ≤ (A.filter (fun x => x.val < m)).card := by
    intro A
    rw [frankl, Finset.mem_filter, Finset.mem_powersetCard, hm]
    simp
  have memJ : ∀ A : Finset (Fin n), A ∈ frankl n k 2 t (i + 1) ↔
      A.card = k ∧ t + i + 1 ≤ (A.filter (fun x => x.val < m)).card +
      (if p ∈ A then 1 else 0) + (if q ∈ A then 1 else 0) := by
    intro A
    rw [← split_card p q hp hq, frankl, Finset.mem_filter, Finset.mem_powersetCard, hm,
      show t + 2 * (i + 1) = t + 2 * i + 2 by ring, show t + (2 - 1) * (i + 1) = t + i + 1 by omega]
    simp
  rw [← Finset.card_sdiff_le_card_sdiff_iff]
  set X := frankl n k 2 t (i + 1) \ frankl n k 2 t i with hX
  set Y := frankl n k 2 t i \ frankl n k 2 t (i + 1) with hY
  have memX : ∀ A ∈ X, A.card = k ∧ (A.filter (fun x => x.val < m)).card + 1 = t + i ∧
      p ∈ A ∧ q ∈ A := by
    intro A hA
    rw [hX, Finset.mem_sdiff, memI, memJ] at hA
    obtain ⟨⟨h1, h2⟩, h3⟩ := hA
    have h4 : ¬ t + i ≤ (A.filter (fun x => x.val < m)).card := fun h => h3 ⟨h1, h⟩
    by_cases hpA : p ∈ A <;> by_cases hqA : q ∈ A <;> simp only [hpA, hqA, if_true, if_false] at h2 <;>
      first | (exact ⟨h1, by omega, hpA, hqA⟩) | (exfalso; omega)
  have memY : ∀ B, B ∈ Y ↔ B.card = k ∧ (B.filter (fun x => x.val < m)).card = t + i ∧
      p ∉ B ∧ q ∉ B := by
    intro B
    rw [hY, Finset.mem_sdiff, memI, memJ]
    by_cases hpA : p ∈ B <;> by_cases hqA : q ∈ B <;>
      simp only [hpA, hqA, if_true, if_false, not_true, not_false_iff, and_true, and_false,
        iff_false] <;> omega
  rcases X.eq_empty_or_nonempty with hXe | ⟨A₀, hA₀⟩
  · rw [hXe, Finset.card_empty]; exact Nat.zero_le _
  have cR : ∀ A : Finset (Fin n), A.card = (A.filter (fun x => x.val < m)).card +
      (if p ∈ A then 1 else 0) + (if q ∈ A then 1 else 0) +
      (A.filter (fun x => m + 2 ≤ x.val)).card := by
    intro A
    rw [← split_card p q hp hq]
    exact split_card' A
  have hk : t + i + 1 ≤ k := by
    obtain ⟨h1, h2, h3, h4⟩ := memX A₀ hA₀
    have := cR A₀
    simp only [h3, h4, if_true] at this
    omega
  have hd := hdeg hk
  let rel : Finset (Fin n) → Finset (Fin n) → Prop := fun A B =>
    ∃ u v : Fin n, u.val < m ∧ m + 2 ≤ v.val ∧ u ∈ B ∧ v ∈ B ∧
      A = insert p (insert q ((B.erase u).erase v))
  have dc : X.card * ((i + 1) * (n - k - (i + 1))) ≤ Y.card * ((t + i) * (k - (t + i))) := by
    apply Finset.card_mul_le_card_mul rel
    · intro A hA
      obtain ⟨h1, h2, h3, h4⟩ := memX A hA
      let U : Finset (Fin n) := (Finset.univ.filter (fun x : Fin n => x.val < m)) \ A
      let V : Finset (Fin n) := (Finset.univ.filter (fun x : Fin n => m + 2 ≤ x.val)) \ A
      have hU : U.card = i + 1 := by
        have e1 := Finset.card_sdiff_add_card_inter (Finset.univ.filter (fun x : Fin n => x.val < m)) A
        have e2 : (Finset.univ.filter (fun x : Fin n => x.val < m)) ∩ A =
            A.filter (fun x => x.val < m) := by ext x; simp [and_comm]
        rw [e2, card_pre (by omega)] at e1
        change U.card + _ = _ at e1
        omega
      have hV : V.card = n - k - (i + 1) := by
        have e1 := Finset.card_sdiff_add_card_inter
          (Finset.univ.filter (fun x : Fin n => m + 2 ≤ x.val)) A
        have e2 : (Finset.univ.filter (fun x : Fin n => m + 2 ≤ x.val)) ∩ A =
            A.filter (fun x => m + 2 ≤ x.val) := by ext x; simp [and_comm]
        have e3 := split_card' (m := m + 2) (Finset.univ : Finset (Fin n))
        rw [card_pre (by omega), Finset.card_univ, Fintype.card_fin] at e3
        have e4 := cR A
        simp only [h3, h4, if_true] at e4
        rw [e2] at e1
        change V.card + _ = _ at e1
        omega
      have hUV : (i + 1) * (n - k - (i + 1)) = (U ×ˢ V).card := by
        rw [Finset.card_product, hV, hU]
      rw [hUV]
      have uprop : ∀ u ∈ U, u.val < m ∧ u ∉ A := by
        intro u hu; simpa [U] using hu
      have vprop : ∀ v ∈ V, m + 2 ≤ v.val ∧ v ∉ A := by
        intro v hv; simpa [V] using hv
      refine Finset.card_le_card_of_injOn
        (fun w => insert w.1 (insert w.2 ((A.erase p).erase q))) ?_ ?_
      · rintro ⟨u, v⟩ huv
        obtain ⟨hu, hv⟩ := Finset.mem_product.mp (Finset.mem_coe.mp huv)
        obtain ⟨hu1, hu2⟩ := uprop u hu
        obtain ⟨hv1, hv2⟩ := vprop v hv
        have nup : u ≠ p := fun h => by rw [h, hp] at hu1; omega
        have nuq : u ≠ q := fun h => by rw [h, hq] at hu1; omega
        have nvp : v ≠ p := fun h => by rw [h, hp] at hv1; omega
        have nvq : v ≠ q := fun h => by rw [h, hq] at hv1; omega
        have nuv : u ≠ v := fun h => by rw [h] at hu1; omega
        have npq : p ≠ q := fun h => by have := congrArg Fin.val h; omega
        have hv3 : v ∉ (A.erase p).erase q := fun h =>
          hv2 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
        have hu3 : u ∉ insert v ((A.erase p).erase q) := fun h => by
          rcases Finset.mem_insert.mp h with h | h
          · exact nuv h
          · exact hu2 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
        have hBY : insert u (insert v ((A.erase p).erase q)) ∈ Y := by
          rw [memY]
          refine ⟨?_, ?_, ?_, ?_⟩
          · have e4 := cR A
            simp only [h3, h4, if_true] at e4
            rw [Finset.card_insert_of_notMem hu3, Finset.card_insert_of_notMem hv3,
              Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨npq.symm, h4⟩),
              Finset.card_erase_of_mem h3]
            omega
          · have e5 : (insert u (insert v ((A.erase p).erase q))).filter (fun x => x.val < m) =
                insert u (A.filter (fun x => x.val < m)) := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
              constructor
              · rintro ⟨h | h | h, hx⟩
                · exact Or.inl h
                · exfalso; rw [h] at hx; omega
                · exact Or.inr ⟨h.2.2, hx⟩
              · rintro (h | ⟨h, hx⟩)
                · exact ⟨Or.inl h, by rw [h]; exact hu1⟩
                · exact ⟨Or.inr (Or.inr ⟨fun e => by rw [e, hq] at hx; omega,
                    fun e => by rw [e, hp] at hx; omega, h⟩), hx⟩
            rw [e5, Finset.card_insert_of_notMem (fun h => hu2 (Finset.mem_filter.mp h).1)]
            omega
          · simp [nup.symm, nvp.symm]
          · simp [nuq.symm, nvq.symm]
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hBY, u, v, hu1, hv1, ?_, ?_, ?_⟩)
        · simp
        · simp
        · ext x
          simp only [Finset.mem_insert, Finset.mem_erase]
          by_cases x1 : x = p
          · simp [x1, h3]
          by_cases x2 : x = q
          · simp [x2, h4]
          by_cases x3 : x = u
          · simp [x3, hu2, nup, nuq]
          by_cases x4 : x = v
          · simp [x4, hv2, nvp, nvq]
          simp [x1, x2, x3, x4]
      · rintro ⟨u, v⟩ huv ⟨u', v'⟩ huv' heq
        obtain ⟨hu, hv⟩ := Finset.mem_product.mp (Finset.mem_coe.mp huv)
        obtain ⟨hu', hv'⟩ := Finset.mem_product.mp (Finset.mem_coe.mp huv')
        obtain ⟨hu1, hu2⟩ := uprop u hu
        obtain ⟨hv1, hv2⟩ := vprop v hv
        obtain ⟨hu1', hu2'⟩ := uprop u' hu'
        obtain ⟨hv1', hv2'⟩ := vprop v' hv'
        have heq' : insert u (insert v ((A.erase p).erase q)) =
          insert u' (insert v' ((A.erase p).erase q)) := heq
        have a1 : u ∈ insert u' (insert v' ((A.erase p).erase q)) := by rw [← heq']; simp
        have a2 : v ∈ insert u' (insert v' ((A.erase p).erase q)) := by rw [← heq']; simp
        simp only [Finset.mem_insert, Finset.mem_erase, hu2, hv2, and_false, or_false] at a1 a2
        have b1 : u = u' := by
          rcases a1 with h | h
          · exact h
          · rw [h] at hu1; omega
        have b2 : v = v' := by
          rcases a2 with h | h
          · rw [h] at hv1; omega
          · exact h
        rw [b1, b2]
    · intro B hB
      obtain ⟨h1, h2, h3, h4⟩ := (memY B).mp hB
      have e4 := cR B
      simp only [h3, h4, if_false] at e4
      have e5 : (B.filter (fun x => m + 2 ≤ x.val)).card = k - (t + i) := by omega
      have hBB : (t + i) * (k - (t + i)) = ((B.filter (fun x => x.val < m)) ×ˢ
          (B.filter (fun x => m + 2 ≤ x.val))).card := by
        rw [Finset.card_product, e5, h2]
      rw [hBB]
      refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le
        (f := fun w : Fin n × Fin n => insert p (insert q ((B.erase w.1).erase w.2))))
      intro A hA
      obtain ⟨_, u, v, hu, hv, huB, hvB, hAe⟩ := Finset.mem_filter.mp hA
      exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨huB, hu⟩, Finset.mem_filter.mpr ⟨hvB, hv⟩⟩, hAe.symm⟩
  have hpos : 0 < (t + i) * (k - (t + i)) := Nat.mul_pos (by omega) (by omega)
  exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ hd).trans dc) hpos

private lemma deg_ok {n k t i : ℕ} (ht : 2 ≤ t) (hi : 1 ≤ i)
    (hc : 2 * k + 4 + (t + 1) * (k - (t + 1)) ≤ 2 * n) (hk : t + i + 1 ≤ k) :
    (t + i) * (k - (t + i)) ≤ (i + 1) * (n - k - (i + 1)) := by
  obtain ⟨τ, rfl⟩ := Nat.exists_eq_add_of_le ht
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hk
  have e1 : 2 + τ + (1 + j) + 1 + b - (2 + τ + 1) = b + 1 + j := by omega
  have e2 : 2 + τ + (1 + j) + 1 + b - (2 + τ + (1 + j)) = b + 1 := by omega
  rw [e1] at hc
  rw [e2]
  have h3 : 3 * (b + 1 + j) ≤ (2 + τ + 1) * (b + 1 + j) := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨c, hcn⟩ : ∃ c, n = 2 + τ + (1 + j) + 1 + b + (1 + j + 1) + c :=
    Nat.exists_eq_add_of_le (by omega)
  have e3 : n - (2 + τ + (1 + j) + 1 + b) - (1 + j + 1) = c := by omega
  rw [e3]
  have h4 : (2 + τ + 1) * (b + 1 + j) ≤ 2 * (c + j) := by omega
  have h5 := Nat.mul_le_mul_left (j + 2) h4
  nlinarith [Nat.zero_le (j * τ * b), Nat.zero_le (j * τ * j), Nat.zero_le (j * b),
    Nat.zero_le (j * j), Nat.zero_le (j * τ)]

private lemma chain {n k t : ℕ} (ht : 2 ≤ t)
    (hc : 2 * k + 4 + (t + 1) * (k - (t + 1)) ≤ 2 * n) (i : ℕ) (hi : 1 ≤ i) :
    t + 2 * i ≤ n → (frankl n k 2 t i).card ≤ (frankl n k 2 t 1).card := by
  induction i, hi using Nat.le_induction with
  | base => intro _; exact le_rfl
  | succ i hi ih =>
    intro hn
    exact (mono (by omega) hn (deg_ok ht hi hc)).trans (ih (by omega))

private lemma frankl_zero_le {n k r t t' : ℕ} (htt : t ≤ t') (htn : t' ≤ n) :
    (frankl n k 2 t' 0).card ≤ (frankl n k r t 0).card := by
  refine star_le (htt.trans htn) (Finset.univ.filter (fun x : Fin n => x.val < t))
    (card_pre (htt.trans htn)) _ ?_ ?_
  · intro A hA
    exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2
  · intro A hA x hx
    have h2 := (Finset.mem_filter.mp hA).2
    rw [mul_zero, mul_zero, add_zero] at h2
    have hs : A.filter (fun x => x.val < t') ⊆ Finset.univ.filter (fun x : Fin n => x.val < t') :=
      Finset.filter_subset_filter _ (Finset.subset_univ A)
    have he := Finset.eq_of_subset_of_card_le hs (by rw [card_pre htn]; exact h2)
    have hx' : x ∈ Finset.univ.filter (fun x : Fin n => x.val < t') :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hx).2 htt⟩
    rw [← he] at hx'
    exact (Finset.mem_filter.mp hx').1

private lemma frankl_one_eq {n k s t : ℕ} :
    frankl n k 2 (t + s) 1 = frankl n k (s + 2) t 1 := by
  unfold frankl
  rw [show t + s + (2 - 1) * 1 = t + (s + 2 - 1) * 1 by omega,
    show t + s + 2 * 1 = t + (s + 2) * 1 by omega]

private lemma card_le_one' {n k t : ℕ} (hkt : k ≤ t) {F : Finset (Finset (Fin n))}
    (hcard : ∀ A ∈ F, A.card = k) (h : multiInter 2 t F) : F.card ≤ 1 := by
  rw [Finset.card_le_one]
  have key : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B := by
    intro A hA B hB
    have h1 := h ![A, B] (by intro j; fin_cases j <;> simp [hA, hB])
    have h2 : (Finset.univ.filter fun x : Fin n => ∀ j, x ∈ (![A, B] : Fin 2 → _) j) = A ∩ B := by
      ext x; simp [Fin.forall_fin_two]
    rw [h2] at h1
    have := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₁ := A) (s₂ := B))
      (by rw [hcard A hA]; omega)
    rw [← this]
    exact Finset.inter_subset_right
  exact fun A hA B hB => (key A hA B hB).antisymm (key B hB A hA)

private lemma frankl_zero_pos {n k r t : ℕ} (htk : t ≤ k) (hkn : k ≤ n) :
    1 ≤ (frankl n k r t 0).card := by
  have h := star_le (k := k) (r := r) (htk.trans hkn)
    (Finset.univ.filter (fun x : Fin n => x.val < t)) (card_pre (htk.trans hkn))
    {Finset.univ.filter (fun x : Fin n => x.val < k)}
    (by intro A hA; rw [Finset.mem_singleton.mp hA]; exact card_pre hkn)
    (by
      intro A hA x hx
      rw [Finset.mem_singleton.mp hA]
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hx).2 htk⟩)
  simpa using h

/-- Dense range: every `k`-set lies in the candidate of index `n - k`. -/
private lemma dense {n k r t : ℕ} (hr : 1 ≤ r) (hpig : t + r * (n - k) ≤ n)
    (F : Finset (Finset (Fin n))) (hcard : ∀ A ∈ F, A.card = k) :
    F.card ≤ (frankl n k r t (n - k)).card := by
  refine Finset.card_le_card fun A hA => ?_
  rw [frankl, Finset.mem_filter, Finset.mem_powersetCard]
  refine ⟨⟨Finset.subset_univ _, hcard A hA⟩, ?_⟩
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨L, hL⟩ : ∃ L, L = t + (1 + s) * (n - k) := ⟨_, rfl⟩
  rw [← hL] at hpig ⊢
  have e1 := Finset.card_sdiff_add_card_inter (Finset.univ.filter (fun x : Fin n => x.val < L)) A
  have e2 : (Finset.univ.filter (fun x : Fin n => x.val < L)) ∩ A =
      A.filter (fun x => x.val < L) := by ext x; simp [and_comm]
  have e3 : ((Finset.univ.filter (fun x : Fin n => x.val < L)) \ A).card ≤ n - k := by
    refine (Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl)).trans ?_
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin,
      hcard A hA]
  rw [e2, card_pre hpig] at e1
  have e4 : (1 + s) * (n - k) = (1 + s - 1) * (n - k) + (n - k) := by
    rw [Nat.add_sub_cancel_left]; ring
  omega

/-- The Ahlswede-Khachatrian theorem for pairwise `t`-intersecting uniform families, in the range
where it is not immediate. -/
def H1 : Prop :=
  ∀ (n k t : ℕ), 1 ≤ t → t < k → k < n → n < t + 2 * (n - k) →
    ∀ F : Finset (Finset (Fin n)), F.Nonempty → (∀ A ∈ F, A.card = k) → multiInter 2 t F →
    ∃ i : ℕ, t + 2 * i ≤ n ∧ F.card ≤ (frankl n k 2 t i).card

/-- The remaining range for `r ≥ 3`: `n` is below an explicit bound, the family has no common
`t`-set, and every `m ≤ r` members share at least `t + r - m` points. -/
def H2 : Prop :=
  ∀ (n k r t : ℕ), 3 ≤ r → 1 ≤ t → t + r ≤ k → k + 2 ≤ n → n < t + r * (n - k) →
    2 * n < 2 * k + 4 + (t + r - 1) * (k - (t + r - 1)) →
    ∀ F : Finset (Finset (Fin n)), F.Nonempty → (∀ A ∈ F, A.card = k) →
    (∀ m d : ℕ, m + d = r → multiInter m (t + d) F) →
    (¬ ∃ T : Finset (Fin n), T.card = t ∧ ∀ A ∈ F, T ⊆ A) →
    ∃ i : ℕ, t + r * i ≤ n ∧ F.card ≤ (frankl n k r t i).card

theorem main : H1 → H2 → type_of% @OMA.S_mo_21520.main := by
  intro h1 h2 n k r t hr ht htk hkn F hcard hinter
  rcases F.eq_empty_or_nonempty with rfl | hF
  · exact ⟨0, by simpa using htk.trans hkn, by simp⟩
  by_cases hpig : t + r * (n - k) ≤ n
  · exact ⟨n - k, hpig, dense (by omega) hpig F hcard⟩
  have hkn' : k < n := by
    rcases hkn.lt_or_eq with h | h
    · exact h
    · exfalso; apply hpig; subst h; simpa using htk
  by_cases hstar : ∃ T : Finset (Fin n), T.card = t ∧ ∀ A ∈ F, T ⊆ A
  · obtain ⟨T, hT, hTA⟩ := hstar
    exact ⟨0, by simpa using htk.trans hkn, star_le (htk.trans hkn) T hT F hcard hTA⟩
  have hall : ∀ m d : ℕ, m + d = r → multiInter m (t + d) F := by
    intro m d hmd
    subst hmd
    exact climb hF d t hinter hstar
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have hpair : multiInter 2 (t + s) F := hall 2 s (by omega)
  by_cases hks : k ≤ t + s
  · exact ⟨0, by simpa using htk.trans hkn,
      (card_le_one' hks hcard hpair).trans (frankl_zero_pos htk hkn)⟩
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact h1 n k t ht (by omega) hkn' (by simpa using hpig) F hF hcard hinter
  have hk2 : k + 2 ≤ n := by
    by_contra hcon
    have hn1 : n = k + 1 := by omega
    subst hn1
    apply hpig
    rw [Nat.add_sub_cancel_left]
    omega
  have hs1 : t + (s + 2) - 1 = t + s + 1 := by omega
  by_cases hc : 2 * k + 4 + (t + s + 1) * (k - (t + s + 1)) ≤ 2 * n
  · have hpig2 : n < t + s + 2 * (n - k) := by
      have : 4 * (k - (t + s + 1)) ≤ 2 * n - 2 * k - 4 ∨ 3 * (k - (t + s + 1)) ≤ 2 * n - 2 * k - 4 := by
        right
        have := Nat.mul_le_mul_right (k - (t + s + 1)) (show 3 ≤ t + s + 1 by omega)
        omega
      omega
    obtain ⟨i, hi, hle⟩ := h1 n k (t + s) (by omega) (by omega) hkn' hpig2 F hF hcard hpair
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · exact ⟨0, by simpa using htk.trans hkn, hle.trans (frankl_zero_le (by omega) (by omega))⟩
    · refine ⟨1, by omega, ?_⟩
      rw [← frankl_one_eq]
      exact hle.trans (chain (by omega) hc i hipos hi)
  · have hkr : t + (s + 2) ≤ k := by
      by_contra hcon
      have : k - (t + s + 1) = 0 := by omega
      rw [this] at hc
      omega
    exact h2 n k (s + 2) t (by omega) ht hkr hk2 (Nat.lt_of_not_ge hpig)
      (by rw [hs1]; omega) F hF hcard hall hstar

end OMA.R_mo_21520_R2
