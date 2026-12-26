import OMAReductions.R_Erdos128_erdos_128_R4_H2_R6

/-!
# Balanced paired-family sparse-half theorem at the sharp constant 1/50

Proves `OMA.R_Erdos128_erdos_128_R4_H2_R6.H1` by a three-case averaging argument
with `O = f⁻¹(inl _)`, `a = |O|`, `wing i b = f⁻¹(inr (i, b))`, `w i = |wing i false| = |wing i true|`,
`W = ∑ i, w i`, so `a + 2 * W = n` and `k = n / 2`.

1. If `k ≤ a`, any `k`-subset of `O` is independent.
2. If `a < k` and `2 * n ≤ 5 * a`, pick the sparser wing `x i` against `O` in each pair
   (giving `2 * e(O, U x) ≤ a * W`), and take `O` together with the `k - a` vertices of `U x`
   of least degree into `O`. Then `2 * e ≤ (k - a) * a`, and `25 * a * (n - 2 * a) ≤ 2 * n^2`.
3. If `a < k` and `5 * a < 2 * n`: if `k ≤ W`, take a `k`-subset of `U false`. Otherwise let
   `m` maximize `w i` and set `r = k - W` (`2 * r ≤ a`).
   - If `3 * w m ≤ W`, add `r` vertices of `U true` to `U false`, giving
     `e ≤ r * w m`, so `600 * e ≤ 50 * a * (n - a) ≤ 12 * n^2`.
   - If `W < 3 * w m`, let `O_b` be the larger half of `O` by `bits _ m`, set `x m = !b`
     (so `e(O_b, wing m (x m)) = 0`), pick the sparser wing `x i` against `O_b` for `i ≠ m`,
     and add the `r` vertices of `O_b` of least degree into `U x` to `U x`. Then
     `2 * e ≤ r * (W - w m)`, so `1200 * e ≤ 100 * a * (n - a) ≤ 24 * n^2`.
-/

open Finset SimpleGraph

private lemma card_cross_eq {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hdisj : Disjoint A B)
    (hA : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    (hB : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v) :
    (G.induce ((A ∪ B : Finset V) : Set V)).edgeSet.ncard =
      ∑ u ∈ A, (B.filter (G.Adj u)).card := by
  classical
  set H := G.induce ((A ∪ B : Finset V) : Set V)
  have h2 : 2 * H.edgeSet.ncard = ∑ v ∈ A ∪ B, ((A ∪ B).filter (G.Adj v)).card := by
    rw [← H.coe_edgeFinset, Set.ncard_coe_finset, ← H.sum_degrees_eq_twice_card_edges]
    rw [← Finset.sum_coe_sort (A ∪ B)]
    refine Fintype.sum_equiv (Equiv.refl _) _ _ fun v => ?_
    simp only [Equiv.refl_apply]
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ => (w : V)) ?_ ?_ ?_
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      exact mem_filter.mpr ⟨by simp, hw⟩
    · intro x _ y _ h; exact Subtype.ext h
    · intro w hw
      obtain ⟨hwS, hadj⟩ := mem_filter.mp hw
      exact ⟨⟨w, Finset.mem_coe.mpr hwS⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj, rfl⟩
  rw [Finset.sum_union hdisj] at h2
  have hsumA : ∑ v ∈ A, ((A ∪ B).filter (G.Adj v)).card =
      ∑ v ∈ A, (B.filter (G.Adj v)).card := by
    refine Finset.sum_congr rfl fun v hv => ?_
    congr 1; ext w
    simp only [mem_filter, mem_union]
    exact ⟨fun ⟨hw, ha⟩ => ⟨hw.resolve_left (fun h => hA v hv w h ha), ha⟩,
      fun ⟨hw, ha⟩ => ⟨Or.inr hw, ha⟩⟩
  have hsumB : ∑ v ∈ B, ((A ∪ B).filter (G.Adj v)).card =
      ∑ v ∈ B, (A.filter (G.Adj v)).card := by
    refine Finset.sum_congr rfl fun v hv => ?_
    congr 1; ext w
    simp only [mem_filter, mem_union]
    exact ⟨fun ⟨hw, ha⟩ => ⟨hw.resolve_right (fun h => hB v hv w h ha), ha⟩,
      fun ⟨hw, ha⟩ => ⟨Or.inl hw, ha⟩⟩
  have hsym : ∑ v ∈ B, (A.filter (G.Adj v)).card = ∑ u ∈ A, (B.filter (G.Adj u)).card := by
    have hl : ∀ v ∈ B, (A.filter (G.Adj v)).card = ∑ u ∈ A, if G.Adj u v then 1 else 0 := by
      intro v _
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1; ext u; simp [G.adj_comm]
    have hr : ∀ u ∈ A, (B.filter (G.Adj u)).card = ∑ v ∈ B, if G.Adj u v then 1 else 0 := by
      intro u _
      rw [Finset.sum_boole, Nat.cast_id]
    rw [Finset.sum_congr rfl hl, Finset.sum_comm, Finset.sum_congr rfl fun u hu => (hr u hu).symm]
  omega

private lemma exists_small_avg_subset {α : Type*} [DecidableEq α]
    (S : Finset α) (d : α → ℕ) (r : ℕ) (hr : r ≤ S.card) :
    ∃ T : Finset α, T ⊆ S ∧ T.card = r ∧ S.card * (∑ x ∈ T, d x) ≤ r * (∑ x ∈ S, d x) := by
  have hdrop : ∀ k ≤ S.card,
      ∃ T : Finset α, T ⊆ S ∧ T.card = S.card - k ∧
        S.card * (∑ x ∈ T, d x) ≤ (S.card - k) * (∑ x ∈ S, d x) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨S, Subset.rfl, by omega, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨T, hTS, hTcard, hTsum⟩ := ih (by omega)
      have hTne : T.Nonempty := card_pos.mp (by omega)
      obtain ⟨m, hmT, hmax⟩ := Finset.exists_max_image T d hTne
      refine ⟨T.erase m, (erase_subset m T).trans hTS, ?_, ?_⟩
      · rw [card_erase_of_mem hmT]; omega
      · have hsum_split : (∑ x ∈ T.erase m, d x) + d m = ∑ x ∈ T, d x :=
          Finset.sum_erase_add T d hmT
        have hdm : (∑ x ∈ T, d x) ≤ T.card * d m := by
          calc ∑ x ∈ T, d x ≤ ∑ _x ∈ T, d m := Finset.sum_le_sum fun x hx => hmax x hx
            _ = T.card * d m := by simp
        have hstep : T.card * (∑ x ∈ T.erase m, d x) ≤ (T.card - 1) * (∑ x ∈ T, d x) := by
          have h1pos : 1 ≤ T.card := by omega
          zify [h1pos] at hsum_split hdm ⊢
          nlinarith
        have h1 : S.card * (T.card * (∑ x ∈ T.erase m, d x)) ≤
            S.card * ((T.card - 1) * (∑ x ∈ T, d x)) :=
          Nat.mul_le_mul_left S.card hstep
        have h2 : (T.card - 1) * (S.card * (∑ x ∈ T, d x)) ≤
            (T.card - 1) * (T.card * (∑ x ∈ S, d x)) :=
          Nat.mul_le_mul_left (T.card - 1) (hTcard ▸ hTsum)
        have hpos : 0 < T.card := by omega
        have h3 : T.card * (S.card * (∑ x ∈ T.erase m, d x)) ≤
            T.card * ((T.card - 1) * (∑ x ∈ S, d x)) := by nlinarith
        have h4 := Nat.le_of_mul_le_mul_left h3 hpos
        rwa [show T.card - 1 = S.card - (k + 1) by omega] at h4
  obtain ⟨T, hTS, hTcard, hTsum⟩ := hdrop (S.card - r) (Nat.sub_le _ _)
  refine ⟨T, hTS, by omega, ?_⟩
  rwa [show S.card - (S.card - r) = r by omega] at hTsum

private lemma card_induce_empty_of_indep {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) (hS : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) :
    (G.induce (S : Set V)).edgeSet.ncard = 0 := by
  have he : (G.induce (S : Set V)).edgeSet = ∅ := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeSet, Set.mem_empty_iff_false, iff_false]
      exact hS u.1 u.2 v.1 v.2
  rw [he, Set.ncard_empty]

private lemma finish_3b (e r W M a n : ℕ)
    (he : 2 * e ≤ r * (W - M)) (hr : 2 * r ≤ a) (hp : a + 2 * W = n)
    (hM : W < 3 * M) (h5 : 5 * a ≤ 2 * n) : 50 * e ≤ n ^ 2 := by
  have h6 : 6 * (W - M) ≤ 2 * (n - a) := by omega
  have h1 : 1200 * e ≤ 100 * a * (n - a) := by
    calc 1200 * e = 600 * (2 * e) := by ring
      _ ≤ 600 * (r * (W - M)) := Nat.mul_le_mul_left 600 he
      _ = 300 * (2 * r) * (W - M) := by ring
      _ ≤ 300 * a * (W - M) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 300 hr)
      _ = 50 * a * (6 * (W - M)) := by ring
      _ ≤ 50 * a * (2 * (n - a)) := Nat.mul_le_mul_left _ h6
      _ = 100 * a * (n - a) := by ring
  have hq : 50 * a * (n - a) ≤ 12 * n ^ 2 := by
    zify [show a ≤ n by omega] at h5 ⊢
    nlinarith only [h5, show (0 : ℤ) ≤ a by positivity, show (0 : ℤ) ≤ n by positivity]
  have h1200 : 1200 * e ≤ 24 * n ^ 2 := by
    calc 1200 * e ≤ 100 * a * (n - a) := h1
      _ = 2 * (50 * a * (n - a)) := by ring
      _ ≤ 2 * (12 * n ^ 2) := Nat.mul_le_mul_left 2 hq
      _ = 24 * n ^ 2 := by ring
  omega

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R4_H2_R6.H1 := by
  intro V _ _ G _ E I _ _ _ _ bits f hmap hbal
  classical
  set n := Fintype.card V
  set k := n / 2
  let O : Finset V := univ.filter fun v => (f v).isLeft
  let wing : I → Bool → Finset V := fun i b => univ.filter fun v => f v = Sum.inr (i, b)
  let w : I → ℕ := fun i => (wing i false).card
  have hwb : ∀ i b, (wing i b).card = w i := by
    intro i b; cases b
    · rfl
    · exact (hbal i).symm
  let U : (I → Bool) → Finset V := fun x => univ.biUnion fun i => wing i (x i)
  have hwing_disj : ∀ (i j : I) (bi bj : Bool), (i, bi) ≠ (j, bj) →
      Disjoint (wing i bi) (wing j bj) := by
    intro i j bi bj hne
    rw [Finset.disjoint_left]
    intro v hvi hvj
    have h1 := (mem_filter.mp hvi).2
    have h2 := (mem_filter.mp hvj).2
    exact hne (Sum.inr.inj (h1.symm.trans h2))
  have hU_card : ∀ x : I → Bool, (U x).card = ∑ i : I, w i := by
    intro x
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun i _ => hwb i (x i)
    · intro i _ j _ hne
      exact hwing_disj i j (x i) (x j) (fun h => hne (congrArg Prod.fst h))
  set W := ∑ i : I, w i
  have hOU_disj : ∀ x : I → Bool, Disjoint O (U x) := by
    intro x
    rw [Finset.disjoint_left]
    intro v hvO hvU
    obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hvU
    have hl := (mem_filter.mp hvO).2
    have hr := (mem_filter.mp hvi).2
    rw [hr] at hl
    simp at hl
  have hpartition : O.card + 2 * W = n := by
    have hall : (univ : Finset V) = O ∪ U (fun _ => false) ∪ U (fun _ => true) := by
      ext v
      simp only [mem_univ, mem_union, O, U, mem_filter, mem_biUnion, true_iff]
      cases hfv : f v with
      | inl e => left; left; simp
      | inr p =>
        rcases p with ⟨i, b⟩
        cases b
        · left; right; exact ⟨i, trivial, mem_filter.mpr ⟨mem_univ _, hfv⟩⟩
        · right; exact ⟨i, trivial, mem_filter.mpr ⟨mem_univ _, hfv⟩⟩
    have hdisj12 : Disjoint (O ∪ U (fun _ => false)) (U (fun _ => true)) := by
      rw [Finset.disjoint_union_left]
      refine ⟨(hOU_disj _), ?_⟩
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hv1
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hv2
      exact Finset.disjoint_left.mp
        (hwing_disj i j false true (by simp)) hi hj
    have hc := congrArg Finset.card hall
    rw [card_univ, Finset.card_union_of_disjoint hdisj12,
      Finset.card_union_of_disjoint (hOU_disj _), hU_card, hU_card] at hc
    omega
  set a := O.card
  have hO_indep : ∀ u ∈ O, ∀ v ∈ O, ¬ G.Adj u v := by
    intro u hu v hv hadj
    have h := hmap u v hadj
    cases hfu : f u with
    | inl eu =>
      cases hfv : f v with
      | inl ev => rw [hfu, hfv] at h; simp at h
      | inr pv => have := (mem_filter.mp hv).2; rw [hfv] at this; simp at this
    | inr pu => have := (mem_filter.mp hu).2; rw [hfu] at this; simp at this
  have hU_indep : ∀ (x : I → Bool) u, u ∈ U x → ∀ v, v ∈ U x → ¬ G.Adj u v := by
    intro x u hu v hv hadj
    obtain ⟨i, _, hui⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨j, _, hvj⟩ := Finset.mem_biUnion.mp hv
    have h := hmap u v hadj
    rw [(mem_filter.mp hui).2, (mem_filter.mp hvj).2] at h
    simp only [decide_eq_true_eq] at h
    exact h.2 (by rw [h.1])
  have hcross_pair : ∀ (S : Finset V), S ⊆ O → ∀ i : I,
      (∑ u ∈ S, ((wing i false).filter (G.Adj u)).card) +
      (∑ u ∈ S, ((wing i true).filter (G.Adj u)).card) ≤ S.card * w i := by
    intro S hSO i
    rw [← Finset.sum_add_distrib]
    calc ∑ u ∈ S, (((wing i false).filter (G.Adj u)).card +
            ((wing i true).filter (G.Adj u)).card)
        ≤ ∑ _u ∈ S, w i := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hl := (mem_filter.mp (hSO hu)).2
          cases hfu : f u with
          | inr _ => rw [hfu] at hl; simp at hl
          | inl e =>
            cases hb : bits e i
            · have h0 : ((wing i true).filter (G.Adj u)).card = 0 := by
                rw [card_eq_zero, filter_eq_empty_iff]
                intro v hv hadj
                have h := hmap u v hadj
                rw [hfu, (mem_filter.mp hv).2] at h
                simp [hb] at h
              rw [h0, add_zero]
              exact card_filter_le _ _
            · have h0 : ((wing i false).filter (G.Adj u)).card = 0 := by
                rw [card_eq_zero, filter_eq_empty_iff]
                intro v hv hadj
                have h := hmap u v hadj
                rw [hfu, (mem_filter.mp hv).2] at h
                simp [hb] at h
              rw [h0, zero_add]
              exact (card_filter_le _ _).trans_eq (hwb i true)
      _ = S.card * w i := by simp
  have hsum_U : ∀ (S : Finset V) (x : I → Bool),
      ∑ u ∈ S, ((U x).filter (G.Adj u)).card =
        ∑ i : I, ∑ u ∈ S, ((wing i (x i)).filter (G.Adj u)).card := by
    intro S x
    have h1 : ∀ u ∈ S, ((U x).filter (G.Adj u)).card =
        ∑ i : I, ((wing i (x i)).filter (G.Adj u)).card := by
      intro u _
      have heq : (U x).filter (G.Adj u) =
          univ.biUnion fun i => (wing i (x i)).filter (G.Adj u) := by
        ext v; simp [U]
      rw [heq, Finset.card_biUnion]
      intro i _ j _ hne
      exact (hwing_disj i j (x i) (x j) (fun h => hne (congrArg Prod.fst h))).mono
        (filter_subset _ _) (filter_subset _ _)
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have hdeg_swap : ∀ (A B : Finset V),
      ∑ u ∈ A, (B.filter (G.Adj u)).card = ∑ v ∈ B, (A.filter (G.Adj v)).card := by
    intro A B
    have hl : ∀ u ∈ A, (B.filter (G.Adj u)).card = ∑ v ∈ B, if G.Adj u v then 1 else 0 := by
      intro u _; rw [Finset.sum_boole, Nat.cast_id]
    have hr : ∀ v ∈ B, (A.filter (G.Adj v)).card = ∑ u ∈ A, if G.Adj u v then 1 else 0 := by
      intro v _; rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext u; simp [G.adj_comm]
    rw [Finset.sum_congr rfl hl, Finset.sum_comm, Finset.sum_congr rfl fun v hv => (hr v hv).symm]
  -- Case 1: k ≤ a
  by_cases hka : k ≤ a
  · obtain ⟨T, hTO, hTcard⟩ := Finset.exists_subset_card_eq hka
    refine ⟨T, hTcard, ?_⟩
    rw [card_induce_empty_of_indep G T (fun u hu v hv => hO_indep u (hTO hu) v (hTO hv))]
    simp
  -- Case 2: a < k and 2 * n ≤ 5 * a
  by_cases hbig_a : 2 * n ≤ 5 * a
  · let x : I → Bool := fun i =>
      if (∑ u ∈ O, ((wing i false).filter (G.Adj u)).card) ≤
         (∑ u ∈ O, ((wing i true).filter (G.Adj u)).card) then false else true
    have hxi : ∀ i : I,
        2 * (∑ u ∈ O, ((wing i (x i)).filter (G.Adj u)).card) ≤ a * w i := by
      intro i
      have hp : (∑ u ∈ O, ((wing i false).filter (G.Adj u)).card) +
          (∑ u ∈ O, ((wing i true).filter (G.Adj u)).card) ≤ a * w i :=
        hcross_pair O Subset.rfl i
      dsimp only [x]
      split_ifs <;> omega
    have htot : 2 * (∑ v ∈ U x, (O.filter (G.Adj v)).card) ≤ a * W := by
      rw [← hdeg_swap O (U x), hsum_U O x, Finset.mul_sum]
      calc ∑ i : I, 2 * ∑ u ∈ O, ((wing i (x i)).filter (G.Adj u)).card
          ≤ ∑ i : I, a * w i := Finset.sum_le_sum fun i _ => hxi i
        _ = a * W := by rw [← Finset.mul_sum]
    have hr : k - a ≤ (U x).card := by rw [hU_card]; omega
    obtain ⟨U', hU'sub, hU'card, hU'sum⟩ :=
      exists_small_avg_subset (U x) (fun v => (O.filter (G.Adj v)).card) (k - a) hr
    have hWpos : 0 < W := by omega
    have hWsum : 2 * (∑ v ∈ U', (O.filter (G.Adj v)).card) ≤ (k - a) * a := by
      rw [hU_card] at hU'sum
      have h1 : W * (2 * ∑ v ∈ U', (O.filter (G.Adj v)).card) ≤ W * ((k - a) * a) := by
        nlinarith
      exact Nat.le_of_mul_le_mul_left h1 hWpos
    refine ⟨O ∪ U', ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint ((hOU_disj x).mono_right hU'sub), hU'card]; omega
    · rw [card_cross_eq G O U' ((hOU_disj x).mono_right hU'sub) hO_indep
        (fun u hu v hv => hU_indep x u (hU'sub hu) v (hU'sub hv)), hdeg_swap O U']
      have hquad : 25 * a * (n - 2 * a) ≤ 2 * n ^ 2 := by
        zify [show 2 * a ≤ n by omega]
        nlinarith
      have hk2 : 2 * k ≤ n := by omega
      zify [show a ≤ k by omega, show 2 * a ≤ n by omega] at hWsum hquad hk2 ⊢
      nlinarith
  -- Case 3: a < k and 5 * a < 2 * n
  by_cases hkW : k ≤ W
  · obtain ⟨T, hTU, hTcard⟩ := Finset.exists_subset_card_eq (s := U (fun _ => false)) (n := k)
      (by rwa [hU_card])
    refine ⟨T, hTcard, ?_⟩
    rw [card_induce_empty_of_indep G T (fun u hu v hv =>
      hU_indep _ u (hTU hu) v (hTU hv))]
    simp
  have hIne : (univ : Finset I).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : W = 0 := by simp [W, hemp]
    omega
  obtain ⟨m, _, hmax⟩ := Finset.exists_max_image (univ : Finset I) w hIne
  set M := w m
  set r := k - W
  have hr2 : 2 * r ≤ a := by omega
  -- Subcase 3a: 3 * M ≤ W (pure I × Bool)
  by_cases hMsmall : 3 * M ≤ W
  · obtain ⟨B', hB'sub, hB'card⟩ := Finset.exists_subset_card_eq (s := U (fun _ => true)) (n := r)
      (by rw [hU_card]; omega)
    have hdisjAB : Disjoint (U (fun _ => false)) B' := by
      refine Disjoint.mono_right hB'sub ?_
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hv1
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hv2
      exact Finset.disjoint_left.mp (hwing_disj i j false true (by simp)) hi hj
    have he_le : ∑ u ∈ B', ((U (fun _ => false)).filter (G.Adj u)).card ≤ r * M := by
      calc ∑ u ∈ B', ((U (fun _ => false)).filter (G.Adj u)).card
          ≤ ∑ _u ∈ B', M := by
            refine Finset.sum_le_sum fun u hu => ?_
            obtain ⟨i, _, hui⟩ := Finset.mem_biUnion.mp (hB'sub hu)
            have hsub : (U (fun _ => false)).filter (G.Adj u) ⊆ wing i false := by
              intro v hv
              obtain ⟨hvU, hadj⟩ := mem_filter.mp hv
              obtain ⟨j, _, hvj⟩ := Finset.mem_biUnion.mp hvU
              have h := hmap v u hadj.symm
              rw [(mem_filter.mp hvj).2, (mem_filter.mp hui).2] at h
              simp only [decide_eq_true_eq] at h
              exact mem_filter.mpr ⟨mem_univ _, by rw [← h.1]; exact (mem_filter.mp hvj).2⟩
            exact (card_le_card hsub).trans (hmax i (mem_univ i))
        _ = r * M := by simp [hB'card]
    refine ⟨U (fun _ => false) ∪ B', ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisjAB, hU_card, hB'card]; omega
    · rw [card_cross_eq G (U (fun _ => false)) B' hdisjAB
        (fun u hu v hv => hU_indep _ u hu v hv)
        (fun u hu v hv => hU_indep _ u (hB'sub hu) v (hB'sub hv)), hdeg_swap]
      have hquad : 50 * a * (n - a) ≤ 12 * n ^ 2 := by
        zify [show a ≤ n by omega]
        nlinarith
      zify [show a ≤ n by omega] at hquad hpartition hr2 hMsmall he_le ⊢
      nlinarith
  -- Subcase 3b: W < 3 * M (split O by bits _ m)
  let Obit : Bool → Finset V := fun b => O.filter fun v =>
    match f v with
    | .inl e => bits e m = b
    | .inr _ => false
  have hOsplit : (Obit false).card + (Obit true).card = a := by
    have hun : Obit false ∪ Obit true = O := by
      ext v
      simp only [mem_union, Obit, mem_filter]
      constructor
      · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
      · intro hv
        have hl := (mem_filter.mp hv).2
        cases hfv : f v with
        | inr _ => rw [hfv] at hl; simp at hl
        | inl e =>
          cases hb : bits e m
          · left; exact ⟨hv, by simp [hb]⟩
          · right; exact ⟨hv, by simp [hb]⟩
    have hdisj : Disjoint (Obit false) (Obit true) := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      have hb1 := (mem_filter.mp h1).2
      have hb2 := (mem_filter.mp h2).2
      cases hfv : f v with
      | inr _ => simp [hfv] at hb1
      | inl e => simp [hfv] at hb1 hb2; rw [hb1] at hb2; simp at hb2
    rw [← Finset.card_union_of_disjoint hdisj, hun]
  obtain ⟨b, hb_big⟩ : ∃ b : Bool, a ≤ 2 * (Obit b).card := by
    by_cases h : (Obit false).card ≤ (Obit true).card
    · exact ⟨true, by omega⟩
    · exact ⟨false, by omega⟩
  have hOb_sub : Obit b ⊆ O := filter_subset _ _
  let x : I → Bool := fun i =>
    if i = m then !b
    else if (∑ u ∈ Obit b, ((wing i false).filter (G.Adj u)).card) ≤
            (∑ u ∈ Obit b, ((wing i true).filter (G.Adj u)).card) then false else true
  have hxm_zero : ∑ u ∈ Obit b, ((wing m (x m)).filter (G.Adj u)).card = 0 := by
    refine Finset.sum_eq_zero fun u hu => ?_
    rw [card_eq_zero, filter_eq_empty_iff]
    intro v hv hadj
    have hbit := (mem_filter.mp hu).2
    cases hfv : f u with
    | inr _ => simp [hfv] at hbit
    | inl e =>
      simp [hfv] at hbit
      have h := hmap u v hadj
      rw [hfv, (mem_filter.mp hv).2] at h
      simp [x, hbit] at h
  have hxi : ∀ i : I, i ≠ m →
      2 * (∑ u ∈ Obit b, ((wing i (x i)).filter (G.Adj u)).card) ≤ (Obit b).card * w i := by
    intro i hi
    have hp := hcross_pair (Obit b) hOb_sub i
    dsimp only [x]
    rw [if_neg hi]
    split_ifs <;> omega
  have htot : 2 * (∑ u ∈ Obit b, ((U x).filter (G.Adj u)).card) ≤ (Obit b).card * (W - M) := by
    rw [hsum_U (Obit b) x, Finset.mul_sum, ← Finset.add_sum_erase _ _ (mem_univ m),
      hxm_zero, mul_zero, zero_add]
    calc ∑ i ∈ univ.erase m, 2 * ∑ u ∈ Obit b, ((wing i (x i)).filter (G.Adj u)).card
        ≤ ∑ i ∈ univ.erase m, (Obit b).card * w i :=
          Finset.sum_le_sum fun i hi => hxi i (Finset.ne_of_mem_erase hi)
      _ = (Obit b).card * ∑ i ∈ univ.erase m, w i := by rw [← Finset.mul_sum]
      _ = (Obit b).card * (W - M) := by
          congr 1
          have := Finset.add_sum_erase (univ : Finset I) w (mem_univ m)
          omega
  have hr_Ob : r ≤ (Obit b).card := by omega
  obtain ⟨O', hO'sub, hO'card, hO'sum⟩ :=
    exists_small_avg_subset (Obit b) (fun u => ((U x).filter (G.Adj u)).card) r hr_Ob
  have hOb_pos : 0 < (Obit b).card := by omega
  have hO'_bound : 2 * (∑ u ∈ O', ((U x).filter (G.Adj u)).card) ≤ r * (W - M) := by
    have h1 : (Obit b).card * (2 * ∑ u ∈ O', ((U x).filter (G.Adj u)).card) ≤
        (Obit b).card * (r * (W - M)) := by nlinarith
    exact Nat.le_of_mul_le_mul_left h1 hOb_pos
  have hO'_O : O' ⊆ O := hO'sub.trans hOb_sub
  refine ⟨O' ∪ U x, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint ((hOU_disj x).mono_left hO'_O), hO'card, hU_card]; omega
  · rw [card_cross_eq G O' (U x) ((hOU_disj x).mono_left hO'_O)
      (fun u hu v hv => hO_indep u (hO'_O hu) v (hO'_O hv))
      (fun u hu v hv => hU_indep x u hu v hv)]
    exact finish_3b _ r W M a n hO'_bound hr2 hpartition (by omega) (by omega)
