import OMAReductions.R_rational_matrix_zero_word_polynomial_R1_H1_R1

/-!
Proof of `OMA.R_rational_matrix_zero_word_polynomial_R1_H1_R1.H1`:
Every row-monomial matrix acts as a partial function on `Fin d` with no cancellation in products.
Mortality produces a generator `a₀` with an all-zero row `i₀`. Repeatedly taking a shortest path
(length `≤ d - 1`) from any surviving column index `y` to `i₀` and appending `a₀` strictly shrinks
the set of surviving column indices, yielding a zero word of length at most `d ^ 2` (`c = 1, e = 2`).
-/

theorem OMA.solution : OMA.R_rational_matrix_zero_word_polynomial_R1_H1_R1.H1 := by
  classical
  refine ⟨1, 2, ?_⟩
  intro d m A hd _ _ hirr hrm hmort
  have hmul_eq : ∀ {P Q : OMA.S_rational_matrix_zero_word_polynomial.M d} (i j : Fin d),
      OMA.S_rational_matrix_zero_word_polynomial.mul P Q i j = ∑ k : Fin d, P i k * Q k j := by
    intro P Q i j
    simp only [OMA.S_rational_matrix_zero_word_polynomial.mul]
    have hfold : ∀ (n : ℕ) (f : Fin n → ℚ) (acc : ℚ),
        Fin.foldl n (fun s k => s + f k) acc = acc + ∑ k : Fin n, f k := by
      intro n
      induction n with
      | zero => intro f acc; simp
      | succ n ih =>
        intro f acc
        rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc, ih]
        ring
    rw [hfold, zero_add]
  have hword_nil : OMA.S_rational_matrix_zero_word_polynomial.word A [] =
      OMA.S_rational_matrix_zero_word_polynomial.one d := rfl
  have hword_append : ∀ (u v : List (Fin m)),
      OMA.S_rational_matrix_zero_word_polynomial.word A (u ++ v) =
        v.foldl (fun P a => OMA.S_rational_matrix_zero_word_polynomial.mul P (A a))
          (OMA.S_rational_matrix_zero_word_polynomial.word A u) := by
    intro u v
    simp [OMA.S_rational_matrix_zero_word_polynomial.word, List.foldl_append]
  have hmul_one_left : ∀ (P : OMA.S_rational_matrix_zero_word_polynomial.M d),
      OMA.S_rational_matrix_zero_word_polynomial.mul (OMA.S_rational_matrix_zero_word_polynomial.one d) P = P := by
    intro P; funext i j; rw [hmul_eq]; simp [OMA.S_rational_matrix_zero_word_polynomial.one]
  have hmul_assoc : ∀ (P Q R : OMA.S_rational_matrix_zero_word_polynomial.M d),
      OMA.S_rational_matrix_zero_word_polynomial.mul (OMA.S_rational_matrix_zero_word_polynomial.mul P Q) R =
      OMA.S_rational_matrix_zero_word_polynomial.mul P (OMA.S_rational_matrix_zero_word_polynomial.mul Q R) := by
    intro P Q R; funext i j
    simp only [hmul_eq, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have hfold_mul : ∀ (P : OMA.S_rational_matrix_zero_word_polynomial.M d) (v : List (Fin m)),
      v.foldl (fun Q a => OMA.S_rational_matrix_zero_word_polynomial.mul Q (A a)) P =
      OMA.S_rational_matrix_zero_word_polynomial.mul P (OMA.S_rational_matrix_zero_word_polynomial.word A v) := by
    intro P v
    induction v generalizing P with
    | nil =>
      simp only [List.foldl_nil, hword_nil]
      funext i j; rw [hmul_eq]; simp [OMA.S_rational_matrix_zero_word_polynomial.one]
    | cons a vs ih =>
      simp only [List.foldl_cons, OMA.S_rational_matrix_zero_word_polynomial.word]
      rw [ih (OMA.S_rational_matrix_zero_word_polynomial.mul P (A a)),
          ih (OMA.S_rational_matrix_zero_word_polynomial.mul (OMA.S_rational_matrix_zero_word_polynomial.one d) (A a)),
          hmul_one_left, hmul_assoc]
  have hword_mul : ∀ (u v : List (Fin m)),
      OMA.S_rational_matrix_zero_word_polynomial.word A (u ++ v) =
      OMA.S_rational_matrix_zero_word_polynomial.mul
        (OMA.S_rational_matrix_zero_word_polynomial.word A u)
        (OMA.S_rational_matrix_zero_word_polynomial.word A v) := by
    intro u v; rw [hword_append, hfold_mul]
  let RowMon (P : OMA.S_rational_matrix_zero_word_polynomial.M d) : Prop :=
    ∀ i j₁ j₂, P i j₁ ≠ 0 → P i j₂ ≠ 0 → j₁ = j₂
  have hmul_row : ∀ {P Q : OMA.S_rational_matrix_zero_word_polynomial.M d} (i k : Fin d),
      RowMon P → P i k ≠ 0 → ∀ j, OMA.S_rational_matrix_zero_word_polynomial.mul P Q i j = P i k * Q k j := by
    intro P Q i k hP hk j
    rw [hmul_eq]
    refine Finset.sum_eq_single k (fun t _ ht => ?_) (fun h => (h (Finset.mem_univ k)).elim)
    by_cases hpt : P i t = 0
    · simp [hpt]
    · exact (ht (hP i t k hpt hk)).elim
  have hmul_rm : ∀ {P Q : OMA.S_rational_matrix_zero_word_polynomial.M d},
      RowMon P → RowMon Q → RowMon (OMA.S_rational_matrix_zero_word_polynomial.mul P Q) := by
    intro P Q hP hQ i j₁ j₂ h1 h2
    rw [hmul_eq] at h1 h2
    obtain ⟨k₁, _, hk₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    obtain ⟨k₂, _, hk₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
    have hpk₁ : P i k₁ ≠ 0 := left_ne_zero_of_mul hk₁
    have hpk₂ : P i k₂ ≠ 0 := left_ne_zero_of_mul hk₂
    have heq : k₁ = k₂ := hP i k₁ k₂ hpk₁ hpk₂
    subst heq
    exact hQ k₁ j₁ j₂ (right_ne_zero_of_mul hk₁) (right_ne_zero_of_mul hk₂)
  have hword_rm : ∀ w : List (Fin m), RowMon (OMA.S_rational_matrix_zero_word_polynomial.word A w) := by
    intro w
    induction w with
    | nil =>
      intro i j₁ j₂ h1 h2
      simp only [hword_nil, OMA.S_rational_matrix_zero_word_polynomial.one, ne_eq, ite_eq_right_iff,
        one_ne_zero, imp_false, not_not] at h1 h2
      exact h1.symm.trans h2
    | cons a ws ih =>
      have : [a] ++ ws = a :: ws := rfl
      rw [← this, hword_mul]
      refine hmul_rm ?_ ih
      have hsingle : OMA.S_rational_matrix_zero_word_polynomial.word A [a] = A a := by
        simp [OMA.S_rational_matrix_zero_word_polynomial.word, hmul_one_left]
      rw [hsingle]
      exact hrm a
  have hword_single : ∀ a : Fin m, OMA.S_rational_matrix_zero_word_polynomial.word A [a] = A a := by
    intro a; simp [OMA.S_rational_matrix_zero_word_polynomial.word, hmul_one_left]
  -- Existence of a generator with an all-zero row
  have hdead : ∃ (a₀ : Fin m) (i₀ : Fin d), ∀ j : Fin d, A a₀ i₀ j = 0 := by
    by_contra hno
    push Not at hno
    have halive : ∀ w : List (Fin m), ∀ i : Fin d,
        ∃ j : Fin d, OMA.S_rational_matrix_zero_word_polynomial.word A w i j ≠ 0 := by
      intro w
      induction w using List.reverseRecOn with
      | nil =>
        intro i; exact ⟨i, by simp [hword_nil, OMA.S_rational_matrix_zero_word_polynomial.one]⟩
      | append_singleton ws a ih =>
        intro i
        obtain ⟨k, hk⟩ := ih i
        obtain ⟨j, hj⟩ := hno a k
        refine ⟨j, ?_⟩
        rw [hword_mul, hword_single, hmul_row i k (hword_rm ws) hk j]
        exact mul_ne_zero hk hj
    obtain ⟨w₀, hw₀⟩ := hmort
    obtain ⟨j, hj⟩ := halive w₀ ⟨0, by omega⟩
    exact hj (hw₀ ⟨0, by omega⟩ j)
  obtain ⟨a₀, i₀, hzero_row⟩ := hdead
  -- Reachability gives a nonzero entry along a word
  have hreach_word : ∀ i j : Fin d, ∃ p : List (Fin m),
      OMA.S_rational_matrix_zero_word_polynomial.word A p i j ≠ 0 := by
    intro i j
    induction hirr i j with
    | refl => exact ⟨[], by simp [hword_nil, OMA.S_rational_matrix_zero_word_polynomial.one]⟩
    | tail _ hstep ih =>
      obtain ⟨p, hp⟩ := ih
      obtain ⟨a, ha⟩ := hstep
      refine ⟨p ++ [a], ?_⟩
      rw [hword_mul, hword_single, hmul_row i _ (hword_rm p) hp _]
      exact mul_ne_zero hp ha
  -- Short path lemma: length ≤ d - 1 by cycle removal
  have hshort_path : ∀ i j : Fin d, ∃ p : List (Fin m), p.length ≤ d - 1 ∧
      OMA.S_rational_matrix_zero_word_polynomial.word A p i j ≠ 0 := by
    intro i j
    have hex : ∃ n : ℕ, ∃ p : List (Fin m), p.length = n ∧
        OMA.S_rational_matrix_zero_word_polynomial.word A p i j ≠ 0 := by
      obtain ⟨p, hp⟩ := hreach_word i j
      exact ⟨p.length, p, rfl, hp⟩
    let n := Nat.find hex
    obtain ⟨p, hplen, hpne⟩ := Nat.find_spec hex
    refine ⟨p, ?_, hpne⟩
    by_contra hgt
    have hcard : Fintype.card (Fin d) < Fintype.card (Fin (p.length + 1)) := by
      simp only [Fintype.card_fin]; omega
    have hnode : ∀ t : Fin (p.length + 1), ∃ v : Fin d,
        OMA.S_rational_matrix_zero_word_polynomial.word A (p.take t.1) i v ≠ 0 := by
      intro t
      have hsplit : p = p.take t.1 ++ p.drop t.1 := (List.take_append_drop t.1 p).symm
      have hp' := hpne
      rw [hsplit, hword_mul, hmul_eq] at hp'
      obtain ⟨v, _, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp'
      exact ⟨v, left_ne_zero_of_mul hv⟩
    let φ : Fin (p.length + 1) → Fin d := fun t => Classical.choose (hnode t)
    have hφ : ∀ t : Fin (p.length + 1),
        OMA.S_rational_matrix_zero_word_polynomial.word A (p.take t.1) i (φ t) ≠ 0 :=
      fun t => Classical.choose_spec (hnode t)
    obtain ⟨t₁, t₂, htne, hφeq⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hcard
    have hlt_pair : ∃ s t : Fin (p.length + 1), s.1 < t.1 ∧ φ s = φ t := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne htne) with hlt | hgt'
      · exact ⟨t₁, t₂, hlt, hφeq⟩
      · exact ⟨t₂, t₁, hgt', hφeq.symm⟩
    obtain ⟨s, t, hst, hst_eq⟩ := hlt_pair
    let p' := p.take s.1 ++ p.drop t.1
    have hdrop_ne : OMA.S_rational_matrix_zero_word_polynomial.word A (p.drop t.1) (φ t) j ≠ 0 := by
      have hp' := hpne
      rw [(List.take_append_drop t.1 p).symm, hword_mul,
          hmul_row i (φ t) (hword_rm (p.take t.1)) (hφ t) j] at hp'
      exact right_ne_zero_of_mul hp'
    have hp'_ne : OMA.S_rational_matrix_zero_word_polynomial.word A p' i j ≠ 0 := by
      show OMA.S_rational_matrix_zero_word_polynomial.word A (p.take s.1 ++ p.drop t.1) i j ≠ 0
      rw [hword_mul, hmul_row i (φ s) (hword_rm (p.take s.1)) (hφ s) j, hst_eq]
      exact mul_ne_zero (by rw [← hst_eq]; exact hφ s) hdrop_ne
    have hp'_len : p'.length < n := by
      simp only [p', List.length_append, List.length_take, List.length_drop]
      omega
    exact Nat.find_min hex hp'_len ⟨p', rfl, hp'_ne⟩
  -- Iteratively shrink the set of surviving column indices
  let surv (w : List (Fin m)) : Finset (Fin d) :=
    Finset.univ.filter (fun j : Fin d => ∃ i : Fin d, OMA.S_rational_matrix_zero_word_polynomial.word A w i j ≠ 0)
  have hshrink : ∀ (k : ℕ) (w : List (Fin m)), (surv w).card ≤ k →
      ∃ v : List (Fin m), v.length ≤ k * d ∧
        OMA.S_rational_matrix_zero_word_polynomial.IsZero
          (OMA.S_rational_matrix_zero_word_polynomial.word A (w ++ v)) := by
    intro k
    induction k with
    | zero =>
      intro w hcard
      refine ⟨[], by simp, fun i j => ?_⟩
      simp only [List.append_nil]
      by_contra hne
      have hmem : j ∈ surv w := Finset.mem_filter.mpr ⟨Finset.mem_univ j, i, hne⟩
      have hpos : 0 < (surv w).card := Finset.card_pos.mpr ⟨j, hmem⟩
      omega
    | succ k ih =>
      intro w hcard
      by_cases hempty : (surv w).card = 0
      · obtain ⟨v, hvlen, hvz⟩ := ih w (by omega)
        exact ⟨v, by rw [Nat.succ_mul]; omega, hvz⟩
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (surv w).card)
      obtain ⟨p, hplen, hpne⟩ := hshort_path y i₀
      let u := p ++ [a₀]
      have hkill_y : ∀ j : Fin d, OMA.S_rational_matrix_zero_word_polynomial.word A u y j = 0 := by
        intro j
        rw [show u = p ++ [a₀] from rfl, hword_mul, hword_single,
            hmul_row y i₀ (hword_rm p) hpne j, hzero_row j, mul_zero]
      let S := (surv w).filter (fun t : Fin d => ∃ j : Fin d, OMA.S_rational_matrix_zero_word_polynomial.word A u t j ≠ 0)
      have hS_lt : S.card < (surv w).card := by
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
        intro heq
        have hmem : y ∈ S := heq ▸ hy
        obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hmem).2
        exact hj (hkill_y j)
      let g : Fin d → Fin d := fun t =>
        if h : ∃ j : Fin d, OMA.S_rational_matrix_zero_word_polynomial.word A u t j ≠ 0 then
          Classical.choose h
        else t
      have hsub : surv (w ++ u) ⊆ S.image g := by
        intro j hj
        obtain ⟨_, i, hij⟩ := Finset.mem_filter.mp hj
        rw [hword_mul, hmul_eq] at hij
        obtain ⟨t, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
        have hwt : OMA.S_rational_matrix_zero_word_polynomial.word A w i t ≠ 0 := left_ne_zero_of_mul ht
        have hut : OMA.S_rational_matrix_zero_word_polynomial.word A u t j ≠ 0 := right_ne_zero_of_mul ht
        have htS : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ t, i, hwt⟩, j, hut⟩
        have hgt : g t = j := by
          have hex : ∃ j' : Fin d, OMA.S_rational_matrix_zero_word_polynomial.word A u t j' ≠ 0 := ⟨j, hut⟩
          simp only [g, dif_pos hex]
          exact hword_rm u t _ j (Classical.choose_spec hex) hut
        exact Finset.mem_image.mpr ⟨t, htS, hgt⟩
      have hnext_card : (surv (w ++ u)).card ≤ k := by
        have h1 : (surv (w ++ u)).card ≤ (S.image g).card := Finset.card_le_card hsub
        have h2 : (S.image g).card ≤ S.card := Finset.card_image_le
        omega
      obtain ⟨v, hvlen, hvz⟩ := ih (w ++ u) hnext_card
      refine ⟨u ++ v, ?_, ?_⟩
      · simp only [u, List.length_append, List.length_singleton]
        calc p.length + 1 + v.length ≤ d + k * d := by omega
          _ = (k + 1) * d := by ring
      · rwa [← List.append_assoc]
  obtain ⟨v, hvlen, hvz⟩ := hshrink d [] (by
    calc (surv []).card ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = d := Fintype.card_fin d)
  refine ⟨v, ?_, by simpa using hvz⟩
  simpa [pow_two] using hvlen
