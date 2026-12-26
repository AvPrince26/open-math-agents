import OMAReductions.R_rational_matrix_zero_word_polynomial_R1_H1_R1

open OMA.S_rational_matrix_zero_word_polynomial
open scoped BigOperators

section Helpers

private lemma foldl_add_eq_sum :
    ∀ {d : ℕ} (f : Fin d → ℚ) (acc : ℚ),
      Fin.foldl d (fun s k => s + f k) acc = acc + ∑ k : Fin d, f k
  | 0, _, acc => by simp
  | d + 1, f, acc => by
    rw [Fin.foldl_succ, foldl_add_eq_sum (fun k => f k.succ) (acc + f 0), Fin.sum_univ_succ]
    ring

private lemma mul_eq_sum {d : ℕ} (P Q : M d) (i j : Fin d) :
    mul P Q i j = ∑ k : Fin d, P i k * Q k j := by
  unfold mul
  rw [foldl_add_eq_sum, zero_add]

private lemma mul_one_left {d : ℕ} (P : M d) : mul (one d) P = P := by
  funext i j
  rw [mul_eq_sum]
  simp [one]

private lemma mul_one_right {d : ℕ} (P : M d) : mul P (one d) = P := by
  funext i j
  rw [mul_eq_sum]
  simp [one]

private lemma mul_assoc' {d : ℕ} (P Q R : M d) : mul (mul P Q) R = mul P (mul Q R) := by
  funext i j
  simp only [mul_eq_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

private lemma word_nil {d m : ℕ} (A : Fin m → M d) : word A [] = one d := rfl

private lemma word_singleton {d m : ℕ} (A : Fin m → M d) (a : Fin m) : word A [a] = A a := by
  simp [word, mul_one_left]

private lemma word_append_aux {d m : ℕ} (A : Fin m → M d) (v : List (Fin m)) :
    ∀ (P : M d), v.foldl (fun Q a => mul Q (A a)) P = mul P (word A v) := by
  induction v with
  | nil =>
    intro P
    simp [word, mul_one_right]
  | cons a t ih =>
    intro P
    simp only [List.foldl_cons, word]
    rw [ih (mul P (A a)), ih (mul (one d) (A a)), mul_one_left, mul_assoc']

private lemma word_append {d m : ℕ} (A : Fin m → M d) (u v : List (Fin m)) :
    word A (u ++ v) = mul (word A u) (word A v) := by
  simp only [word, List.foldl_append]
  exact word_append_aux A v (u.foldl (fun P a => mul P (A a)) (one d))

private lemma mmul_nonneg {d : ℕ} {P Q : M d}
    (hP : ∀ i j, 0 ≤ P i j) (hQ : ∀ i j, 0 ≤ Q i j) :
    ∀ i j, 0 ≤ mul P Q i j := by
  intro i j
  rw [mul_eq_sum]
  exact Finset.sum_nonneg fun k _ => _root_.mul_nonneg (hP i k) (hQ k j)

private lemma mmul_ne_zero_iff {d : ℕ} {P Q : M d}
    (hP : ∀ i j, 0 ≤ P i j) (hQ : ∀ i j, 0 ≤ Q i j) (i j : Fin d) :
    mul P Q i j ≠ 0 ↔ ∃ k : Fin d, P i k ≠ 0 ∧ Q k j ≠ 0 := by
  rw [mul_eq_sum]
  constructor
  · intro hne
    by_contra h
    push Not at h
    apply hne
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h1 : P i k = 0
    · simp [h1]
    · simp [h k h1]
  · rintro ⟨k, hPk, hQk⟩ hsum
    have hpos : 0 < P i k * Q k j :=
      mul_pos (lt_of_le_of_ne (hP i k) (Ne.symm hPk)) (lt_of_le_of_ne (hQ k j) (Ne.symm hQk))
    have hle : P i k * Q k j ≤ ∑ l : Fin d, P i l * Q l j :=
      Finset.single_le_sum (fun l _ => _root_.mul_nonneg (hP i l) (hQ l j)) (Finset.mem_univ k)
    linarith

private lemma mul_row_mono {d : ℕ} {P Q : M d}
    (hP : ∀ i j, 0 ≤ P i j) (hQ : ∀ i j, 0 ≤ Q i j)
    (hPm : ∀ i j₁ j₂, P i j₁ ≠ 0 → P i j₂ ≠ 0 → j₁ = j₂)
    (hQm : ∀ i j₁ j₂, Q i j₁ ≠ 0 → Q i j₂ ≠ 0 → j₁ = j₂) :
    ∀ i j₁ j₂, mul P Q i j₁ ≠ 0 → mul P Q i j₂ ≠ 0 → j₁ = j₂ := by
  intro i j₁ j₂ h1 h2
  obtain ⟨k₁, hPk₁, hQk₁⟩ := (mmul_ne_zero_iff hP hQ i j₁).mp h1
  obtain ⟨k₂, hPk₂, hQk₂⟩ := (mmul_ne_zero_iff hP hQ i j₂).mp h2
  have hk : k₁ = k₂ := hPm i k₁ k₂ hPk₁ hPk₂
  subst hk
  exact hQm k₁ j₁ j₂ hQk₁ hQk₂

private lemma word_nonneg {d m : ℕ} (A : Fin m → M d) (hnn : ∀ a i j, 0 ≤ A a i j) :
    ∀ w i j, 0 ≤ word A w i j := by
  intro w
  induction w using List.reverseRecOn with
  | nil =>
    intro i j
    simp only [word_nil, one]
    split_ifs <;> norm_num
  | append_singleton u a ih =>
    rw [word_append, word_singleton]
    exact mmul_nonneg ih (hnn a)

private lemma word_row_mono {d m : ℕ} (A : Fin m → M d)
    (hnn : ∀ a i j, 0 ≤ A a i j)
    (hrm : ∀ a i j₁ j₂, A a i j₁ ≠ 0 → A a i j₂ ≠ 0 → j₁ = j₂) :
    ∀ w i j₁ j₂, word A w i j₁ ≠ 0 → word A w i j₂ ≠ 0 → j₁ = j₂ := by
  intro w
  induction w using List.reverseRecOn with
  | nil =>
    intro i j₁ j₂ h1 h2
    simp only [word_nil, one, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, Decidable.not_not]
      at h1 h2
    exact h1.symm.trans h2
  | append_singleton u a ih =>
    rw [word_append, word_singleton]
    exact mul_row_mono (word_nonneg A hnn u) (hnn a) ih (hrm a)

private lemma exists_dead_row {d m : ℕ} (A : Fin m → M d) (hd : 0 < d)
    (hnn : ∀ a i j, 0 ≤ A a i j) (hmort : ∃ w, IsZero (word A w)) :
    ∃ (i₀ : Fin d) (a₀ : Fin m), ∀ j : Fin d, A a₀ i₀ j = 0 := by
  by_contra h
  push Not at h
  have hlive : ∀ w : List (Fin m), ∀ i : Fin d, ∃ j : Fin d, word A w i j ≠ 0 := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      intro i
      exact ⟨i, by simp [word_nil, one]⟩
    | append_singleton u a ih =>
      intro i
      obtain ⟨k, hk⟩ := ih i
      obtain ⟨j, hj⟩ := h k a
      refine ⟨j, ?_⟩
      rw [word_append, word_singleton]
      exact (mmul_ne_zero_iff (word_nonneg A hnn u) (hnn a) i j).mpr ⟨k, hk, hj⟩
  obtain ⟨w₀, hw₀⟩ := hmort
  obtain ⟨j, hj⟩ := hlive w₀ ⟨0, hd⟩
  exact hj (hw₀ ⟨0, hd⟩ j)

private lemma exists_word_of_reach {d m : ℕ} (A : Fin m → M d)
    (hnn : ∀ a i j, 0 ≤ A a i j)
    {i j : Fin d}
    (hreach : Relation.ReflTransGen (fun u v => ∃ a : Fin m, A a u v ≠ 0) i j) :
    ∃ u : List (Fin m), word A u i j ≠ 0 := by
  induction hreach with
  | refl =>
    exact ⟨[], by simp [word_nil, one]⟩
  | tail _ hstep ih =>
    obtain ⟨u, hu⟩ := ih
    obtain ⟨a, ha⟩ := hstep
    refine ⟨u ++ [a], ?_⟩
    rw [word_append, word_singleton]
    exact (mmul_ne_zero_iff (word_nonneg A hnn u) (hnn a) _ _).mpr ⟨_, hu, ha⟩

private lemma exists_short_word {d m : ℕ} (A : Fin m → M d)
    (hnn : ∀ a i j, 0 ≤ A a i j)
    {i j : Fin d} (hex : ∃ u : List (Fin m), word A u i j ≠ 0) :
    ∃ u : List (Fin m), u.length < d ∧ word A u i j ≠ 0 := by
  classical
  let P : ℕ → Prop := fun n => ∃ u : List (Fin m), u.length = n ∧ word A u i j ≠ 0
  have hP : ∃ n, P n := by
    obtain ⟨u, hu⟩ := hex
    exact ⟨u.length, u, rfl, hu⟩
  set n := Nat.find hP
  obtain ⟨u, hulen, hunz⟩ := Nat.find_spec hP
  refine ⟨u, ?_, hunz⟩
  by_contra hge
  have hdn : d ≤ u.length := by omega
  have hprefix : ∀ k : Fin (u.length + 1),
      ∃ v : Fin d, word A (u.take k.val) i v ≠ 0 ∧ word A (u.drop k.val) v j ≠ 0 := by
    intro k
    have hsplit : word A u = mul (word A (u.take k.val)) (word A (u.drop k.val)) := by
      rw [← word_append, List.take_append_drop]
    rw [hsplit] at hunz
    exact (mmul_ne_zero_iff (word_nonneg A hnn _) (word_nonneg A hnn _) i j).mp hunz
  choose v hv using hprefix
  have hcard : Fintype.card (Fin d) < Fintype.card (Fin (u.length + 1)) := by
    simp only [Fintype.card_fin]
    omega
  obtain ⟨p, q, hpq, hv_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt v hcard
  have hlt_or : p.val < q.val ∨ q.val < p.val := by
    have : p.val ≠ q.val := fun h => hpq (Fin.ext h)
    omega
  have hcut : ∀ a b : Fin (u.length + 1), a.val < b.val → v a = v b → False := by
    intro a b hab hveq
    let u' := u.take a.val ++ u.drop b.val
    have hlen' : u'.length < n := by
      simp only [u', List.length_append, List.length_take, List.length_drop]
      have ha : a.val ≤ u.length := Nat.le_of_lt_succ a.isLt
      have hb : b.val ≤ u.length := Nat.le_of_lt_succ b.isLt
      omega
    have hnz' : word A u' i j ≠ 0 := by
      rw [word_append]
      refine (mmul_ne_zero_iff (word_nonneg A hnn _) (word_nonneg A hnn _) i j).mpr ?_
      refine ⟨v a, (hv a).1, ?_⟩
      rw [hveq]
      exact (hv b).2
    exact Nat.find_min hP hlen' ⟨u', rfl, hnz'⟩
  rcases hlt_or with h | h
  · exact hcut p q h hv_eq
  · exact hcut q p h hv_eq.symm

end Helpers

theorem OMA.solution : OMA.R_rational_matrix_zero_word_polynomial_R1_H1_R1.H1 := by
  classical
  refine ⟨1, 2, ?_⟩
  intro d m A hd _ hnn hsc hrm hmort
  have hd0 : 0 < d := by omega
  obtain ⟨i₀, a₀, ha₀⟩ := exists_dead_row A hd0 hnn hmort
  let alive (w : List (Fin m)) : Finset (Fin d) :=
    Finset.univ.filter (fun j => ∃ i : Fin d, word A w i j ≠ 0)
  have hkill_step : ∀ w : List (Fin m), (alive w).Nonempty →
      ∃ v : List (Fin m), v.length ≤ d ∧ (alive (w ++ v)).card < (alive w).card := by
    intro w ⟨x, hx⟩
    obtain ⟨u, hulen, hunz⟩ :=
      exists_short_word A hnn (exists_word_of_reach A hnn (hsc x i₀))
    let v := u ++ [a₀]
    have hvlen : v.length ≤ d := by
      simp only [v, List.length_append, List.length_singleton]
      omega
    have hv_kills_x : ∀ j : Fin d, word A v x j = 0 := by
      intro j
      by_contra hne
      rw [word_append, word_singleton] at hne
      obtain ⟨t, ht1, ht2⟩ := (mmul_ne_zero_iff (word_nonneg A hnn u) (hnn a₀) x j).mp hne
      have hti : t = i₀ := word_row_mono A hnn hrm u x t i₀ ht1 hunz
      subst hti
      exact ht2 (ha₀ j)
    have hpre : ∀ j ∈ alive (w ++ v), ∃ k ∈ (alive w).erase x, word A v k j ≠ 0 := by
      intro j hj
      obtain ⟨i, hij⟩ := (Finset.mem_filter.mp hj).2
      rw [word_append] at hij
      obtain ⟨k, hwk, hvk⟩ :=
        (mmul_ne_zero_iff (word_nonneg A hnn w) (word_nonneg A hnn v) i j).mp hij
      have hkx : k ≠ x := by
        intro h
        subst h
        exact hvk (hv_kills_x j)
      have hkw : k ∈ alive w := Finset.mem_filter.mpr ⟨Finset.mem_univ k, i, hwk⟩
      exact ⟨k, Finset.mem_erase.mpr ⟨hkx, hkw⟩, hvk⟩
    choose f hf using hpre
    have hcard_le : (alive (w ++ v)).card ≤ ((alive w).erase x).card := by
      refine Finset.card_le_card_of_injOn (fun j => if h : j ∈ alive (w ++ v) then f j h else x)
        ?_ ?_
      · intro j hj
        have hj' : j ∈ alive (w ++ v) := Finset.mem_coe.mp hj
        dsimp only
        rw [dif_pos hj']
        exact Finset.mem_coe.mpr (hf j hj').1
      · intro j₁ hj₁ j₂ hj₂ heq
        have hj₁' : j₁ ∈ alive (w ++ v) := Finset.mem_coe.mp hj₁
        have hj₂' : j₂ ∈ alive (w ++ v) := Finset.mem_coe.mp hj₂
        dsimp only at heq
        rw [dif_pos hj₁', dif_pos hj₂'] at heq
        have h1 := (hf j₁ hj₁').2
        have h2 := (hf j₂ hj₂').2
        rw [heq] at h1
        exact word_row_mono A hnn hrm v (f j₂ hj₂') j₁ j₂ h1 h2
    have herase : ((alive w).erase x).card < (alive w).card := Finset.card_erase_lt_of_mem hx
    exact ⟨v, hvlen, lt_of_le_of_lt hcard_le herase⟩
  have hloop : ∀ k : ℕ, ∀ w : List (Fin m), (alive w).card ≤ k →
      ∃ w' : List (Fin m), w'.length ≤ w.length + k * d ∧ IsZero (word A w') := by
    intro k
    induction k with
    | zero =>
      intro w hw
      refine ⟨w, by omega, ?_⟩
      intro i j
      by_contra hne
      have hj : j ∈ alive w := Finset.mem_filter.mpr ⟨Finset.mem_univ j, i, hne⟩
      have hpos : 0 < (alive w).card := Finset.card_pos.mpr ⟨j, hj⟩
      omega
    | succ k ih =>
      intro w hw
      by_cases hemp : (alive w).Nonempty
      · obtain ⟨v, hvlen, hlt⟩ := hkill_step w hemp
        obtain ⟨w', hw'len, hw'zero⟩ := ih (w ++ v) (by omega)
        refine ⟨w', ?_, hw'zero⟩
        rw [List.length_append] at hw'len
        nlinarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hemp
        refine ⟨w, by omega, ?_⟩
        intro i j
        by_contra hne
        have hj : j ∈ alive w := Finset.mem_filter.mpr ⟨Finset.mem_univ j, i, hne⟩
        rw [hemp] at hj
        exact Finset.notMem_empty j hj
  have hinit : (alive []).card ≤ d := by
    calc
      (alive []).card ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_le_univ _
      _ = d := Fintype.card_fin d
  obtain ⟨W, hWlen, hWzero⟩ := hloop d [] hinit
  refine ⟨W, ?_, hWzero⟩
  simp only [List.length_nil, zero_add] at hWlen
  simpa [pow_two] using hWlen
