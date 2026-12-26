import OMAStatements.S_mo_191916

open OMA.S_mo_191916

private lemma v_mul_vinv : v * vinv = 1 := by
  unfold v vinv
  rw [← LaurentPolynomial.T_add]
  simp

private lemma vinv_mul_v : vinv * v = 1 := by
  unfold v vinv
  rw [← LaurentPolynomial.T_add]
  simp

private lemma C0_quad (x : ℤ → L) : C0 (C0 x) = fun n => (v + vinv) * C0 x n := by
  funext n
  unfold C0
  by_cases h : n % 2 = 0
  · have h1 : (n - 1) % 2 ≠ 0 := by omega
    simp only [h, h1, ↓reduceIte, sub_add_cancel]
    calc
      (x n + v * x (n - 1)) + vinv * (x (n - 1) + vinv * x n)
          = (v * vinv + vinv * vinv) * x n + (v + vinv) * x (n - 1) := by
              rw [v_mul_vinv]; ring
      _ = (v + vinv) * (x (n - 1) + vinv * x n) := by ring
  · have h1 : (n + 1) % 2 = 0 := by omega
    simp only [h, h1, ↓reduceIte, add_sub_cancel_right]
    calc
      (x n + vinv * x (n + 1)) + v * (x (n + 1) + v * x n)
          = (vinv * v + v * v) * x n + (v + vinv) * x (n + 1) := by
              rw [vinv_mul_v]; ring
      _ = (v + vinv) * (x (n + 1) + v * x n) := by ring

private lemma C1_quad (x : ℤ → L) : C1 (C1 x) = fun n => (v + vinv) * C1 x n := by
  funext n
  unfold C1
  by_cases h : n % 2 = 0
  · have h1 : (n + 1) % 2 ≠ 0 := by omega
    simp only [h, h1, ↓reduceIte, add_sub_cancel_right]
    calc
      (x n + vinv * x (n + 1)) + v * (x (n + 1) + v * x n)
          = (vinv * v + v * v) * x n + (v + vinv) * x (n + 1) := by
              rw [vinv_mul_v]; ring
      _ = (v + vinv) * (x (n + 1) + v * x n) := by ring
  · have h1 : (n - 1) % 2 = 0 := by omega
    simp only [h, h1, ↓reduceIte, sub_add_cancel]
    calc
      (x n + v * x (n - 1)) + vinv * (x (n - 1) + vinv * x n)
          = (v * vinv + vinv * vinv) * x n + (v + vinv) * x (n - 1) := by
              rw [v_mul_vinv]; ring
      _ = (v + vinv) * (x (n - 1) + vinv * x n) := by ring

private lemma p_self (n : ℤ) : p n n = 1 := by
  simp [p]

private lemma p_gt (m n : ℤ) (h : m > n) : p m n = 0 := by
  unfold p
  have h1 : m ≠ n := by omega
  have h2 : m ≠ n - 1 := by omega
  simp [h1, h2]

private lemma p_lt_coeff_nonpos (m n : ℤ) (h : m < n) (d : ℤ) (hd : d ≤ 0) :
    (p m n).coeff d = 0 := by
  unfold p
  have h1 : m ≠ n := by omega
  simp only [h1, ↓reduceIte]
  split_ifs with h2
  · have hd1 : (1 : ℤ) ≠ d := by omega
    rw [show v = LaurentPolynomial.T 1 from rfl, LaurentPolynomial.T_apply]
    simp [hd1]
  · simp

private lemma C0_P_even (n : ℤ) (hn : n % 2 = 0) :
    C0 (P n) = fun m => (v + vinv) * P n m := by
  funext m
  unfold C0 P p
  split_ifs <;> try omega
  all_goals try simp [v_mul_vinv, vinv_mul_v]
  all_goals (rw [show (1 : L) = vinv * v from vinv_mul_v.symm]; ring)

private lemma C1_P_even (n : ℤ) (hn : n % 2 = 0) :
    C1 (P n) = fun m => P (n + 1) m + P (n - 1) m := by
  funext m
  unfold C1 P p
  split_ifs <;> try omega
  all_goals simp [vinv_mul_v]

private lemma C1_P_odd (n : ℤ) (hn : n % 2 = 1) :
    C1 (P n) = fun m => (v + vinv) * P n m := by
  funext m
  unfold C1 P p
  split_ifs <;> try omega
  all_goals try simp [v_mul_vinv, vinv_mul_v]
  all_goals (rw [show (1 : L) = vinv * v from vinv_mul_v.symm]; ring)

private lemma C0_P_odd (n : ℤ) (hn : n % 2 = 1) :
    C0 (P n) = fun m => P (n + 1) m + P (n - 1) m := by
  funext m
  unfold C0 P p
  split_ifs <;> try omega
  all_goals simp [vinv_mul_v]

private lemma C0_eigen_iff (x : ℤ → L) :
    (C0 x = fun m => (v + vinv) * x m) ↔ (∀ m : ℤ, m % 2 = 0 → x (m - 1) = v * x m) := by
  constructor
  · intro hx m hm
    have h := congr_fun hx m
    unfold C0 at h
    simp only [hm, ↓reduceIte] at h
    have : x (m - 1) + vinv * x m = v * x m + vinv * x m := by
      calc x (m - 1) + vinv * x m = (v + vinv) * x m := h
        _ = v * x m + vinv * x m := by ring
    exact add_right_cancel this
  · intro hx
    funext m
    unfold C0
    by_cases hm : m % 2 = 0
    · simp only [hm, ↓reduceIte, hx m hm]
      ring
    · have hm1 : (m + 1) % 2 = 0 := by omega
      simp only [hm, ↓reduceIte]
      have hrel : x m = v * x (m + 1) := by
        simpa [add_sub_cancel_right] using hx (m + 1) hm1
      rw [hrel]
      calc
        x (m + 1) + v * (v * x (m + 1))
            = (vinv * v + v * v) * x (m + 1) := by rw [vinv_mul_v]; ring
        _ = (v + vinv) * (v * x (m + 1)) := by ring

private lemma C1_eigen_iff (x : ℤ → L) :
    (C1 x = fun m => (v + vinv) * x m) ↔ (∀ m : ℤ, m % 2 = 1 → x (m - 1) = v * x m) := by
  constructor
  · intro hx m hm
    have h := congr_fun hx m
    have hm0 : m % 2 ≠ 0 := by omega
    unfold C1 at h
    simp only [hm0, ↓reduceIte] at h
    have : x (m - 1) + vinv * x m = v * x m + vinv * x m := by
      calc x (m - 1) + vinv * x m = (v + vinv) * x m := h
        _ = v * x m + vinv * x m := by ring
    exact add_right_cancel this
  · intro hx
    funext m
    unfold C1
    by_cases hm : m % 2 = 0
    · have hm1 : (m + 1) % 2 = 1 := by omega
      simp only [hm, ↓reduceIte]
      have hrel : x m = v * x (m + 1) := by
        simpa [add_sub_cancel_right] using hx (m + 1) hm1
      rw [hrel]
      calc
        x (m + 1) + v * (v * x (m + 1))
            = (vinv * v + v * v) * x (m + 1) := by rw [vinv_mul_v]; ring
        _ = (v + vinv) * (v * x (m + 1)) := by ring
    · have hm1 : m % 2 = 1 := by omega
      simp only [hm, ↓reduceIte, hx m hm1]
      ring

private lemma eq_zero_of_bar_eq_and_nonpos_coeff_zero (f : L)
    (hbar : bar f = f) (hnonpos : ∀ d : ℤ, d ≤ 0 → f.coeff d = 0) : f = 0 := by
  apply LaurentPolynomial.ext
  intro d
  by_cases hd : d ≤ 0
  · simpa using hnonpos d hd
  · have hbar_coeff : (bar f).coeff d = f.coeff (-d) := by
      simp [bar]
    have hneg : -d ≤ 0 := by omega
    rw [← hbar, hbar_coeff, hnonpos (-d) hneg]
    simp

private lemma unique_even (n : ℤ) (x : ℤ → L)
    (hn : n % 2 = 0) (hxn : x n = 1)
    (hgt : ∀ m : ℤ, m > n → x m = 0)
    (heig : C0 x = fun m => (v + vinv) * x m)
    (hpos : ∀ m : ℤ, m < n → m % 2 = 0 → bar (x m) = x m ∧ ∀ d : ℤ, d ≤ 0 → (x m).coeff d = 0) :
    x = P n := by
  have hrel := (C0_eigen_iff x).mp heig
  funext m
  unfold P p
  by_cases hm : m % 2 = 0
  · by_cases hmn : m = n
    · subst hmn; simp [hxn]
    · have hmn1 : m ≠ n - 1 := by omega
      simp only [hmn, hmn1, ↓reduceIte]
      by_cases hlt : m < n
      · exact eq_zero_of_bar_eq_and_nonpos_coeff_zero (x m) (hpos m hlt hm).1 (hpos m hlt hm).2
      · exact hgt m (by omega)
  · have hm1 : (m + 1) % 2 = 0 := by omega
    have hxm : x m = v * x (m + 1) := by
      simpa [add_sub_cancel_right] using hrel (m + 1) hm1
    rw [hxm]
    by_cases hmn : m = n - 1
    · subst hmn
      have a1 : n - 1 ≠ n := by omega
      simp [a1, hxn]
    · have hmn1 : m ≠ n := by omega
      simp only [hmn1, hmn, ↓reduceIte]
      have hsucc : x (m + 1) = 0 := by
        by_cases hlt : m + 1 < n
        · exact eq_zero_of_bar_eq_and_nonpos_coeff_zero (x (m + 1)) (hpos (m + 1) hlt hm1).1 (hpos (m + 1) hlt hm1).2
        · exact hgt (m + 1) (by omega)
      simp [hsucc]

private lemma unique_odd (n : ℤ) (x : ℤ → L)
    (hn : n % 2 = 1) (hxn : x n = 1)
    (hgt : ∀ m : ℤ, m > n → x m = 0)
    (heig : C1 x = fun m => (v + vinv) * x m)
    (hpos : ∀ m : ℤ, m < n → m % 2 = 1 → bar (x m) = x m ∧ ∀ d : ℤ, d ≤ 0 → (x m).coeff d = 0) :
    x = P n := by
  have hrel := (C1_eigen_iff x).mp heig
  funext m
  unfold P p
  by_cases hm : m % 2 = 1
  · by_cases hmn : m = n
    · subst hmn; simp [hxn]
    · have hmn1 : m ≠ n - 1 := by omega
      simp only [hmn, hmn1, ↓reduceIte]
      by_cases hlt : m < n
      · exact eq_zero_of_bar_eq_and_nonpos_coeff_zero (x m) (hpos m hlt hm).1 (hpos m hlt hm).2
      · exact hgt m (by omega)
  · have hm1 : (m + 1) % 2 = 1 := by omega
    have hxm : x m = v * x (m + 1) := by
      simpa [add_sub_cancel_right] using hrel (m + 1) hm1
    rw [hxm]
    by_cases hmn : m = n - 1
    · subst hmn
      have a1 : n - 1 ≠ n := by omega
      simp [a1, hxn]
    · have hmn1 : m ≠ n := by omega
      simp only [hmn1, hmn, ↓reduceIte]
      have hsucc : x (m + 1) = 0 := by
        by_cases hlt : m + 1 < n
        · exact eq_zero_of_bar_eq_and_nonpos_coeff_zero (x (m + 1)) (hpos (m + 1) hlt hm1).1 (hpos (m + 1) hlt hm1).2
        · exact hgt (m + 1) (by omega)
      simp [hsucc]

theorem OMA.solution : type_of% @OMA.S_mo_191916.main :=
  ⟨C0_quad, C1_quad, p_self, p_gt, p_lt_coeff_nonpos,
   C0_P_even, C1_P_even, C1_P_odd, C0_P_odd,
   C0_eigen_iff, C1_eigen_iff, unique_even, unique_odd⟩
