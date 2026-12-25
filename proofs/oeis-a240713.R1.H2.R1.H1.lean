import OMAReductions.R_oeis_a240713_R1_H2_R1

private def noDivOdd (m d : ℕ) : ℕ → Bool
  | 0 => false
  | k + 1 =>
    if m < d * d then true
    else if m % d == 0 then false
    else noDivOdd m (d + 2) k

private lemma noDivOdd_sound (m : ℕ) : ∀ (fuel d : ℕ),
    noDivOdd m d fuel = true → Odd d → ∀ x, Odd x → d ≤ x → x * x ≤ m → ¬ x ∣ m
  | 0, _, h, _, _, _, _, _ => by simp [noDivOdd] at h
  | k + 1, d, h, hd_odd, x, hx_odd, hdx, hxm => by
    simp only [noDivOdd] at h
    by_cases hlt : m < d * d
    · have : d * d ≤ x * x := Nat.mul_le_mul hdx hdx
      omega
    · simp only [hlt, ↓reduceIte] at h
      by_cases hmod : (m % d == 0) = true
      · simp [hmod] at h
      · simp only [hmod, Bool.false_eq_true, ↓reduceIte] at h
        intro hdvd
        by_cases hxeq : x = d
        · subst hxeq
          have h0 : m % x = 0 := Nat.mod_eq_zero_of_dvd hdvd
          exact hmod (by simp [h0])
        · have hxge : d + 2 ≤ x := by
            obtain ⟨a, ha⟩ := hd_odd
            obtain ⟨b, hb⟩ := hx_odd
            omega
          exact noDivOdd_sound m k (d + 2) h (by obtain ⟨a, ha⟩ := hd_odd; exact ⟨a + 1, by omega⟩) x hx_odd hxge hxm hdvd

private def isPrimeB (m : ℕ) : Bool :=
  if m == 2 then true
  else decide (2 < m) && decide (m % 2 = 1) && noDivOdd m 3 25

private lemma isPrimeB_sound (m : ℕ) (h : isPrimeB m = true) : m.Prime := by
  unfold isPrimeB at h
  split_ifs at h with hm2
  · have : m = 2 := by simpa using hm2
    subst this; exact Nat.prime_two
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hgt, hodd⟩, hnd⟩
    by_contra hnp
    have hsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
    have hmp : m.minFac.Prime := Nat.minFac_prime (by omega)
    have h2le : 2 ≤ m.minFac := hmp.two_le
    have hdvd : m.minFac ∣ m := Nat.minFac_dvd m
    have hne2 : m.minFac ≠ 2 := by
      intro heq
      rw [heq] at hdvd
      have : m % 2 = 0 := Nat.mod_eq_zero_of_dvd hdvd
      omega
    have h3le : 3 ≤ m.minFac := by omega
    have hmf_odd : Odd m.minFac := by
      rcases hmp.eq_two_or_odd with h2 | h1
      · exact absurd h2 hne2
      · exact Nat.odd_iff.mpr h1
    exact noDivOdd_sound m 25 3 hnd ⟨1, by omega⟩ m.minFac hmf_odd h3le (by nlinarith) hdvd

private def checkEntry (n : ℕ) (e : ℕ × Bool) : Bool :=
  let p1 := e.1
  let d := if e.2 then 6 else 12
  let p3 := p1 + d
  decide (p3 ≤ n) && isPrimeB p1 && isPrimeB (2 * n - p1) && isPrimeB p3 && isPrimeB (2 * n - p3)

private def checkList (n : ℕ) : List (ℕ × Bool) → Bool
  | [] => true
  | e :: es => checkEntry n e && checkList (n + 1) es

private lemma checkList_sound : ∀ (L : List (ℕ × Bool)) (base i : ℕ),
    checkList base L = true → (hi : i < L.length) → checkEntry (base + i) L[i] = true
  | [], _, _, _, hi => by simp at hi
  | e :: es, base, 0, h, _ => by
    simp only [checkList, Bool.and_eq_true] at h
    simpa using h.1
  | e :: es, base, i + 1, h, hi => by
    simp only [checkList, Bool.and_eq_true] at h
    have hi' : i < es.length := by simpa using hi
    have ih := checkList_sound es (base + 1) i h.2 hi'
    have hadd : base + (i + 1) = base + 1 + i := by omega
    simpa [hadd] using ih

private lemma goal_of_checkEntry (n : ℕ) (e : ℕ × Bool) (hchk : checkEntry n e = true) :
    ∃ p₁ p₂ p₃ p₄ : ℕ, OMA.S_oeis_a240713.IsGoldbachPair (2 * n) p₁ p₂ ∧
      OMA.S_oeis_a240713.IsGoldbachPair (2 * n) p₃ p₄ ∧
      (|(p₁ : ℤ) - p₃| = 6 ∨ |(p₁ : ℤ) - p₃| = 12) := by
  unfold checkEntry at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨hle, hp1⟩, hp2⟩, hp3⟩, hp4⟩
  set d : ℕ := if e.2 then 6 else 12
  refine ⟨e.1, 2 * n - e.1, e.1 + d, 2 * n - (e.1 + d), ?_, ?_, ?_⟩
  · refine ⟨isPrimeB_sound _ hp1, isPrimeB_sound _ hp2, by omega, by omega⟩
  · refine ⟨isPrimeB_sound _ hp3, isPrimeB_sound _ hp4, by omega, by omega⟩
  · cases hflag : e.2 <;> simp [d, hflag]

private lemma solve_chunk (L : List (ℕ × Bool)) (base n : ℕ)
    (hok : checkList base L = true) (hlen : L.length = 100)
    (hlo : base ≤ n) (hhi : n < base + 100) :
    ∃ p₁ p₂ p₃ p₄ : ℕ, OMA.S_oeis_a240713.IsGoldbachPair (2 * n) p₁ p₂ ∧
      OMA.S_oeis_a240713.IsGoldbachPair (2 * n) p₃ p₄ ∧
      (|(p₁ : ℤ) - p₃| = 6 ∨ |(p₁ : ℤ) - p₃| = 12) := by
  have hi : n - base < L.length := by rw [hlen]; omega
  have hchk := checkList_sound L base (n - base) hok hi
  have hbase : base + (n - base) = n := by omega
  rw [hbase] at hchk
  exact goal_of_checkEntry n L[n - base] hchk

private def tbl0 : List (ℕ × Bool) :=
[
  (181, false), (5, true), (7, true), (31, true), (11, true), (5, true), (7, true), (17, true), (5, true), (7, true),
  (23, true), (5, true), (7, true), (29, false), (11, true), (13, true), (41, true), (5, false), (7, false), (41, true),
  (11, false), (31, true), (47, true), (5, false), (7, false), (5, true), (7, true), (37, true), (5, true), (7, true),
  (19, false), (5, true), (7, true), (61, true), (11, true), (13, true), (31, false), (17, true), (5, false), (7, false),
  (23, true), (11, false), (67, true), (5, true), (7, true), (19, false), (11, true), (13, true), (67, false), (17, true),
  (29, false), (31, false), (23, true), (61, true), (67, false), (53, true), (31, true), (97, true), (59, false), (37, true),
  (103, true), (41, true), (67, true), (97, false), (47, true), (59, false), (61, false), (53, true), (5, true), (7, true),
  (83, true), (5, true), (7, true), (89, false), (11, true), (13, true), (101, true), (5, false), (7, false), (101, true),
  (5, true), (7, true), (83, true), (11, true), (13, true), (173, true), (5, false), (7, false), (5, false), (7, false),
  (31, false), (11, false), (17, false), (19, false), (17, false), (19, false), (37, true), (137, false), (29, false), (31, false)
]

private theorem tbl0_ok : checkList 301 tbl0 = true := by decide
private theorem tbl0_len : tbl0.length = 100 := by decide

private def tbl1 : List (ℕ × Bool) :=
[
  (29, false), (31, false), (67, true), (239, false), (41, false), (61, false), (5, false), (7, false), (61, true), (11, false),
  (71, false), (67, true), (5, false), (5, false), (7, false), (5, true), (5, true), (7, true), (11, true), (11, true),
  (13, true), (5, false), (7, false), (97, false), (11, false), (23, true), (31, false), (17, false), (19, false), (31, true),
  (41, false), (5, true), (7, true), (5, true), (7, true), (13, true), (11, true), (13, true), (127, false), (17, true),
  (23, true), (61, false), (23, true), (5, true), (7, true), (5, true), (7, true), (13, true), (11, true), (13, true),
  (73, true), (17, true), (23, true), (139, false), (23, true), (53, true), (31, true), (53, true), (31, true), (37, true),
  (101, false), (5, false), (7, false), (41, true), (11, false), (73, true), (47, true), (17, false), (19, false), (53, true),
  (83, true), (61, true), (5, false), (7, false), (31, false), (5, true), (7, true), (73, true), (5, true), (7, true),
  (103, true), (11, true), (13, true), (199, false), (17, true), (19, false), (151, false), (23, true), (31, true), (61, false),
  (5, true), (7, true), (67, false), (5, true), (7, true), (373, true), (11, true), (13, true), (229, false), (17, true)
]

private theorem tbl1_ok : checkList 401 tbl1 = true := by decide
private theorem tbl1_len : tbl1.length = 100 := by decide

private def tbl2 : List (ℕ × Bool) :=
[
  (5, true), (7, true), (23, true), (11, true), (13, true), (29, false), (5, false), (7, false), (41, true), (11, false),
  (193, true), (5, true), (5, false), (7, false), (11, true), (11, false), (37, true), (5, false), (5, false), (7, false),
  (11, false), (5, true), (7, true), (17, false), (11, true), (13, true), (71, false), (5, false), (7, false), (29, false),
  (11, false), (31, false), (5, false), (5, false), (7, false), (11, false), (5, true), (7, true), (17, false), (11, true),
  (13, true), (101, true), (17, true), (67, false), (29, false), (23, true), (31, false), (233, true), (5, true), (7, true),
  (5, true), (7, true), (13, true), (5, true), (7, true), (61, false), (5, true), (7, true), (67, false), (11, true),
  (13, true), (31, true), (17, true), (5, true), (7, true), (23, true), (5, true), (7, true), (29, false), (11, true),
  (13, true), (41, true), (17, true), (19, false), (41, true), (23, true), (31, true), (47, true), (29, false), (31, true),
  (53, true), (41, true), (37, true), (5, false), (7, false), (103, true), (11, false), (47, true), (127, false), (17, false),
  (19, false), (61, true), (83, true), (59, false), (61, true), (5, true), (7, true), (67, true), (5, true), (7, true)
]

private theorem tbl2_ok : checkList 501 tbl2 = true := by decide
private theorem tbl2_len : tbl2.length = 100 := by decide

private def tbl3 : List (ℕ × Bool) :=
[
  (73, true), (11, true), (13, true), (199, false), (17, true), (19, false), (151, false), (23, true), (5, false), (7, false),
  (29, false), (11, false), (97, true), (5, true), (7, true), (19, false), (5, true), (7, true), (229, false), (11, true),
  (5, true), (7, true), (17, true), (11, true), (13, true), (23, true), (5, false), (7, false), (29, false), (11, false),
  (193, true), (41, true), (17, false), (19, false), (41, true), (59, false), (37, true), (47, true), (29, false), (31, false),
  (53, true), (47, true), (157, true), (5, true), (7, true), (223, true), (5, true), (5, false), (7, false), (11, true),
  (5, true), (7, true), (5, false), (5, true), (7, true), (5, true), (7, true), (13, true), (11, true), (13, true),
  (19, false), (5, false), (7, false), (31, true), (11, false), (5, true), (7, true), (17, false), (11, true), (13, true),
  (41, false), (17, true), (97, false), (29, false), (23, true), (61, false), (47, true), (53, true), (31, true), (41, false),
  (59, false), (37, true), (47, false), (41, true), (67, true), (5, true), (7, true), (73, true), (5, true), (7, true),
  (631, false), (11, true), (13, true), (61, true), (17, true), (19, false), (67, true), (23, true), (31, true), (73, true)
]

private theorem tbl3_ok : checkList 601 tbl3 = true := by decide
private theorem tbl3_len : tbl3.length = 100 := by decide

private def tbl4 : List (ℕ × Bool) :=
[
  (29, false), (31, true), (103, true), (41, true), (37, true), (199, false), (41, true), (97, false), (127, false), (47, true),
  (193, true), (97, true), (53, true), (61, true), (103, true), (59, false), (5, true), (7, true), (5, true), (7, true),
  (13, true), (5, true), (7, true), (151, true), (11, true), (13, true), (151, true), (5, false), (5, true), (7, true),
  (11, false), (5, true), (7, true), (17, false), (11, true), (13, true), (41, true), (5, false), (7, false), (29, false),
  (11, false), (31, true), (47, true), (5, false), (7, false), (5, true), (5, true), (7, true), (5, true), (7, true),
  (13, true), (5, true), (7, true), (271, true), (11, true), (13, true), (31, false), (5, false), (7, false), (31, true),
  (11, false), (31, true), (37, true), (5, false), (7, false), (61, false), (11, false), (37, true), (67, false), (17, false),
  (19, false), (61, false), (47, true), (5, false), (7, false), (29, false), (5, true), (7, true), (47, false), (11, true),
  (13, true), (5, true), (7, true), (97, false), (11, true), (13, true), (31, false), (5, false), (7, false), (31, true),
  (11, false), (5, false), (7, false), (5, false), (7, false), (103, true), (11, false), (17, false), (19, false), (17, false)
]

private theorem tbl4_ok : checkList 701 tbl4 = true := by decide
private theorem tbl4_len : tbl4.length = 100 := by decide

private def tbl5 : List (ℕ × Bool) :=
[
  (19, false), (61, false), (47, true), (29, false), (31, false), (5, true), (5, false), (7, false), (5, true), (7, true),
  (73, true), (5, true), (5, false), (7, false), (11, true), (5, true), (7, true), (17, true), (11, true), (13, true),
  (23, true), (17, true), (67, false), (29, false), (23, true), (31, false), (41, true), (37, true), (31, true), (41, true),
  (41, false), (37, true), (47, true), (5, true), (7, true), (53, true), (5, true), (7, true), (59, false), (11, true),
  (13, true), (71, false), (17, true), (19, false), (71, false), (23, true), (31, true), (83, true), (29, false), (31, true),
  (83, true), (5, true), (7, true), (89, false), (11, true), (13, true), (5, false), (7, false), (97, false), (11, false),
  (23, true), (61, true), (5, false), (7, false), (31, true), (11, false), (107, true), (37, true), (5, false), (7, false),
  (73, true), (11, false), (47, true), (127, false), (17, false), (5, true), (7, true), (47, false), (5, true), (7, true),
  (29, false), (5, true), (7, true), (47, false), (11, true), (13, true), (41, false), (17, true), (19, false), (47, false),
  (23, true), (31, true), (167, true), (5, true), (7, true), (59, false), (5, true), (7, true), (89, false), (11, true)
]

private theorem tbl5_ok : checkList 801 tbl5 = true := by decide
private theorem tbl5_len : tbl5.length = 100 := by decide

private def tbl6 : List (ℕ × Bool) :=
[
  (13, true), (71, false), (5, false), (7, false), (89, false), (11, false), (31, true), (257, true), (17, false), (19, false),
  (89, false), (41, true), (37, true), (5, false), (7, false), (31, false), (11, false), (47, true), (229, false), (17, false),
  (19, false), (61, true), (137, false), (47, false), (61, true), (29, false), (31, false), (67, true), (137, false), (59, false),
  (61, false), (41, false), (83, true), (67, false), (47, false), (5, true), (7, true), (167, false), (5, true), (7, true),
  (5, true), (5, true), (7, true), (11, true), (11, true), (13, true), (5, false), (7, false), (19, false), (11, false),
  (23, true), (31, true), (5, false), (7, false), (31, true), (5, true), (7, true), (37, true), (5, true), (7, true),
  (223, true), (11, true), (13, true), (61, true), (17, true), (19, false), (61, true), (23, true), (31, true), (61, true),
  (29, false), (31, true), (67, true), (41, true), (37, true), (73, true), (41, true), (67, false), (199, false), (47, true),
  (61, false), (97, true), (53, true), (61, true), (97, true), (59, false), (61, true), (97, true), (89, false), (67, true),
  (103, true), (5, true), (7, true), (199, false), (11, true), (13, true), (331, true), (17, true), (5, true), (7, true)
]

private theorem tbl6_ok : checkList 901 tbl6 = true := by decide
private theorem tbl6_len : tbl6.length = 100 := by decide


theorem OMA.solution : OMA.R_oeis_a240713_R1_H2_R1.H1 := by
  intro n h300 h1000
  by_cases h1 : n < 401
  · exact solve_chunk tbl0 301 n tbl0_ok tbl0_len (by omega) h1
  by_cases h2 : n < 501
  · exact solve_chunk tbl1 401 n tbl1_ok tbl1_len (by omega) h2
  by_cases h3 : n < 601
  · exact solve_chunk tbl2 501 n tbl2_ok tbl2_len (by omega) h3
  by_cases h4 : n < 701
  · exact solve_chunk tbl3 601 n tbl3_ok tbl3_len (by omega) h4
  by_cases h5 : n < 801
  · exact solve_chunk tbl4 701 n tbl4_ok tbl4_len (by omega) h5
  by_cases h6 : n < 901
  · exact solve_chunk tbl5 801 n tbl5_ok tbl5_len (by omega) h6
  exact solve_chunk tbl6 901 n tbl6_ok tbl6_len (by omega) (by omega)
