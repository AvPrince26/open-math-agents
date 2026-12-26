import OMAReductions.R_oeis_a327977_R2

-- Step oeis-a327977.R2.H1: prime seed 114479 and three prime outputs via Lucas/Pratt certificates.

private def modPowAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m
    else if e % 2 = 0 then (modPowAux fuel a (e / 2) m ^ 2) % m
    else (((modPowAux fuel a (e / 2) m ^ 2) % m) * a) % m

private lemma modPowAux_lt (fuel a e m : ℕ) (hm : 0 < m) : modPowAux fuel a e m < m := by
  cases fuel with
  | zero => exact Nat.mod_lt 1 hm
  | succ fuel =>
    dsimp only [modPowAux]
    by_cases he : e = 0
    · rw [if_pos he]
      exact Nat.mod_lt 1 hm
    · rw [if_neg he]
      by_cases hpar : e % 2 = 0
      · rw [if_pos hpar]
        exact Nat.mod_lt _ hm
      · rw [if_neg hpar]
        exact Nat.mod_lt _ hm

private lemma modPowAux_spec (fuel a m : ℕ) :
    ∀ e : ℕ, e < 2 ^ fuel → (modPowAux fuel a e m : ZMod m) = (a : ZMod m) ^ e := by
  induction fuel with
  | zero =>
    intro e he
    rw [pow_zero] at he
    have h0 : e = 0 := by omega
    subst h0
    dsimp only [modPowAux]
    rw [ZMod.natCast_mod, Nat.cast_one, pow_zero]
  | succ fuel ih =>
    intro e he
    dsimp only [modPowAux]
    by_cases h0 : e = 0
    · subst h0
      rw [if_pos rfl, ZMod.natCast_mod, Nat.cast_one, pow_zero]
    · rw [if_neg h0]
      have hdiv : e / 2 < 2 ^ fuel := by
        rw [pow_succ] at he
        omega
      have ih' : (modPowAux fuel a (e / 2) m : ZMod m) = (a : ZMod m) ^ (e / 2) := ih (e / 2) hdiv
      by_cases hpar : e % 2 = 0
      · rw [if_pos hpar, ZMod.natCast_mod, Nat.cast_pow, ih', ← pow_mul]
        have heq : e / 2 * 2 = e := by omega
        rw [heq]
      · rw [if_neg hpar, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_pow, ih',
          ← pow_mul, ← pow_succ]
        have heq : e / 2 * 2 + 1 = e := by omega
        rw [heq]

private lemma prime_dvd_pow_prod {q : ℕ} (hq : q.Prime) :
    ∀ (fs : List (ℕ × ℕ)), (∀ x ∈ fs, x.1.Prime) →
      q ∣ (fs.map (fun x => x.1 ^ x.2)).prod → ∃ x ∈ fs, q = x.1 := by
  intro fs
  induction fs with
  | nil =>
    intro _ hdvd
    rw [List.map_nil, List.prod_nil] at hdvd
    exact absurd hdvd hq.not_dvd_one
  | cons a tl ih =>
    intro hp hdvd
    rw [List.map_cons, List.prod_cons] at hdvd
    rcases hq.dvd_mul.mp hdvd with h1 | h2
    · have hqa : q ∣ a.1 := hq.dvd_of_dvd_pow h1
      have ha : a.1.Prime := hp a List.mem_cons_self
      exact ⟨a, List.mem_cons_self, (Nat.prime_dvd_prime_iff_eq hq ha).mp hqa⟩
    · obtain ⟨x, hx, hqx⟩ := ih (fun y hy => hp y (List.mem_cons_of_mem a hy)) h2
      exact ⟨x, List.mem_cons_of_mem a hx, hqx⟩

private lemma prime_of_lucas_list (p a : ℕ) (fs : List (ℕ × ℕ))
    (hp : 1 < p) (hbound : p - 1 < 2 ^ 32)
    (hfac : (fs.map (fun x => x.1 ^ x.2)).prod = p - 1)
    (hprimes : ∀ x ∈ fs, x.1.Prime)
    (hpow : modPowAux 32 a (p - 1) p = 1)
    (hsub : fs.all (fun x => modPowAux 32 a ((p - 1) / x.1) p != 1) = true) :
    p.Prime := by
  refine lucas_primality p (a : ZMod p) ?_ ?_
  · rw [← modPowAux_spec 32 a p (p - 1) hbound, hpow, Nat.cast_one]
  · intro q hq hqdvd
    rw [← hfac] at hqdvd
    obtain ⟨x, hxfs, rfl⟩ := prime_dvd_pow_prod hq fs hprimes hqdvd
    have hdiv_lt : (p - 1) / x.1 < 2 ^ 32 := by
      have hle : (p - 1) / x.1 ≤ p - 1 := Nat.div_le_self (p - 1) x.1
      omega
    rw [← modPowAux_spec 32 a p ((p - 1) / x.1) hdiv_lt]
    intro heq
    have hval := congrArg ZMod.val heq
    have hlt : modPowAux 32 a ((p - 1) / x.1) p < p :=
      modPowAux_lt 32 a ((p - 1) / x.1) p (by omega)
    have hone : (1 : ZMod p).val = 1 := by
      have h1 : ((1 : ℕ) : ZMod p).val = 1 := ZMod.val_natCast_of_lt hp
      rwa [Nat.cast_one] at h1
    rw [ZMod.val_natCast_of_lt hlt, hone] at hval
    have hne : modPowAux 32 a ((p - 1) / x.1) p ≠ 1 :=
      bne_iff_ne.mp (List.all_eq_true.mp hsub x hxfs)
    exact hne hval

private lemma prime_101 : Nat.Prime 101 :=
  prime_of_lucas_list 101 2 [(2, 2), (5, 2)] (by omega) (by norm_num) rfl
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> (dsimp only; norm_num)) rfl rfl

private lemma prime_149 : Nat.Prime 149 :=
  prime_of_lucas_list 149 2 [(2, 2), (37, 1)] (by omega) (by norm_num) rfl
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> (dsimp only; norm_num)) rfl rfl

private lemma prime_181 : Nat.Prime 181 :=
  prime_of_lucas_list 181 2 [(2, 2), (3, 2), (5, 1)] (by omega) (by norm_num) rfl
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> (dsimp only; norm_num)) rfl rfl

private lemma prime_239 : Nat.Prime 239 :=
  prime_of_lucas_list 239 7 [(2, 1), (7, 1), (17, 1)] (by omega) (by norm_num) rfl
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> (dsimp only; norm_num)) rfl rfl

private lemma prime_307 : Nat.Prime 307 :=
  prime_of_lucas_list 307 5 [(2, 1), (3, 2), (17, 1)] (by omega) (by norm_num) rfl
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> (dsimp only; norm_num)) rfl rfl

private lemma prime_937 : Nat.Prime 937 :=
  prime_of_lucas_list 937 5 [(2, 3), (3, 2), (13, 1)] (by omega) (by norm_num) rfl
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> (dsimp only; norm_num)) rfl rfl

private lemma prime_1153 : Nat.Prime 1153 :=
  prime_of_lucas_list 1153 5 [(2, 7), (3, 2)] (by omega) (by norm_num) rfl
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> (dsimp only; norm_num)) rfl rfl

private lemma prime_1559 : Nat.Prime 1559 :=
  prime_of_lucas_list 1559 19 [(2, 1), (19, 1), (41, 1)] (by omega) (by norm_num) rfl
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> (dsimp only; norm_num)) rfl rfl

private lemma prime_2969 : Nat.Prime 2969 :=
  prime_of_lucas_list 2969 3 [(2, 3), (7, 1), (53, 1)] (by omega) (by norm_num) rfl
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> (dsimp only; norm_num)) rfl rfl

private lemma prime_3119 : Nat.Prime 3119 :=
  prime_of_lucas_list 3119 7 [(2, 1), (1559, 1)] (by omega) (by norm_num) rfl
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · dsimp only; norm_num
        · exact prime_1559) rfl rfl

private lemma prime_6689 : Nat.Prime 6689 :=
  prime_of_lucas_list 6689 3 [(2, 5), (11, 1), (19, 1)] (by omega) (by norm_num) rfl
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> (dsimp only; norm_num)) rfl rfl

private lemma prime_8179 : Nat.Prime 8179 :=
  prime_of_lucas_list 8179 2 [(2, 1), (3, 1), (29, 1), (47, 1)] (by omega) (by norm_num) rfl
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> (dsimp only; norm_num)) rfl rfl

private lemma prime_16633 : Nat.Prime 16633 :=
  prime_of_lucas_list 16633 15 [(2, 3), (3, 3), (7, 1), (11, 1)] (by omega) (by norm_num) rfl
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> (dsimp only; norm_num)) rfl rfl

private lemma prime_21061 : Nat.Prime 21061 :=
  prime_of_lucas_list 21061 7 [(2, 2), (3, 4), (5, 1), (13, 1)] (by omega) (by norm_num) rfl
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> (dsimp only; norm_num)) rfl rfl

private lemma prime_112919 : Nat.Prime 112919 :=
  prime_of_lucas_list 112919 7 [(2, 1), (13, 1), (43, 1), (101, 1)] (by omega) (by norm_num) rfl
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · dsimp only; norm_num
        · dsimp only; norm_num
        · dsimp only; norm_num
        · exact prime_101) rfl rfl

private lemma prime_114479 : Nat.Prime 114479 :=
  prime_of_lucas_list 114479 7 [(2, 1), (7, 1), (13, 1), (17, 1), (37, 1)]
    (by omega) (by norm_num) rfl
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> (dsimp only; norm_num)) rfl rfl

private lemma prime_222269 : Nat.Prime 222269 :=
  prime_of_lucas_list 222269 2 [(2, 2), (181, 1), (307, 1)] (by omega) (by norm_num) rfl
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · dsimp only; norm_num
        · exact prime_181
        · exact prime_307) rfl rfl

private lemma prime_225839 : Nat.Prime 225839 :=
  prime_of_lucas_list 225839 11 [(2, 1), (112919, 1)] (by omega) (by norm_num) rfl
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · dsimp only; norm_num
        · exact prime_112919) rfl rfl

private lemma prime_225989 : Nat.Prime 225989 :=
  prime_of_lucas_list 225989 14 [(2, 2), (7, 2), (1153, 1)] (by omega) (by norm_num) rfl
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · dsimp only; norm_num
        · dsimp only; norm_num
        · exact prime_1153) rfl rfl

set_option maxRecDepth 20000 in
private lemma prime_670961339 : Nat.Prime 670961339 :=
  prime_of_lucas_list 670961339 2 [(2, 1), (17, 1), (937, 1), (21061, 1)]
    (by omega) (by norm_num) (by decide +kernel)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · dsimp only; norm_num
        · dsimp only; norm_num
        · exact prime_937
        · exact prime_21061) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private lemma prime_704391839 : Nat.Prime 704391839 :=
  prime_of_lucas_list 704391839 7 [(2, 1), (17, 2), (149, 1), (8179, 1)]
    (by omega) (by norm_num) (by decide +kernel)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · dsimp only; norm_num
        · dsimp only; norm_num
        · exact prime_149
        · exact prime_8179) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private lemma prime_1486757339 : Nat.Prime 1486757339 :=
  prime_of_lucas_list 1486757339 2 [(2, 1), (11, 1), (17, 1), (239, 1), (16633, 1)]
    (by omega) (by norm_num) (by decide +kernel)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · dsimp only; norm_num
        · dsimp only; norm_num
        · dsimp only; norm_num
        · exact prime_239
        · exact prime_16633) (by decide +kernel) (by decide +kernel)

theorem OMA.solution : OMA.R_oeis_a327977_R2.H1 := by
  have hnot1 : (670961339 : ℕ) ∉ ({704391839, 1486757339} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hnot2 : (704391839 : ℕ) ∉ ({1486757339} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    omega
  have hcard : 3 ≤ ({670961339, 704391839, 1486757339} : Finset ℕ).card := by
    rw [Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2,
      Finset.card_singleton]
  refine ⟨prime_114479, {670961339, 704391839, 1486757339}, hcard, ?_⟩
  intro q hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl
  · exact ⟨by omega, by norm_num, prime_670961339, 2969, 225989, prime_2969, prime_225989,
      by omega, by norm_num⟩
  · exact ⟨by omega, by norm_num, prime_704391839, 3119, 225839, prime_3119, prime_225839,
      by omega, by norm_num⟩
  · exact ⟨by omega, by norm_num, prime_1486757339, 6689, 222269, prime_6689, prime_222269,
      by omega, by norm_num⟩
