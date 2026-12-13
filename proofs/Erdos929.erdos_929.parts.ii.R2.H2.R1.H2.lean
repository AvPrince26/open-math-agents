import OMAReductions.R_Erdos929_erdos_929_parts_ii_R2_H2_R1

/-! A factorial estimate for the sieve and a uniform count of complete periods. -/

open Filter Finset
open scoped Classical

private theorem localBound (m x A p : ℕ) (ha : Real.exp (8 * m) ≤ A)
    (hp : p ∈ x.factorial.primeFactors) :
    2 * (m : ℝ) * x * (Real.log p - Real.log ((p - 1 : ℕ) : ℝ)) ≤
      (x.factorial.factorization p : ℝ) * Real.log p +
      (if p < A then 2 * (m : ℝ) * x else 0) := by
  obtain ⟨pr, hd, _⟩ := Nat.mem_primeFactors.mp hp
  have px := pr.dvd_factorial.mp hd
  have pp : (2 : ℝ) ≤ p := by exact_mod_cast pr.two_le
  have hpos : (0 : ℝ) < p - 1 := by linarith
  have lp := Real.log_nonneg (show (1 : ℝ) ≤ p by linarith)
  rw [Nat.cast_sub pr.one_le, Nat.cast_one]
  have h := Real.log_le_sub_one_of_pos (show 0 < (p : ℝ) / (p - 1) by
    exact div_pos (by linarith) hpos)
  rw [Real.log_div (by linarith) hpos.ne'] at h
  have hb : Real.log p - Real.log (p - 1) ≤ 1 / (p - 1) := by
    apply h.trans
    rw [div_sub_one hpos.ne']
    exact le_of_eq (by ring)
  split
  · have hl := hb.trans (div_le_self (by norm_num) (by linarith))
    apply le_add_of_nonneg_of_le (by positivity)
    simpa using mul_le_mul_of_nonneg_left hl (show 0 ≤ 2 * (m : ℝ) * x by positivity)
  next hpa =>
    rw [add_zero]
    have hl : 8 * (m : ℝ) ≤ Real.log p := by
      exact Real.le_log_iff_exp_le (by linarith) |>.mpr
        (ha.trans (by exact_mod_cast le_of_not_gt hpa))
    have hv : x / p ≤ x.factorial.factorization p := by
      rw [Nat.factorization_factorial pr (show Nat.log p x < Nat.log p x + 2 by omega)]
      simpa using (single_le_sum (f := fun i => x / p ^ i) (fun _ _ => Nat.zero_le _)
        (show 1 ∈ Ico 1 (Nat.log p x + 2) by simp))
    have hx : x ≤ 2 * (x.factorial.factorization p) * p := by
      have hq : 1 ≤ x / p := (Nat.le_div_iff_mul_le pr.pos).mpr (by simpa)
      have hh := Nat.mul_le_mul_right p (show x / p + 1 ≤ 2 * x.factorial.factorization p by omega)
      rw [add_mul, one_mul, mul_comm (x / p)] at hh
      have := Nat.mod_add_div x p
      have := Nat.mod_lt x pr.pos
      omega
    have hr : (x : ℝ) ≤ 2 * (x.factorial.factorization p : ℝ) * p := by exact_mod_cast hx
    calc
      _ ≤ 2 * (m : ℝ) * x * (1 / (p - 1)) := by gcongr
      _ ≤ (x.factorial.factorization p : ℝ) * (8 * m) := by
        rw [← mul_div_assoc, mul_one, div_le_iff₀ hpos]
        have hh : (x : ℝ) ≤ 4 * x.factorial.factorization p * (p - 1 : ℝ) := by
          nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (x.factorial.factorization p))
            (sub_nonneg.mpr pp)]
        nlinarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) m)]
      _ ≤ _ := by gcongr

private theorem densityBound (m t A : ℕ) (hm : 0 < m) (ht : 0 < t)
    (ha : Real.exp (8 * m) ≤ A) (hl : 2 * (A + Real.log 4) ≤ Real.log t) :
    4 * (t ^ m).factorial ≤ t * (t ^ m).factorial.totient := by
  let x := t ^ m
  let N := x.factorial
  let s := N.primeFactors
  have hn : 0 < N := Nat.factorial_pos _
  have htN := Nat.totient_pos.mpr hn
  have hp : ∀ p ∈ s, (p : ℝ) ≠ 0 := fun p h =>
    Nat.cast_ne_zero.mpr (Nat.pos_of_mem_primeFactors h).ne'
  have hp' : ∀ p ∈ s, ((p - 1 : ℕ) : ℝ) ≠ 0 := by
    intro p h
    have := (Nat.prime_of_mem_primeFactors h).two_le
    exact Nat.cast_ne_zero.mpr (by omega)
  have he := congrArg (fun a : ℕ => Real.log a) (Nat.totient_mul_prod_primeFactors N)
  simp only [Nat.cast_mul, Nat.cast_prod] at he
  rw [Real.log_mul (by positivity) (prod_ne_zero_iff.mpr hp),
    Real.log_mul (by positivity) (prod_ne_zero_iff.mpr hp'),
    Real.log_prod hp, Real.log_prod hp'] at he
  have hf := congrArg (fun a : ℕ => Real.log a) (Nat.prod_primeFactors_pow_factorization hn.ne')
  simp only [Nat.cast_prod, Nat.cast_pow] at hf
  rw [Real.log_prod (fun p h => pow_ne_zero _ (hp p h))] at hf
  simp only [Real.log_pow] at hf
  let C : ℝ := 2 * m * x
  have hc : 0 < C := by unfold C x; positivity
  have hs := sum_le_sum (s := s) (fun p h => localBound m x A p ha h)
  change ∑ p ∈ s, C * (Real.log p - Real.log ((p - 1 : ℕ) : ℝ)) ≤
    ∑ p ∈ s, ((N.factorization p : ℝ) * Real.log p + if p < A then C else 0) at hs
  rw [← mul_sum, sum_sub_distrib, sum_add_distrib, ← hf, ← sum_filter, sum_const,
    nsmul_eq_mul] at hs
  have hcard : ((s.filter (· < A)).card : ℝ) ≤ A := by
    exact_mod_cast (show (s.filter (· < A)).card ≤ A from
      (card_le_card (show s.filter (· < A) ⊆ range A from
        fun p h => mem_range.mpr (mem_filter.mp h).2)).trans_eq (card_range _))
  have hN : Real.log N ≤ (x : ℝ) * (m * Real.log t) := by
    have h := Real.log_le_log (show (0 : ℝ) < N by positivity)
      (show (N : ℝ) ≤ (x : ℝ) ^ x by exact_mod_cast Nat.factorial_le_pow x)
    rw [Real.log_pow] at h
    simpa only [x, Nat.cast_pow, Real.log_pow] using h
  have hd : Real.log N - Real.log N.totient ≤ Real.log t / 2 + A := by
    apply le_of_mul_le_mul_left _ hc
    rw [show Real.log N - Real.log N.totient =
      (∑ p ∈ s, Real.log p) - ∑ p ∈ s, Real.log ((p - 1 : ℕ) : ℝ) by unfold s; linarith]
    refine hs.trans ((add_le_add hN (mul_le_mul_of_nonneg_right hcard hc.le)).trans ?_)
    unfold C
    exact le_of_eq (by ring)
  change 4 * N ≤ t * N.totient
  suffices (4 : ℝ) * N ≤ t * (N.totient : ℝ) by exact_mod_cast this
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  linarith

theorem OMA.solution : OMA.R_Erdos929_erdos_929_parts_ii_R2_H2_R1.H2 := by
  intro m hm
  obtain ⟨A, ha⟩ := exists_nat_gt (Real.exp (8 * m))
  filter_upwards [eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (2 * ((A : ℝ) + Real.log 4)))] with t ht hl
  have hd := densityBound m t A hm ht ha.le hl
  let N := (t ^ m).factorial
  have hn : 0 < N := Nat.factorial_pos _
  filter_upwards [eventually_ge_atTop (4 * N)] with k hk n
  let q := k / N - 1
  have hq : 4 ≤ k / N := (Nat.le_div_iff_mul_le hn).mpr hk
  have h1 : (q + 1) * N ≤ k := by
    rw [show q + 1 = k / N by unfold q; omega]
    exact Nat.div_mul_le_self _ _
  have h2 : k ≤ q * (4 * N) := by
    have h := Nat.mul_le_mul_right N (show k / N + 1 ≤ q * 4 by unfold q; omega)
    rw [add_mul, one_mul, mul_comm (k / N), mul_assoc q] at h
    have := Nat.mod_add_div k N
    have := Nat.mod_lt k hn
    omega
  let d := N - n % N
  have hmod := Nat.mod_lt n hn
  have dd : 0 < d := by unfold d; omega
  have dn : d ≤ N := Nat.sub_le _ _
  let R := (range N).filter fun r => N.Coprime r
  have bounds : ∀ a ∈ range q ×ˢ R, a.1 < q ∧ a.2 < N ∧ N.Coprime a.2 := by
    simp [R]
  refine le_trans h2 ?_
  calc
    _ ≤ q * (t * N.totient) := Nat.mul_le_mul_left _ hd
    _ = t * (range q ×ˢ R).card := by rw [card_product, card_range, mul_left_comm]; rfl
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      apply card_le_card_of_injOn (fun a => d + a.1 * N + a.2)
      · intro a h
        obtain ⟨hi, hr, hc⟩ := bounds a h
        apply mem_filter.mpr
        constructor
        · apply mem_Icc.mpr
          have hh := Nat.mul_le_mul_right N (show a.1 + 1 ≤ q from hi)
          rw [add_mul, one_mul] at hh h1
          change 1 ≤ d + a.1 * N + a.2 ∧ d + a.1 * N + a.2 ≤ k
          constructor <;> omega
        · rintro ⟨p, hp, hx, hdv⟩
          have hpN : p ∣ N := hp.dvd_factorial.mpr hx
          apply hp.coprime_iff_not_dvd.mp (hc.of_dvd_left hpN)
          have he : n + d = N * (n / N + 1) := by
            rw [mul_add, mul_one]
            have := Nat.mod_add_div n N
            unfold d
            omega
          rw [← add_assoc, ← add_assoc, he] at hdv
          exact (Nat.dvd_add_right (dvd_add (dvd_mul_of_dvd_left hpN _)
            (dvd_mul_of_dvd_right hpN _))).mp hdv
      · intro a ha b hb he
        obtain ⟨_, ar, _⟩ := bounds a ha
        obtain ⟨_, br, _⟩ := bounds b hb
        change d + a.1 * N + a.2 = d + b.1 * N + b.2 at he
        have eq : a.1 = b.1 := by
          rcases lt_trichotomy a.1 b.1 with h | h | h
          · have := Nat.mul_le_mul_right N (Nat.succ_le_of_lt h)
            rw [Nat.succ_mul] at this
            omega
          · exact h
          · have := Nat.mul_le_mul_right N (Nat.succ_le_of_lt h)
            rw [Nat.succ_mul] at this
            omega
        rw [eq] at he
        exact Prod.ext eq (by omega)
