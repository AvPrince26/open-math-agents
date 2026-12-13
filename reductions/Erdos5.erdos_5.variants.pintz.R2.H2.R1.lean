import OMAReductions.R_Erdos5_erdos_5_variants_pintz_R2

open Filter

namespace OMA.R_Erdos5_erdos_5_variants_pintz_R2_H2_R1

/-- Maynard first moment on a progression. The weights need only give
strictly more than one prime on average. No covering condition is imposed. -/
def H1 : Prop :=
  (∀ A : ℝ, 0 < A → ∃ B C : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ a : ℕ → ℕ, (∀ q, Nat.Coprime (a q) q) →
    ∑ q ∈ Finset.Icc 1 ⌊Real.sqrt x / Real.log x ^ B⌋₊,
      |∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun p => p.Prime ∧ p % q = a q % q),
          Real.log p - x / (Nat.totient q : ℝ)| ≤ C * x / Real.log x ^ A) →
  ∃ m : ℕ, ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
    ∃ᶠ N : ℕ in atTop, ∃ z : ℕ, ∀ (h : Fin m → ℕ) (a : ℕ → ℕ),
      (StrictMono h ∧ (∀ i, (h i : ℝ) ≤ Real.log N) ∧
        (∀ p : ℕ, p.Prime → ∃ b : ℕ, ∀ i, ¬ p ∣ b + h i) ∧
        (∀ i j, i < j → ∀ p : ℕ, p.Prime → p ∣ h j - h i → (p : ℝ) ≤ c * Real.log N) ∧
        (∀ p : ℕ, (Nat.Prime p ∧ (p : ℝ) ≤ c * Real.log N ∧ p ≠ z) → ∀ i, ¬ p ∣ a p + h i)) →
      ∃ w : ℕ → ℝ, (∀ n, 0 ≤ w n) ∧
        (∀ n, 0 < w n → ∀ p : ℕ, (Nat.Prime p ∧ (p : ℝ) ≤ c * Real.log N ∧ p ≠ z) → n ≡ a p [MOD p]) ∧
        (∑ n ∈ Finset.Icc N (2*N), w n) <
          ∑ n ∈ Finset.Icc N (2*N), w n * ((Finset.univ.filter (fun i => (n + h i).Prime)).card : ℝ)

/-- Finite covering with prescribed survivors. Only small prime divisibility
is involved, with no assertion of primality at a translate. -/
def H2 : Prop :=
  ∀ (m : ℕ) (c : ℝ), 0 < c → c ≤ 1 →
  ∀ β : Fin m → ℝ, (∀ i, 0 < β i ∧ β i < 1) →
    (∀ i j, i < j → 2 * β i < β j) →
    ∀ δ > (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∀ z : ℕ,
      ∃ (h : Fin m → ℕ) (a : ℕ → ℕ), (StrictMono h ∧ (∀ i, (h i : ℝ) ≤ Real.log N) ∧
        (∀ p : ℕ, p.Prime → ∃ b : ℕ, ∀ i, ¬ p ∣ b + h i) ∧
        (∀ i j, i < j → ∀ p : ℕ, p.Prime → p ∣ h j - h i → (p : ℝ) ≤ c * Real.log N) ∧
        (∀ p : ℕ, (Nat.Prime p ∧ (p : ℝ) ≤ c * Real.log N ∧ p ≠ z) → ∀ i, ¬ p ∣ a p + h i)) ∧
        (∀ i, |(h i : ℝ) / Real.log N - β i| < δ) ∧
        ∀ t : ℕ, (t : ℝ) ≤ Real.log N → (∀ i, t ≠ h i) →
          ∃ p : ℕ, (Nat.Prime p ∧ (p : ℝ) ≤ c * Real.log N ∧ p ≠ z) ∧ p ∣ a p + t

theorem main : H1 → H2 → OMA.R_Erdos5_erdos_5_variants_pintz_R2.H2 := by
  intro sieve cover bv
  obtain ⟨m, c, hc, hc1, hs⟩ := sieve bv
  refine ⟨m, ?_⟩
  intro β hb hl ε he X
  have ht : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N, ⟨z, hz⟩, hcov, hX, hN, hbig⟩ :=
    (hs.and_eventually ((cover m c hc hc1 β hb hl (ε/2) (by positivity)).and
      ((eventually_ge_atTop X).and ((eventually_ge_atTop 2).and
        (ht.eventually (eventually_gt_atTop (Real.log 2 / (ε/2)))))))).exists
  obtain ⟨h, a, hcomp, happ, hdiv⟩ := hcov z
  obtain ⟨w, hw, hres, hsum⟩ := hz h a hcomp
  obtain ⟨n, hn, hgain⟩ : ∃ n ∈ Finset.Icc N (2*N),
      w n < w n * ((Finset.univ.filter (fun i => (n + h i).Prime)).card : ℝ) := by
    by_contra! hle
    exact (not_lt_of_ge (Finset.sum_le_sum hle)) hsum
  have hwpos : 0 < w n := by
    by_contra! hle
    rw [le_antisymm hle (hw n), zero_mul] at hgain
    exact lt_irrefl _ hgain
  have hcard : 1 < (Finset.univ.filter (fun i => (n + h i).Prime)).card := by
    have hreal : (1 : ℝ) < (Finset.univ.filter (fun i => (n + h i).Prime)).card := by
      exact lt_of_mul_lt_mul_left (by rwa [mul_one]) (hw n)
    exact_mod_cast hreal
  obtain ⟨hnl, hnu⟩ := Finset.mem_Icc.mp hn
  have hNr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hL := Real.log_pos hNr
  refine ⟨n, hX.trans hnl, h, hcomp.1, ?_, ?_, ?_⟩
  · intro i
    have lo := Real.log_le_log (by linarith : (0 : ℝ) < N)
      (show (N : ℝ) ≤ n by exact_mod_cast hnl)
    have hi := Real.log_le_log (by exact_mod_cast (show 0 < n by omega) : (0 : ℝ) < n)
      (show (n : ℝ) ≤ 2 * N by exact_mod_cast hnu)
    rw [Real.log_mul (by norm_num) (by linarith)] at hi
    have hsmall := (div_lt_iff₀ (by positivity : 0 < ε/2)).mp hbig
    obtain ⟨ha, hb'⟩ := abs_lt.mp (happ i)
    have ha' := (lt_div_iff₀ hL).mp (show β i - ε/2 < (h i : ℝ) / Real.log N by linarith)
    have hb'' := (div_lt_iff₀ hL).mp (show (h i : ℝ) / Real.log N < β i + ε/2 by linarith)
    have hnpos := hL.trans_le lo
    obtain ⟨bi, bi'⟩ := hb i
    rw [abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ hnpos, div_lt_iff₀ hnpos]
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr bi'.le)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr lo) bi.le]
  · intro i j _ t _ htj hoff hp
    obtain ⟨p, hu, hd⟩ := hdiv t
      ((show (t : ℝ) ≤ h j by exact_mod_cast htj.le).trans (hcomp.2.1 j)) hoff
    have hd' : p ∣ n + t := Nat.modEq_zero_iff_dvd.mp
      (((hres n hwpos p hu).add_right t).trans hd.modEq_zero_nat)
    have hpN : (p : ℝ) < N := by
      have := mul_le_mul_of_nonneg_right hc1 hL.le
      linarith [hu.2.1, Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < N)]
    have hpN' : p < N := by exact_mod_cast hpN
    have := hu.1.two_le
    rcases hp.eq_one_or_self_of_dvd p hd' with heq | heq <;> omega
  · obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hcard
    have pi := (Finset.mem_filter.mp hi).2
    have pj := (Finset.mem_filter.mp hj).2
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨i, j, hlt, pi, pj⟩
    · exact ⟨j, i, hgt, pj, pi⟩

end OMA.R_Erdos5_erdos_5_variants_pintz_R2_H2_R1
