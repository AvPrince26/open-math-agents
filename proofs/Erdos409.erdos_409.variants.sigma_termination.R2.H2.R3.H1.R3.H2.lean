import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H1_R3

/-!
# Proof of Erdos409.erdos_409.variants.sigma_termination.R2.H2.R3.H1.R3.H2

For every `k ≥ 1`, let `B k` be the primes in `(2^k, 2^(k+1)]`. Using `primorial_add_le` with
`m = n = 2^k` and `Nat.choose_le_two_pow`, we have
`(2^k)^(B k).card ≤ ∏ p ∈ B k, p ≤ (2^(k+1)).choose (2^k) ≤ 2^(2^(k+1))`, hence
`k * (B k).card ≤ 2^(k+1)` and `∑ p ∈ B k, 1 / (p - 1) ≤ 2 / k` (since every odd prime in `B k`
satisfies `2^k ≤ p - 1` and `Nat.log 2 p = k`).

For the first bound, `Nat.nthRoot 4 k + 1 ≤ 2 * k` for `k ≥ 1`, so each dyadic block contributes
at most `4`, giving `∑ p ≤ 2 + 4 * Nat.log 2 N ≤ 6 * Nat.log 2 N ≤ (6 / Real.log 2) * Real.log N`.

For the second bound, grouping `k ∈ [1, K]` by `m = Nat.nthRoot 4 k ∈ [1, Nat.nthRoot 4 K]` puts
`k ∈ [m^4, (m+1)^4)` (at most `15 * m^3` integers), so block `m` contributes at most
`2 * 15 * m^3 / (m^4 * (m + 1)) = 30 * (1 / m - 1 / (m + 1))`, which telescopes to at most `30`.
Taking `A = max (6 / Real.log 2) 31` closes both inequalities.
-/

namespace OMA.P_Erdos409_R3_H2

open Finset Real

private def dyadicPrimes (k : ℕ) : Finset ℕ :=
  (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ)
    (hf : ∀ a ∈ s, ∀ b ∈ t a, 0 ≤ f b) :
    (∑ b ∈ s.biUnion t, f b) ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hu : (∑ b ∈ t a ∪ s.biUnion t, f b) ≤ (∑ b ∈ t a, f b) + ∑ b ∈ s.biUnion t, f b := by
      have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hnon : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b :=
        Finset.sum_nonneg (fun b hb => hf a (Finset.mem_insert_self a s) b (Finset.mem_inter.mp hb).1)
      linarith
    have ih' := ih (fun a' ha' => hf a' (Finset.mem_insert_of_mem ha'))
    linarith

private lemma primesLE_two_pow_succ_eq (k : ℕ) :
    (2 ^ (k + 1)).primesLE = (2 ^ k).primesLE ∪ dyadicPrimes k := by
  ext p
  simp only [Nat.mem_primesLE, Finset.mem_union, dyadicPrimes, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨hle, hp⟩
    by_cases h : p ≤ 2 ^ k
    · exact Or.inl ⟨h, hp⟩
    · exact Or.inr ⟨⟨by omega, hle⟩, hp⟩
  · rintro (⟨hle, hp⟩ | ⟨⟨_, hle⟩, hp⟩)
    · have : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)
      exact ⟨hle.trans this, hp⟩
    · exact ⟨hle, hp⟩

private lemma primesLE_disjoint_dyadic (k : ℕ) :
    Disjoint (2 ^ k).primesLE (dyadicPrimes k) := by
  rw [Finset.disjoint_left]
  intro p h1 h2
  simp only [Nat.mem_primesLE] at h1
  simp only [dyadicPrimes, Finset.mem_filter, Finset.mem_Ioc] at h2
  omega

private lemma dyadic_card_bound {k : ℕ} (hk : 1 ≤ k) :
    k * (dyadicPrimes k).card ≤ 2 ^ (k + 1) := by
  have hprod_eq : primorial (2 ^ k) * (∏ p ∈ dyadicPrimes k, p) = primorial (2 ^ (k + 1)) := by
    rw [primorial_eq_prod_primesLE, primorial_eq_prod_primesLE,
      primesLE_two_pow_succ_eq, Finset.prod_union (primesLE_disjoint_dyadic k)]
  have hprim_le : primorial (2 ^ (k + 1)) ≤ primorial (2 ^ k) * (2 ^ (k + 1)).choose (2 ^ k) := by
    have h := primorial_add_le (m := 2 ^ k) (n := 2 ^ k) le_rfl
    have heq : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by ring
    rwa [heq] at h
  have hprod_le : (∏ p ∈ dyadicPrimes k, p) ≤ 2 ^ (2 ^ (k + 1)) := by
    have h1 : ∏ p ∈ dyadicPrimes k, p ≤ (2 ^ (k + 1)).choose (2 ^ k) := by
      have hpos : 0 < primorial (2 ^ k) := primorial_pos _
      rw [← hprod_eq] at hprim_le
      exact Nat.le_of_mul_le_mul_left hprim_le hpos
    exact h1.trans (Nat.choose_le_two_pow (2 ^ (k + 1)) (2 ^ k))
  have hlow : (2 ^ k) ^ (dyadicPrimes k).card ≤ ∏ p ∈ dyadicPrimes k, p := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod'
    intro p hp
    simp only [dyadicPrimes, Finset.mem_filter, Finset.mem_Ioc] at hp
    exact hp.1.1.le
  have hpow : 2 ^ (k * (dyadicPrimes k).card) ≤ 2 ^ (2 ^ (k + 1)) := by
    rw [pow_mul]
    exact hlow.trans hprod_le
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow

private lemma dyadic_recip_sum_le {k : ℕ} (hk : 1 ≤ k) :
    (∑ p ∈ dyadicPrimes k, (1 : ℝ) / ((p : ℝ) - 1)) ≤ 2 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hterm : ∀ p ∈ dyadicPrimes k, (1 : ℝ) / ((p : ℝ) - 1) ≤ (1 : ℝ) / (2 : ℝ) ^ k := by
    intro p hp
    simp only [dyadicPrimes, Finset.mem_filter, Finset.mem_Ioc] at hp
    have hp_ge : 2 ^ k + 1 ≤ p := by omega
    have hpr : (2 : ℝ) ^ k ≤ (p : ℝ) - 1 := by
      have : ((2 ^ k + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge
      push_cast at this
      linarith
    exact one_div_le_one_div_of_le h2k_pos hpr
  have h1 : (∑ p ∈ dyadicPrimes k, (1 : ℝ) / ((p : ℝ) - 1)) ≤
      ((dyadicPrimes k).card : ℝ) / (2 : ℝ) ^ k := by
    calc (∑ p ∈ dyadicPrimes k, (1 : ℝ) / ((p : ℝ) - 1))
        ≤ ∑ _p ∈ dyadicPrimes k, (1 : ℝ) / (2 : ℝ) ^ k := Finset.sum_le_sum hterm
      _ = ((dyadicPrimes k).card : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ k) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = ((dyadicPrimes k).card : ℝ) / (2 : ℝ) ^ k := by ring
  have hcb : (k : ℝ) * ((dyadicPrimes k).card : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
    exact_mod_cast dyadic_card_bound hk
  have h2 : ((dyadicPrimes k).card : ℝ) / (2 : ℝ) ^ k ≤ 2 / (k : ℝ) := by
    rw [div_le_div_iff₀ h2k_pos hk_pos]
    calc ((dyadicPrimes k).card : ℝ) * (k : ℝ)
        = (k : ℝ) * ((dyadicPrimes k).card : ℝ) := mul_comm _ _
      _ ≤ (2 : ℝ) ^ (k + 1) := hcb
      _ = 2 * (2 : ℝ) ^ k := by rw [pow_succ]; ring
  exact h1.trans h2

private lemma log2_eq_of_mem_dyadic {k p : ℕ} (hk : 1 ≤ k) (hp : p ∈ dyadicPrimes k) :
    Nat.log 2 p = k := by
  simp only [dyadicPrimes, Finset.mem_filter, Finset.mem_Ioc] at hp
  have hp_lt : p < 2 ^ (k + 1) := by
    by_contra hge
    have heq : p = 2 ^ (k + 1) := by omega
    rw [heq] at hp
    have := Nat.Prime.eq_one_or_self_of_dvd hp.2 2 (dvd_pow_self 2 (by omega))
    have hpow : 4 ≤ 2 ^ (k + 1) := by
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show 2 ≤ k + 1 by omega)
      norm_num at this
      exact this
    omega
  exact Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩) |>.mpr ⟨hp.1.1.le, hp_lt⟩

private lemma primesLE_subset_union {N : ℕ} (_hN : 2 ≤ N) :
    N.primesLE ⊆ {2} ∪ (Finset.Icc 1 (Nat.log 2 N)).biUnion dyadicPrimes := by
  intro p hp
  rw [Nat.mem_primesLE] at hp
  by_cases h2 : p = 2
  · subst h2; simp
  · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ?_)
    have hp_ge : 3 ≤ p := by
      have := hp.2.two_le
      omega
    refine ⟨Nat.log 2 p, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Nat.le_log_of_pow_le (by norm_num) (by omega)
    · exact Nat.log_mono_right hp.1
    · simp only [dyadicPrimes, Finset.mem_filter, Finset.mem_Ioc]
      have hlo : 2 ^ Nat.log 2 p ≤ p := Nat.pow_log_le_self 2 (by omega)
      have hne : 2 ^ Nat.log 2 p ≠ p := by
        intro heq
        have hk : 1 ≤ Nat.log 2 p := Nat.le_log_of_pow_le (by norm_num) (by omega)
        have h2d : 2 ∣ p := by rw [← heq]; exact dvd_pow_self 2 (by omega)
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.2).mp h2d
        exact h2 this.symm
      have hhi : p < 2 ^ (Nat.log 2 p + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
      exact ⟨⟨lt_of_le_of_ne hlo hne, hhi.le⟩, hp.2⟩

private lemma sum_primesLE_le_dyadic {N : ℕ} (hN : 2 ≤ N) (g : ℕ → ℝ)
    (hg : ∀ n, 0 ≤ g n) :
    (∑ p ∈ N.primesLE, g (Nat.log 2 p) / ((p : ℝ) - 1)) ≤
      g 1 + ∑ k ∈ Finset.Icc 1 (Nat.log 2 N), g k * (2 / (k : ℝ)) := by
  have hsub := primesLE_subset_union hN
  have hnonneg : ∀ p ∈ {2} ∪ (Finset.Icc 1 (Nat.log 2 N)).biUnion dyadicPrimes,
      0 ≤ g (Nat.log 2 p) / ((p : ℝ) - 1) := by
    intro p hp
    apply div_nonneg (hg _)
    rcases Finset.mem_union.mp hp with hp2 | hpb
    · simp at hp2; subst hp2; norm_num
    · obtain ⟨k, hk, hpk⟩ := Finset.mem_biUnion.mp hpb
      simp only [dyadicPrimes, Finset.mem_filter, Finset.mem_Ioc] at hpk
      have : (2 : ℝ) ≤ (p : ℝ) := by
        have hk1 := (Finset.mem_Icc.mp hk).1
        have : 2 ≤ 2 ^ k := by
          have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hk1
          simpa using this
        have : 2 ≤ p := by omega
        exact_mod_cast this
      linarith
  have hstep1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => hnonneg p hp)
  have hdisj_two : Disjoint ({2} : Finset ℕ) ((Finset.Icc 1 (Nat.log 2 N)).biUnion dyadicPrimes) := by
    rw [Finset.disjoint_left]
    intro p hp2 hpb
    simp only [Finset.mem_singleton] at hp2
    subst hp2
    obtain ⟨k, hk, hpk⟩ := Finset.mem_biUnion.mp hpb
    simp only [dyadicPrimes, Finset.mem_filter, Finset.mem_Ioc] at hpk
    have hk1 := (Finset.mem_Icc.mp hk).1
    have : 2 ≤ 2 ^ k := by
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hk1
      simpa using this
    omega
  rw [Finset.sum_union hdisj_two, Finset.sum_singleton] at hstep1
  have h2val : g (Nat.log 2 2) / (((2 : ℕ) : ℝ) - 1) = g 1 := by
    have : Nat.log 2 2 = 1 := by norm_num
    rw [this]; norm_num
  rw [h2val] at hstep1
  have hbi_le :
      (∑ p ∈ (Finset.Icc 1 (Nat.log 2 N)).biUnion dyadicPrimes, g (Nat.log 2 p) / ((p : ℝ) - 1)) ≤
        ∑ k ∈ Finset.Icc 1 (Nat.log 2 N), ∑ p ∈ dyadicPrimes k, g (Nat.log 2 p) / ((p : ℝ) - 1) :=
    sum_biUnion_le_of_nonneg (Finset.Icc 1 (Nat.log 2 N)) dyadicPrimes
      (fun p => g (Nat.log 2 p) / ((p : ℝ) - 1))
      (fun k hk p hpk => by
        simp only [dyadicPrimes, Finset.mem_filter, Finset.mem_Ioc] at hpk
        have hk1 := (Finset.mem_Icc.mp hk).1
        have hp2 : 2 ≤ p := by
          have : 2 ≤ 2 ^ k := by
            have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hk1
            simpa using this
          omega
        apply div_nonneg (hg _)
        have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
        linarith)
  have hblocks :
      (∑ k ∈ Finset.Icc 1 (Nat.log 2 N), ∑ p ∈ dyadicPrimes k, g (Nat.log 2 p) / ((p : ℝ) - 1)) ≤
        ∑ k ∈ Finset.Icc 1 (Nat.log 2 N), g k * (2 / (k : ℝ)) := by
    apply Finset.sum_le_sum
    intro k hk
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hcongr : (∑ p ∈ dyadicPrimes k, g (Nat.log 2 p) / ((p : ℝ) - 1)) =
        g k * ∑ p ∈ dyadicPrimes k, (1 : ℝ) / ((p : ℝ) - 1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      rw [log2_eq_of_mem_dyadic hk1 hp]
      ring
    rw [hcongr]
    exact mul_le_mul_of_nonneg_left (dyadic_recip_sum_le hk1) (hg k)
  linarith

private lemma nthRoot4_le_self (k : ℕ) : Nat.nthRoot 4 k ≤ k := by
  have h := Nat.pow_nthRoot_le (n := 4) (a := k) (.inl (by decide : 4 ≠ 0))
  set m := Nat.nthRoot 4 k
  rcases m with _ | m
  · omega
  · have : m + 1 ≤ (m + 1) ^ 4 := Nat.le_self_pow (by decide : 4 ≠ 0) (m + 1)
    omega

private lemma fourth_diff_le (m : ℕ) (hm : 1 ≤ m) :
    (m + 1) ^ 4 - m ^ 4 ≤ 15 * m ^ 3 := by
  have h1 : (m + 1) ^ 4 = m ^ 4 + (4 * m ^ 3 + 6 * m ^ 2 + 4 * m + 1) := by ring
  rw [h1, Nat.add_sub_cancel_left]
  nlinarith [sq_nonneg m]

private lemma sum_inv_mul_succ_le (M : ℕ) :
    (∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / ((m : ℝ) * ((m : ℝ) + 1))) ≤ 1 := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have htel : ∀ n : ℕ,
        (∑ m ∈ Finset.Icc 1 n, (1 : ℝ) / ((m : ℝ) * ((m : ℝ) + 1))) = 1 - 1 / ((n : ℝ) + 1) := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn =>
        have hI : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hI, Finset.sum_insert (by simp), ihn]
        have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
        have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
        push_cast
        field_simp
        ring
    rw [htel (M + 1)]
    have : (0 : ℝ) ≤ 1 / (((M + 1 : ℕ) : ℝ) + 1) := by positivity
    linarith

private lemma sum_k_inv_nthRoot4_le (K : ℕ) :
    (∑ k ∈ Finset.Icc 1 K, (2 : ℝ) / ((k : ℝ) * ((Nat.nthRoot 4 k + 1 : ℕ) : ℝ))) ≤ 30 := by
  set M := Nat.nthRoot 4 K
  have hsub : Finset.Icc 1 K ⊆ (Finset.Icc 1 M).biUnion (fun m => Finset.Ico (m ^ 4) ((m + 1) ^ 4)) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    refine Finset.mem_biUnion.mpr ⟨Nat.nthRoot 4 k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, Finset.mem_Ico.mpr ⟨?_, ?_⟩⟩
    · exact (Nat.le_nthRoot_iff (by decide : 4 ≠ 0)).mpr (by norm_num; exact hk.1)
    · exact (Nat.le_nthRoot_iff (by decide : 4 ≠ 0)).mpr
        ((Nat.pow_nthRoot_le (.inl (by decide : 4 ≠ 0))).trans hk.2)
    · exact Nat.pow_nthRoot_le (.inl (by decide : 4 ≠ 0))
    · by_contra hge
      push Not at hge
      have := (Nat.le_nthRoot_iff (by decide : 4 ≠ 0)).mpr hge
      omega
  have hnonneg : ∀ k : ℕ, (0 : ℝ) ≤ (2 : ℝ) / ((k : ℝ) * ((Nat.nthRoot 4 k + 1 : ℕ) : ℝ)) := by
    intro k; positivity
  calc (∑ k ∈ Finset.Icc 1 K, (2 : ℝ) / ((k : ℝ) * ((Nat.nthRoot 4 k + 1 : ℕ) : ℝ)))
      ≤ ∑ k ∈ (Finset.Icc 1 M).biUnion (fun m => Finset.Ico (m ^ 4) ((m + 1) ^ 4)),
          (2 : ℝ) / ((k : ℝ) * ((Nat.nthRoot 4 k + 1 : ℕ) : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hnonneg k)
    _ ≤ ∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Ico (m ^ 4) ((m + 1) ^ 4),
          (2 : ℝ) / ((k : ℝ) * ((Nat.nthRoot 4 k + 1 : ℕ) : ℝ)) :=
        sum_biUnion_le_of_nonneg (Finset.Icc 1 M) (fun m => Finset.Ico (m ^ 4) ((m + 1) ^ 4))
          (fun k => (2 : ℝ) / ((k : ℝ) * ((Nat.nthRoot 4 k + 1 : ℕ) : ℝ))) (fun _ _ k _ => hnonneg k)
    _ ≤ ∑ m ∈ Finset.Icc 1 M, (30 : ℝ) * ((1 : ℝ) / ((m : ℝ) * ((m : ℝ) + 1))) := by
        apply Finset.sum_le_sum
        intro m hm
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
        have hm4_pos : (0 : ℝ) < (m : ℝ) ^ 4 := by positivity
        have hterm : ∀ k ∈ Finset.Ico (m ^ 4) ((m + 1) ^ 4),
            (2 : ℝ) / ((k : ℝ) * ((Nat.nthRoot 4 k + 1 : ℕ) : ℝ)) ≤
              (2 : ℝ) / ((m : ℝ) ^ 4 * ((m : ℝ) + 1)) := by
          intro k hk
          rw [Finset.mem_Ico] at hk
          have hnr : Nat.nthRoot 4 k = m := by
            have hlo : m ≤ Nat.nthRoot 4 k := (Nat.le_nthRoot_iff (by decide : 4 ≠ 0)).mpr hk.1
            have hhi : ¬ m + 1 ≤ Nat.nthRoot 4 k := fun h =>
              (not_le_of_gt hk.2) ((Nat.le_nthRoot_iff (by decide : 4 ≠ 0)).mp h)
            omega
          rw [hnr]
          have hk_ge : (m : ℝ) ^ 4 ≤ (k : ℝ) := by exact_mod_cast hk.1
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
          push_cast
          exact mul_le_mul_of_nonneg_right hk_ge (by positivity)
        calc (∑ k ∈ Finset.Ico (m ^ 4) ((m + 1) ^ 4),
                (2 : ℝ) / ((k : ℝ) * ((Nat.nthRoot 4 k + 1 : ℕ) : ℝ)))
            ≤ ∑ _k ∈ Finset.Ico (m ^ 4) ((m + 1) ^ 4),
                (2 : ℝ) / ((m : ℝ) ^ 4 * ((m : ℝ) + 1)) := Finset.sum_le_sum hterm
          _ = (((m + 1) ^ 4 - m ^ 4 : ℕ) : ℝ) * ((2 : ℝ) / ((m : ℝ) ^ 4 * ((m : ℝ) + 1))) := by
                simp [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          _ ≤ (15 * (m : ℝ) ^ 3) * ((2 : ℝ) / ((m : ℝ) ^ 4 * ((m : ℝ) + 1))) := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                exact_mod_cast fourth_diff_le m hm1
          _ = (30 : ℝ) * ((1 : ℝ) / ((m : ℝ) * ((m : ℝ) + 1))) := by
                have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
                have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
                field_simp
                ring
    _ = 30 * ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / ((m : ℝ) * ((m : ℝ) + 1)) := by
        rw [← Finset.mul_sum]
    _ ≤ 30 * 1 := mul_le_mul_of_nonneg_left (sum_inv_mul_succ_le M) (by norm_num)
    _ = 30 := mul_one 30

end OMA.P_Erdos409_R3_H2

theorem OMA.solution : OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H1_R3.H2 := by
  refine ⟨max (6 / Real.log 2) 31, by positivity, ?_⟩
  intro N hN
  set K := Nat.log 2 N
  have hK1 : 1 ≤ K := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK_le_log : (K : ℝ) * Real.log 2 ≤ Real.log N := by
    have hpow : (2 : ℝ) ^ K ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have h := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow] at h
  constructor
  · have hsum := OMA.P_Erdos409_R3_H2.sum_primesLE_le_dyadic hN
      (fun k => ((Nat.nthRoot 4 k + 1 : ℕ) : ℝ)) (fun _ => by positivity)
    have h1val : ((Nat.nthRoot 4 1 + 1 : ℕ) : ℝ) = 2 := by
      have : Nat.nthRoot 4 1 = 1 := by
        have hlo : 1 ≤ Nat.nthRoot 4 1 := (Nat.le_nthRoot_iff (by decide : 4 ≠ 0)).mpr (by norm_num)
        have hhi := OMA.P_Erdos409_R3_H2.nthRoot4_le_self 1
        omega
      rw [this]; norm_num
    rw [h1val] at hsum
    have hblocks :
        (∑ k ∈ Finset.Icc 1 K, ((Nat.nthRoot 4 k + 1 : ℕ) : ℝ) * (2 / (k : ℝ))) ≤
          4 * (K : ℝ) := by
      calc (∑ k ∈ Finset.Icc 1 K, ((Nat.nthRoot 4 k + 1 : ℕ) : ℝ) * (2 / (k : ℝ)))
          ≤ ∑ _k ∈ Finset.Icc 1 K, (4 : ℝ) := by
            apply Finset.sum_le_sum
            intro k hk
            have hk1 := (Finset.mem_Icc.mp hk).1
            have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
            have hnr : Nat.nthRoot 4 k + 1 ≤ 2 * k := by
              have := OMA.P_Erdos409_R3_H2.nthRoot4_le_self k
              omega
            have hnrr : ((Nat.nthRoot 4 k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hnr
            calc ((Nat.nthRoot 4 k + 1 : ℕ) : ℝ) * (2 / (k : ℝ))
                ≤ (2 * (k : ℝ)) * (2 / (k : ℝ)) :=
                  mul_le_mul_of_nonneg_right hnrr (by positivity)
              _ = 4 := by field_simp; ring
        _ = 4 * (K : ℝ) := by simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_comm]
    have htot : (∑ p ∈ N.primesLE, ((Nat.nthRoot 4 (Nat.log 2 p) + 1 : ℕ) : ℝ) / ((p : ℝ) - 1)) ≤
        6 * (K : ℝ) := by
      have : (2 : ℝ) ≤ 2 * (K : ℝ) := by
        have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
        linarith
      linarith
    have hlog_bound : 6 * (K : ℝ) ≤ (6 / Real.log 2) * Real.log N := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
      linarith
    have hA : 6 / Real.log 2 ≤ max (6 / Real.log 2) 31 := le_max_left _ _
    have hlogN_nonneg : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    exact htot.trans (hlog_bound.trans (mul_le_mul_of_nonneg_right hA hlogN_nonneg))
  · have hsum := OMA.P_Erdos409_R3_H2.sum_primesLE_le_dyadic hN
      (fun k => (1 : ℝ) / ((Nat.nthRoot 4 k + 1 : ℕ) : ℝ)) (fun _ => by positivity)
    have hEq :
        (∑ p ∈ N.primesLE, (1 : ℝ) / (((Nat.nthRoot 4 (Nat.log 2 p) + 1 : ℕ) : ℝ) * ((p : ℝ) - 1))) =
        (∑ p ∈ N.primesLE, ((1 : ℝ) / ((Nat.nthRoot 4 (Nat.log 2 p) + 1 : ℕ) : ℝ)) / ((p : ℝ) - 1)) := by
      apply Finset.sum_congr rfl; intro p _; rw [div_div]
    rw [hEq]
    have h1val : (1 : ℝ) / ((Nat.nthRoot 4 1 + 1 : ℕ) : ℝ) = 1 / 2 := by
      have : Nat.nthRoot 4 1 = 1 := by
        have hlo : 1 ≤ Nat.nthRoot 4 1 := (Nat.le_nthRoot_iff (by decide : 4 ≠ 0)).mpr (by norm_num)
        have hhi := OMA.P_Erdos409_R3_H2.nthRoot4_le_self 1
        omega
      rw [this]; norm_num
    rw [h1val] at hsum
    have hblocks :
        (∑ k ∈ Finset.Icc 1 K, ((1 : ℝ) / ((Nat.nthRoot 4 k + 1 : ℕ) : ℝ)) * (2 / (k : ℝ))) =
          ∑ k ∈ Finset.Icc 1 K, (2 : ℝ) / ((k : ℝ) * ((Nat.nthRoot 4 k + 1 : ℕ) : ℝ)) := by
      apply Finset.sum_congr rfl; intro k _; ring
    rw [hblocks] at hsum
    have h30 := OMA.P_Erdos409_R3_H2.sum_k_inv_nthRoot4_le K
    have hA : (31 : ℝ) ≤ max (6 / Real.log 2) 31 := le_max_right _ _
    linarith
