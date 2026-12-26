-- Credit: @longvvy
import OMAReductions.R_oeis_a365740_R2
import Mathlib

private lemma linear_le_pow_two (q : ℕ) (hq : 8 ≤ q) : 16 * (q + 1) ≤ 2 ^ q := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    omega

private lemma self_le_pow_two_div (s : ℕ) (hs : 128 ≤ s) : s ≤ 2 ^ (s / 16) := by
  have h1 : 8 ≤ s / 16 := by omega
  have h2 : s ≤ 16 * (s / 16 + 1) := by omega
  exact h2.trans (linear_le_pow_two (s / 16) h1)

private lemma main_ineq_three (m : ℕ) (hm : 15978 ≤ m) :
    m * (2 * m) ^ 2 * (2 * m) ^ Nat.sqrt (2 * m) * 4 ^ (2 * m / 3) ≤ 4 ^ m := by
  let s := Nat.sqrt (2 * m) + 1
  have hs_lt : 2 * m < s ^ 2 := by
    rw [sq]
    exact Nat.lt_succ_sqrt (2 * m)
  have hs_sq_le : (Nat.sqrt (2 * m)) ^ 2 ≤ 2 * m := by
    rw [sq]
    exact Nat.sqrt_le (2 * m)
  have hs_ge : 179 ≤ s := by
    have h178 : 178 ≤ Nat.sqrt (2 * m) := Nat.le_sqrt.mpr (by omega)
    omega
  have hs_pow : s ≤ 2 ^ (s / 16) := self_le_pow_two_div s (by omega)
  have hexp : (s / 16) * (2 * (s + 2)) ≤ 2 * (m - 2 * m / 3) := by
    have hsub : m / 3 ≤ m - 2 * m / 3 := by omega
    have hmul : 48 * ((s / 16) * (2 * (s + 2))) ≤ 48 * (2 * (m / 3)) := by
      have hdiv : 16 * (s / 16) ≤ s := Nat.mul_div_le s 16
      have hstep1 : 48 * ((s / 16) * (2 * (s + 2))) ≤ 3 * s * (2 * (s + 2)) := by
        calc
          48 * ((s / 16) * (2 * (s + 2))) = 3 * (16 * (s / 16)) * (2 * (s + 2)) := by ring
          _ ≤ 3 * s * (2 * (s + 2)) := by gcongr
      have hstep2 : 3 * s * (2 * (s + 2)) + 64 ≤ 16 * (Nat.sqrt (2 * m)) ^ 2 := by
        have h178 : 178 ≤ Nat.sqrt (2 * m) := by omega
        have hs_eq : s = Nat.sqrt (2 * m) + 1 := rfl
        rw [hs_eq]
        nlinarith
      have hstep3 : 16 * (Nat.sqrt (2 * m)) ^ 2 ≤ 48 * (2 * (m / 3)) + 64 := by
        have hmdiv : m ≤ 3 * (m / 3) + 2 := by omega
        nlinarith
      omega
    omega
  have hleft :
      m * (2 * m) ^ 2 * (2 * m) ^ Nat.sqrt (2 * m) ≤ 4 ^ (m - 2 * m / 3) := by
    calc
      m * (2 * m) ^ 2 * (2 * m) ^ Nat.sqrt (2 * m)
          ≤ (2 * m) * (2 * m) ^ 2 * (2 * m) ^ Nat.sqrt (2 * m) := by gcongr; omega
      _ = (2 * m) ^ (3 + Nat.sqrt (2 * m)) := by
          rw [pow_add]
          ring
      _ = (2 * m) ^ (s + 2) := by
          congr 1; omega
      _ ≤ (s ^ 2) ^ (s + 2) := Nat.pow_le_pow_left hs_lt.le _
      _ = s ^ (2 * (s + 2)) := by rw [← pow_mul]
      _ ≤ (2 ^ (s / 16)) ^ (2 * (s + 2)) := Nat.pow_le_pow_left hs_pow _
      _ = 2 ^ ((s / 16) * (2 * (s + 2))) := by rw [← pow_mul]
      _ ≤ 2 ^ (2 * (m - 2 * m / 3)) := Nat.pow_le_pow_right (by norm_num) hexp
      _ = 4 ^ (m - 2 * m / 3) := by rw [pow_mul]; norm_num
  calc
    m * (2 * m) ^ 2 * (2 * m) ^ Nat.sqrt (2 * m) * 4 ^ (2 * m / 3)
        ≤ 4 ^ (m - 2 * m / 3) * 4 ^ (2 * m / 3) := Nat.mul_le_mul_right _ hleft
    _ = 4 ^ (m - 2 * m / 3 + 2 * m / 3) := by rw [← pow_add]
    _ = 4 ^ m := by congr 1; omega

private lemma centralBinom_le_with_primes (m : ℕ) (hm : 3 ≤ m) :
    m.centralBinom ≤
      (2 * m) ^ ((Finset.Ioc m (2 * m)).filter Nat.Prime).card *
        ((2 * m) ^ Nat.sqrt (2 * m) * 4 ^ (2 * m / 3)) := by
  let f : ℕ → ℕ := fun p => p ^ m.centralBinom.factorization p
  have hm_pos : 0 < m := by omega
  have hm2_pos : 1 ≤ 2 * m := by omega
  have hdisj1 : Disjoint (Finset.range (m + 1)) (Finset.Ioc m (2 * m)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_range] at hx1
    rw [Finset.mem_Ioc] at hx2
    omega
  have hunion1 : Finset.range (2 * m + 1) = Finset.range (m + 1) ∪ Finset.Ioc m (2 * m) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]
    omega
  have hdisj2 : Disjoint (Finset.range (2 * m / 3 + 1)) (Finset.Ioc (2 * m / 3) m) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_range] at hx1
    rw [Finset.mem_Ioc] at hx2
    omega
  have hunion2 : Finset.range (m + 1) = Finset.range (2 * m / 3 + 1) ∪ Finset.Ioc (2 * m / 3) m := by
    ext x
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]
    omega
  have hsplit : m.centralBinom =
      (∏ p ∈ Finset.Ioc m (2 * m), f p) *
        ((∏ p ∈ Finset.range (2 * m / 3 + 1), f p) * (∏ p ∈ Finset.Ioc (2 * m / 3) m, f p)) := by
    have hfull : (∏ p ∈ Finset.range (2 * m + 1), f p) = m.centralBinom :=
      m.prod_pow_factorization_centralBinom
    rw [← hfull, hunion1, Finset.prod_union hdisj1, hunion2, Finset.prod_union hdisj2, mul_comm]
  rw [hsplit]
  have hmid : ∏ p ∈ Finset.Ioc (2 * m / 3) m, f p = 1 := by
    refine Finset.prod_eq_one fun p hp => ?_
    rw [Finset.mem_Ioc] at hp
    dsimp only [f]
    by_cases hp_prime : p.Prime
    · have hlt : 2 * m < 3 * p := by omega
      rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul (by omega) hp.2 hlt, pow_zero]
    · rw [Nat.factorization_eq_zero_of_not_prime m.centralBinom hp_prime, pow_zero]
  rw [hmid, mul_one]
  apply Nat.mul_le_mul
  · let P := (Finset.Ioc m (2 * m)).filter Nat.Prime
    have hfilt : ∏ p ∈ Finset.Ioc m (2 * m), f p = ∏ p ∈ P, f p := by
      refine (Finset.prod_filter_of_ne fun p _ h => ?_).symm
      contrapose h
      dsimp only [f]
      rw [Nat.factorization_eq_zero_of_not_prime m.centralBinom h, pow_zero]
    rw [hfilt]
    calc
      ∏ p ∈ P, f p ≤ ∏ _p ∈ P, (2 * m) := by
        refine Finset.prod_le_prod' fun p hp => ?_
        obtain ⟨hp_mem, hp_prime⟩ := Finset.mem_filter.mp hp
        rw [Finset.mem_Ioc] at hp_mem
        have hfac : m.centralBinom.factorization p ≤ 1 :=
          Nat.factorization_choose_le_one (by nlinarith : 2 * m < p ^ 2)
        dsimp only [f]
        calc
          p ^ m.centralBinom.factorization p ≤ p ^ 1 :=
            Nat.pow_le_pow_right hp_prime.pos hfac
          _ = p := pow_one p
          _ ≤ 2 * m := hp_mem.2
      _ = (2 * m) ^ P.card := Finset.prod_const (2 * m)
  · let S := (Finset.range (2 * m / 3 + 1)).filter Nat.Prime
    have hfilt : ∏ p ∈ Finset.range (2 * m / 3 + 1), f p = ∏ p ∈ S, f p := by
      refine (Finset.prod_filter_of_ne fun p _ h => ?_).symm
      contrapose h
      dsimp only [f]
      rw [Nat.factorization_eq_zero_of_not_prime m.centralBinom h, pow_zero]
    rw [hfilt, ← Finset.prod_filter_mul_prod_filter_not S (· ≤ Nat.sqrt (2 * m))]
    apply Nat.mul_le_mul
    · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2 * m)).trans ?_
      · exact Nat.pow_factorization_choose_le (by omega)
      have hcard : (Finset.Icc 1 (Nat.sqrt (2 * m))).card = Nat.sqrt (2 * m) := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]
      rw [Finset.prod_const]
      exact Nat.pow_le_pow_right hm2_pos ((Finset.card_le_card fun x hx => by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp h1).2.one_lt.le, h2⟩).trans hcard.le)
    · refine le_trans ?_ (primorial_le_four_pow (2 * m / 3))
      refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
        refine (Nat.pow_le_pow_right (Finset.mem_filter.mp h1).2.pos ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp h2))
      refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) ?_
      exact fun p hp _ => (Finset.mem_filter.mp hp).2.one_lt.le

private lemma three_le_card_primes_Ioc (m : ℕ) (hm : 15978 ≤ m) :
    3 ≤ ((Finset.Ioc m (2 * m)).filter Nat.Prime).card := by
  by_contra hlt
  have hcard : ((Finset.Ioc m (2 * m)).filter Nat.Prime).card ≤ 2 := by omega
  have hlow : 4 ^ m < m * m.centralBinom :=
    Nat.four_pow_lt_mul_centralBinom m (by omega)
  have hcb := centralBinom_le_with_primes m (by omega)
  have hpow : (2 * m) ^ ((Finset.Ioc m (2 * m)).filter Nat.Prime).card ≤ (2 * m) ^ 2 :=
    Nat.pow_le_pow_right (by omega) hcard
  have hup : m * m.centralBinom ≤
      m * (2 * m) ^ 2 * (2 * m) ^ Nat.sqrt (2 * m) * 4 ^ (2 * m / 3) := by
    calc
      m * m.centralBinom
          ≤ m * ((2 * m) ^ ((Finset.Ioc m (2 * m)).filter Nat.Prime).card *
              ((2 * m) ^ Nat.sqrt (2 * m) * 4 ^ (2 * m / 3))) := Nat.mul_le_mul_left m hcb
      _ ≤ m * ((2 * m) ^ 2 *
              ((2 * m) ^ Nat.sqrt (2 * m) * 4 ^ (2 * m / 3))) :=
            Nat.mul_le_mul_left m (Nat.mul_le_mul_right _ hpow)
      _ = m * (2 * m) ^ 2 * (2 * m) ^ Nat.sqrt (2 * m) * 4 ^ (2 * m / 3) := by ring
  exact not_le_of_gt hlow (hup.trans (main_ineq_three m hm))

theorem OMA.solution : OMA.R_oeis_a365740_R2.H1 := by
  intro n hn T hTsub hTch hTle
  let m := n / 2
  have hm : 15978 ≤ m := by omega
  let P := (Finset.Ioc m (2 * m)).filter Nat.Prime
  have hPcard : 3 ≤ P.card := three_le_card_primes_Ioc m hm
  refine ⟨T ∪ P, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hxT | hxP
    · exact (Finset.mem_filter.mp (hTsub hxT)).1
    · have hxI := (Finset.mem_filter.mp hxP).1
      rw [Finset.mem_Ioc] at hxI
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro x hx y hy hxy
    rcases Finset.mem_union.mp hx with hxT | hxP <;>
    rcases Finset.mem_union.mp hy with hyT | hyP
    · exact hTch x hxT y hyT hxy
    · have hy_prime := (Finset.mem_filter.mp hyP).2
      have hy_gt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hyP).1).1
      have hx_le : x ≤ m := by have := hTle x hxT; omega
      rw [Nat.totient_prime hy_prime]
      exact (Nat.totient_le x).trans (by omega)
    · have hx_gt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hxP).1).1
      have hy_le : y ≤ m := by have := hTle y hyT; omega
      omega
    · have hx_prime := (Finset.mem_filter.mp hxP).2
      have hy_prime := (Finset.mem_filter.mp hyP).2
      rw [Nat.totient_prime hx_prime, Nat.totient_prime hy_prime]
      omega
  · have hdisj : Disjoint T P := by
      rw [Finset.disjoint_left]
      intro x hxT hxP
      have hx_le : x ≤ m := by have := hTle x hxT; omega
      have hx_gt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hxP).1).1
      omega
    rw [Finset.card_union_of_disjoint hdisj]
    omega
