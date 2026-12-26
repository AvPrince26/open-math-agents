import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H3_R1_H1_R1

-- Step EllipticCurveRank.RatEllipticCurve.avg_rank_lt_0885.R2.H3.R1.H3.R1.H1.R1.H1: hypothesis H1 of reduction EllipticCurveRank.RatEllipticCurve.avg_rank_lt_0885.R2.H3.R1.H3.R1.H1.R1
-- Credit: @benfavre
-- H1 := elementary lattice-point count on the positive-discriminant generic locus

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve Filter
open scoped BigOperators

namespace AvgRank885Count

private def box (M : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M)).filter fun x =>
    4 * x.1 ^ 3 ≤ M ∧ 27 * x.2 ^ 2 < 4 * x.1 ^ 3

private def sieved (Y H : ℕ) : Finset (ℕ × ℕ) :=
  (box H).filter fun x => ∀ p ∈ Nat.primesBelow Y, ¬ (p ^ 4 ∣ x.1 ∧ p ^ 6 ∣ x.2)

private def boxDiv (H d : ℕ) : Finset (ℕ × ℕ) :=
  (box H).filter fun x => d ^ 4 ∣ x.1 ∧ d ^ 6 ∣ x.2

private noncomputable def cBox : ℝ :=
  (1 / 10 : ℝ) * (2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ)

private lemma mem_box_iff {M : ℕ} {x : ℕ × ℕ} :
    x ∈ box M ↔ 1 ≤ x.1 ∧ 1 ≤ x.2 ∧ 4 * x.1 ^ 3 ≤ M ∧ 27 * x.2 ^ 2 < 4 * x.1 ^ 3 := by
  simp only [box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨h1, _⟩, ⟨h2, _⟩⟩, h3, h4⟩
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    have hx1 : x.1 ≤ M := by
      have : x.1 ≤ x.1 ^ 3 := Nat.le_self_pow (by norm_num) x.1
      omega
    have hx2 : x.2 ≤ M := by
      have : x.2 ≤ x.2 ^ 2 := Nat.le_self_pow (by norm_num) x.2
      omega
    exact ⟨⟨⟨h1, hx1⟩, ⟨h2, hx2⟩⟩, h3, h4⟩

private lemma ncard_le_two_mul_sieved (Y H : ℕ) :
    {E ∈ heightLE H | E.A ≠ 0 ∧ E.B ≠ 0 ∧ 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0}.ncard ≤
      2 * (sieved Y H).card := by
  let S : Set RatEllipticCurve :=
    {E ∈ heightLE H | E.A ≠ 0 ∧ E.B ≠ 0 ∧ 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0}
  let T : Finset (Bool × (ℕ × ℕ)) := Finset.univ ×ˢ sieved Y H
  let f : RatEllipticCurve → Bool × (ℕ × ℕ) := fun E => (decide (0 < E.B), (E.A.natAbs, E.B.natAbs))
  have hmaps : Set.MapsTo f S (T : Set (Bool × (ℕ × ℕ))) := by
    intro E hE
    rcases hE with ⟨hH, hA0, hB0, hΔ⟩
    have hA_neg : E.A < 0 := by
      by_contra h
      push Not at h
      have h1 : (0 : ℤ) ≤ E.A ^ 3 := pow_nonneg h 3
      have h2 : (0 : ℤ) ≤ E.B ^ 2 := sq_nonneg E.B
      linarith
    have hA_eq : E.A = -(E.A.natAbs : ℤ) := by
      have := Int.ofNat_natAbs_of_nonpos hA_neg.le
      linarith
    have hB_sq : (E.B.natAbs : ℤ) ^ 2 = E.B ^ 2 := by
      exact Int.natAbs_sq E.B
    have hA_pos : 1 ≤ E.A.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hA0)
    have hB_pos : 1 ≤ E.B.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hB0)
    have h4a : 4 * E.A.natAbs ^ 3 ≤ H := le_trans (le_max_left _ _) hH
    have h27b : 27 * E.B.natAbs ^ 2 < 4 * E.A.natAbs ^ 3 := by
      have hΔ' : 27 * (E.B.natAbs : ℤ) ^ 2 < 4 * (E.A.natAbs : ℤ) ^ 3 := by
        rw [hB_sq]
        have hcube : E.A ^ 3 = -((E.A.natAbs : ℤ) ^ 3) := by
          calc
            E.A ^ 3 = (-(E.A.natAbs : ℤ)) ^ 3 := congrArg (· ^ 3) hA_eq
            _ = -((E.A.natAbs : ℤ) ^ 3) := by ring
        linarith
      exact_mod_cast hΔ'
    simp only [Finset.mem_coe, T, Finset.mem_product, Finset.mem_univ, true_and,
      sieved, Finset.mem_filter, f, mem_box_iff]
    refine ⟨⟨hA_pos, hB_pos, h4a, h27b⟩, fun p hp ⟨hdA, hdB⟩ => ?_⟩
    apply E.reduced p (Nat.prime_of_mem_primesBelow hp)
    refine ⟨?_, ?_⟩
    · have : ((p ^ 4 : ℕ) : ℤ) ∣ E.A := Int.ofNat_dvd_left.mpr hdA
      simpa using this
    · have : ((p ^ 6 : ℕ) : ℤ) ∣ E.B := Int.ofNat_dvd_left.mpr hdB
      simpa using this
  have hinj : Set.InjOn f S := by
    intro E₁ hE₁ E₂ hE₂ hfeq
    have hA₁_neg : E₁.A < 0 := by
      by_contra h; push Not at h
      have := pow_nonneg h 3; have := sq_nonneg E₁.B; linarith [hE₁.2.2.2]
    have hA₂_neg : E₂.A < 0 := by
      by_contra h; push Not at h
      have := pow_nonneg h 3; have := sq_nonneg E₂.B; linarith [hE₂.2.2.2]
    have hsign : decide (0 < E₁.B) = decide (0 < E₂.B) := congrArg Prod.fst hfeq
    have hAa : E₁.A.natAbs = E₂.A.natAbs := congrArg (fun x => x.2.1) hfeq
    have hBa : E₁.B.natAbs = E₂.B.natAbs := congrArg (fun x => x.2.2) hfeq
    have hAeq : E₁.A = E₂.A := by
      have h1 := Int.ofNat_natAbs_of_nonpos hA₁_neg.le
      have h2 := Int.ofNat_natAbs_of_nonpos hA₂_neg.le
      omega
    have hBeq : E₁.B = E₂.B := by
      have hB10 := hE₁.2.2.1
      have hB20 := hE₂.2.2.1
      by_cases hpos : 0 < E₁.B
      · have hpos2 : 0 < E₂.B := by
          have : decide (0 < E₂.B) = true := hsign.symm.trans (decide_eq_true hpos)
          exact of_decide_eq_true this
        have h1 := Int.natAbs_of_nonneg hpos.le
        have h2 := Int.natAbs_of_nonneg hpos2.le
        omega
      · have hneg1 : E₁.B < 0 := lt_of_le_of_ne (not_lt.mp hpos) hB10
        have hneg2 : E₂.B < 0 := by
          have : decide (0 < E₂.B) = false := hsign.symm.trans (decide_eq_false hpos)
          exact lt_of_le_of_ne (not_lt.mp (of_decide_eq_false this)) hB20
        have h1 := Int.ofNat_natAbs_of_nonpos hneg1.le
        have h2 := Int.ofNat_natAbs_of_nonpos hneg2.le
        omega
    cases E₁
    cases E₂
    simp only at hAeq hBeq
    subst hAeq hBeq
    rfl
  have hfinT : (T : Set (Bool × (ℕ × ℕ))).Finite := Finset.finite_toSet T
  have hcard : S.ncard ≤ (T : Set (Bool × (ℕ × ℕ))).ncard := by
    rw [← hinj.ncard_image]
    exact Set.ncard_le_ncard hmaps.image_subset hfinT
  rw [Set.ncard_coe_finset] at hcard
  have hTcard : T.card = 2 * (sieved Y H).card := by
    simp [T]
  exact hcard.trans_eq hTcard

private lemma prod_primes_pow_dvd_iff {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (k m : ℕ) :
    (∏ p ∈ s, p) ^ k ∣ m ↔ ∀ p ∈ s, p ^ k ∣ m := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons p s hps ih =>
    have hp : p.Prime := hs p (Finset.mem_cons_self p s)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_cons_of_mem hq)
    have hcop : Nat.Coprime (p ^ k) ((∏ q ∈ s, q) ^ k) := by
      apply Nat.Coprime.pow
      apply Nat.Coprime.prod_right
      intro q hq
      have hne : p ≠ q := fun h => hps (h ▸ hq)
      exact (Nat.coprime_primes hp (hs' q hq)).mpr hne
    rw [Finset.prod_cons, mul_pow]
    have hmul_dvd : p ^ k * (∏ q ∈ s, q) ^ k ∣ m ↔ p ^ k ∣ m ∧ (∏ q ∈ s, q) ^ k ∣ m :=
      ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
        fun ⟨h1, h2⟩ => hcop.mul_dvd_of_dvd_of_dvd h1 h2⟩
    rw [hmul_dvd, ih hs']
    simp

private lemma sieved_card_eq_sum (Y H : ℕ) :
    ((sieved Y H).card : ℝ) =
      ∑ s ∈ (Nat.primesBelow Y).powerset,
        (-1 : ℝ) ^ s.card * ((boxDiv H (∏ p ∈ s, p)).card : ℝ) := by
  let P := Nat.primesBelow Y
  have hpoint : ∀ x ∈ box H,
      (if ∀ p ∈ P, ¬ (p ^ 4 ∣ x.1 ∧ p ^ 6 ∣ x.2) then (1 : ℝ) else 0) =
        ∑ s ∈ P.powerset, (-1 : ℝ) ^ s.card *
          (if (∏ p ∈ s, p) ^ 4 ∣ x.1 ∧ (∏ p ∈ s, p) ^ 6 ∣ x.2 then (1 : ℝ) else 0) := by
    intro x _
    have hprod : (if ∀ p ∈ P, ¬ (p ^ 4 ∣ x.1 ∧ p ^ 6 ∣ x.2) then (1 : ℝ) else 0) =
        ∏ p ∈ P, (1 + (if p ^ 4 ∣ x.1 ∧ p ^ 6 ∣ x.2 then (-1 : ℝ) else 0)) := by
      by_cases h : ∀ p ∈ P, ¬ (p ^ 4 ∣ x.1 ∧ p ^ 6 ∣ x.2)
      · rw [if_pos h]
        symm
        apply Finset.prod_eq_one
        intro p hp
        simp [h p hp]
      · rw [if_neg h]
        push Not at h
        rcases h with ⟨p, hp, hpx⟩
        symm
        apply Finset.prod_eq_zero hp
        simp [hpx]
    rw [hprod, Finset.prod_one_add]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs_prime : ∀ p ∈ s, p.Prime := fun p hp =>
      Nat.prime_of_mem_primesBelow (Finset.mem_powerset.mp hs hp)
    by_cases hall : ∀ p ∈ s, p ^ 4 ∣ x.1 ∧ p ^ 6 ∣ x.2
    · have hd4 : (∏ p ∈ s, p) ^ 4 ∣ x.1 :=
        (prod_primes_pow_dvd_iff hs_prime 4 x.1).mpr (fun p hp => (hall p hp).1)
      have hd6 : (∏ p ∈ s, p) ^ 6 ∣ x.2 :=
        (prod_primes_pow_dvd_iff hs_prime 6 x.2).mpr (fun p hp => (hall p hp).2)
      rw [if_pos ⟨hd4, hd6⟩, mul_one]
      calc
        ∏ p ∈ s, (if p ^ 4 ∣ x.1 ∧ p ^ 6 ∣ x.2 then (-1 : ℝ) else 0)
            = ∏ _p ∈ s, (-1 : ℝ) := Finset.prod_congr rfl fun p hp => if_pos (hall p hp)
        _ = (-1 : ℝ) ^ s.card := by simp
    · have hnot : ¬ ((∏ p ∈ s, p) ^ 4 ∣ x.1 ∧ (∏ p ∈ s, p) ^ 6 ∣ x.2) := by
        rintro ⟨hd4, hd6⟩
        apply hall
        intro p hp
        exact ⟨(prod_primes_pow_dvd_iff hs_prime 4 x.1).mp hd4 p hp,
          (prod_primes_pow_dvd_iff hs_prime 6 x.2).mp hd6 p hp⟩
      rw [if_neg hnot, mul_zero]
      push Not at hall
      rcases hall with ⟨p, hp, hnp⟩
      exact Finset.prod_eq_zero hp (if_neg fun ⟨h1, h2⟩ => hnp h1 h2)
  calc
    ((sieved Y H).card : ℝ)
        = ∑ x ∈ box H, (if ∀ p ∈ P, ¬ (p ^ 4 ∣ x.1 ∧ p ^ 6 ∣ x.2) then (1 : ℝ) else 0) := by
          simp [sieved, P, Finset.sum_boole]
    _ = ∑ x ∈ box H, ∑ s ∈ P.powerset, (-1 : ℝ) ^ s.card *
          (if (∏ p ∈ s, p) ^ 4 ∣ x.1 ∧ (∏ p ∈ s, p) ^ 6 ∣ x.2 then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl hpoint
    _ = ∑ s ∈ P.powerset, ∑ x ∈ box H, (-1 : ℝ) ^ s.card *
          (if (∏ p ∈ s, p) ^ 4 ∣ x.1 ∧ (∏ p ∈ s, p) ^ 6 ∣ x.2 then (1 : ℝ) else 0) :=
          Finset.sum_comm
    _ = ∑ s ∈ P.powerset, (-1 : ℝ) ^ s.card * ((boxDiv H (∏ p ∈ s, p)).card : ℝ) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← Finset.mul_sum]
          congr 1
          simp [boxDiv, Finset.sum_boole]

private lemma boxDiv_card_eq (H d : ℕ) (hd : 1 ≤ d) :
    (boxDiv H d).card = (box (H / d ^ 12)).card := by
  have hd_pos : 0 < d := hd
  have hd4 : 0 < d ^ 4 := pow_pos hd_pos 4
  have hd6 : 0 < d ^ 6 := pow_pos hd_pos 6
  have hd12 : 0 < d ^ 12 := pow_pos hd_pos 12
  symm
  refine Finset.card_bij (fun x _ => (d ^ 4 * x.1, d ^ 6 * x.2)) ?_ ?_ ?_
  · intro x hx
    rw [mem_box_iff] at hx
    rcases hx with ⟨h1, h2, h3, h4⟩
    simp only [boxDiv, Finset.mem_filter, mem_box_iff]
    refine ⟨⟨Nat.mul_pos hd4 h1, Nat.mul_pos hd6 h2, ?_, ?_⟩, dvd_mul_right _ _, dvd_mul_right _ _⟩
    · have hle : 4 * x.1 ^ 3 * d ^ 12 ≤ H := (Nat.le_div_iff_mul_le hd12).mp h3
      have heq : 4 * (d ^ 4 * x.1) ^ 3 = 4 * x.1 ^ 3 * d ^ 12 := by ring
      omega
    · have hlt : 27 * x.2 ^ 2 * d ^ 12 < 4 * x.1 ^ 3 * d ^ 12 := Nat.mul_lt_mul_of_pos_right h4 hd12
      have heq1 : 27 * (d ^ 6 * x.2) ^ 2 = 27 * x.2 ^ 2 * d ^ 12 := by ring
      have heq2 : 4 * (d ^ 4 * x.1) ^ 3 = 4 * x.1 ^ 3 * d ^ 12 := by ring
      omega
  · intro x _ y _ hxy
    have h1 : d ^ 4 * x.1 = d ^ 4 * y.1 := congrArg Prod.fst hxy
    have h2 : d ^ 6 * x.2 = d ^ 6 * y.2 := congrArg Prod.snd hxy
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hd4 h1) (Nat.eq_of_mul_eq_mul_left hd6 h2)
  · intro y hy
    simp only [boxDiv, Finset.mem_filter, mem_box_iff] at hy
    rcases hy with ⟨⟨h1, h2, h3, h4⟩, ⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨(a, b), ?_, Prod.ext ha.symm hb.symm⟩
    rw [mem_box_iff]
    have ha_pos : 1 ≤ a := by
      by_contra h; push Not at h
      have ha0 : a = 0 := by omega
      rw [ha0, mul_zero] at ha; omega
    have hb_pos : 1 ≤ b := by
      by_contra h; push Not at h
      have hb0 : b = 0 := by omega
      rw [hb0, mul_zero] at hb; omega
    refine ⟨ha_pos, hb_pos, ?_, ?_⟩
    · rw [Nat.le_div_iff_mul_le hd12]
      dsimp only
      have heq : 4 * a ^ 3 * d ^ 12 = 4 * y.1 ^ 3 := by rw [ha]; ring
      omega
    · have hlt : 27 * b ^ 2 * d ^ 12 < 4 * a ^ 3 * d ^ 12 := by
        have heq1 : 27 * b ^ 2 * d ^ 12 = 27 * y.2 ^ 2 := by rw [hb]; ring
        have heq2 : 4 * a ^ 3 * d ^ 12 = 4 * y.1 ^ 3 := by rw [ha]; ring
        omega
      exact Nat.lt_of_mul_lt_mul_right hlt

private lemma rpow_five_halves_diff_bounds {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) :
    u ^ (3 / 2 : ℝ) * (v - u) ≤ (2 / 5 : ℝ) * (v ^ (5 / 2 : ℝ) - u ^ (5 / 2 : ℝ)) ∧
    (2 / 5 : ℝ) * (v ^ (5 / 2 : ℝ) - u ^ (5 / 2 : ℝ)) ≤ v ^ (3 / 2 : ℝ) * (v - u) := by
  let g : ℝ → ℝ := fun t => (2 / 5 : ℝ) * t ^ (5 / 2 : ℝ)
  have hcont : ContinuousOn g (Set.Icc u v) := by
    refine ContinuousOn.mul continuousOn_const ?_
    exact ContinuousOn.rpow_const continuousOn_id fun t _ => Or.inr (by norm_num)
  have hderiv : ∀ t ∈ Set.Ioo u v, HasDerivAt g (t ^ (3 / 2 : ℝ)) t := by
    intro t ht
    have htpos : 0 < t := lt_of_le_of_lt hu ht.1
    have h1 := Real.hasDerivAt_rpow_const (p := (5 / 2 : ℝ)) (Or.inl htpos.ne')
    have h2 := h1.const_mul (2 / 5 : ℝ)
    refine h2.congr_deriv ?_
    have hexp : (5 / 2 : ℝ) - 1 = (3 / 2 : ℝ) := by norm_num
    rw [hexp]
    ring
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun t => t ^ (3 / 2 : ℝ)) huv hcont hderiv
  have hvmu : 0 < v - u := sub_pos.mpr huv
  have heq : (2 / 5 : ℝ) * (v ^ (5 / 2 : ℝ) - u ^ (5 / 2 : ℝ)) = c ^ (3 / 2 : ℝ) * (v - u) := by
    have h1 : c ^ (3 / 2 : ℝ) * (v - u) = g v - g u := (eq_div_iff hvmu.ne').mp hslope
    dsimp only [g] at h1
    linarith
  rw [heq]
  have hmono1 : u ^ (3 / 2 : ℝ) ≤ c ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow hu hc.1.le (by norm_num)
  have hmono2 : c ^ (3 / 2 : ℝ) ≤ v ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow (le_trans hu hc.1.le) hc.2.le (by norm_num)
  exact ⟨mul_le_mul_of_nonneg_right hmono1 hvmu.le, mul_le_mul_of_nonneg_right hmono2 hvmu.le⟩

private lemma sum_rpow_three_halves_bounds (N : ℕ) :
    (2 / 5 : ℝ) * (N : ℝ) ^ (5 / 2 : ℝ) ≤ ∑ a ∈ Finset.Icc 1 N, (a : ℝ) ^ (3 / 2 : ℝ) ∧
    ∑ a ∈ Finset.Icc 1 N, (a : ℝ) ^ (3 / 2 : ℝ) ≤ (2 / 5 : ℝ) * ((N : ℝ) + 1) ^ (5 / 2 : ℝ) := by
  induction N with
  | zero =>
    simp only [Nat.cast_zero, zero_add, Real.one_rpow, mul_one]
    have h0 : (0 : ℝ) ^ (5 / 2 : ℝ) = 0 := Real.zero_rpow (by norm_num)
    simp [h0]
    norm_num
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
    rw [hIcc, Finset.sum_insert hnot]
    have hstep1 := (rpow_five_halves_diff_bounds (u := (n : ℝ)) (v := (n : ℝ) + 1)
      (Nat.cast_nonneg n) (by linarith)).2
    have hstep2 := (rpow_five_halves_diff_bounds (u := (n : ℝ) + 1) (v := (n : ℝ) + 2)
      (by positivity) (by linarith)).1
    simp only [add_sub_cancel_left, mul_one] at hstep1
    have hsub2 : ((n : ℝ) + 2) - ((n : ℝ) + 1) = 1 := by ring
    rw [hsub2, mul_one] at hstep2
    push_cast
    constructor
    · linarith [ih.1, hstep1]
    · have h2 : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
      rw [h2]
      linarith [ih.2, hstep2]

private lemma box_card_approx (M : ℕ) :
    |((box M).card : ℝ) - cBox * (M : ℝ) ^ (5 / 6 : ℝ)| ≤ 4 * ((M : ℝ) + 1) ^ (1 / 2 : ℝ) := by
  let X : ℝ := ((M : ℝ) / 4) ^ (1 / 3 : ℝ)
  let N : ℕ := Nat.floor X
  have hX0 : 0 ≤ X := by positivity
  have hN_le_X : (N : ℝ) ≤ X := Nat.floor_le hX0
  have hX_lt_N1 : X < (N : ℝ) + 1 := Nat.lt_floor_add_one X
  have ha_iff : ∀ a : ℕ, (1 ≤ a ∧ 4 * a ^ 3 ≤ M) ↔ a ∈ Finset.Icc 1 N := by
    intro a
    rw [Finset.mem_Icc]
    refine and_congr_right fun _ => ?_
    rw [Nat.le_floor_iff hX0]
    have h1 : (4 * a ^ 3 ≤ M) ↔ ((a : ℝ) ^ (3 : ℕ) ≤ (M : ℝ) / 4) := by
      constructor
      · intro h
        have h' : (4 : ℝ) * (a : ℝ) ^ 3 ≤ (M : ℝ) := by exact_mod_cast h
        linarith
      · intro h
        have h' : (4 : ℝ) * (a : ℝ) ^ 3 ≤ (M : ℝ) := by linarith
        exact_mod_cast h'
    rw [h1]
    constructor
    · intro h
      have h' := Real.rpow_le_rpow (by positivity) h (show (0 : ℝ) ≤ 1 / 3 by norm_num)
      have hlhs : ((a : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) = (a : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg a)]
        norm_num
      rwa [hlhs] at h'
    · intro h
      have h' := Real.rpow_le_rpow (Nat.cast_nonneg a) h (show (0 : ℝ) ≤ 3 by norm_num)
      have hrhs : X ^ (3 : ℝ) = (M : ℝ) / 4 := by
        dsimp only [X]
        rw [← Real.rpow_mul (by positivity)]
        norm_num
      rw [hrhs, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h'
      exact h'
  -- Express (box M).card as a sum over a ∈ Icc 1 N of fiber sizes
  let f : ℕ → ℝ := fun a => 2 * (3 : ℝ) ^ (-3 / 2 : ℝ) * (a : ℝ) ^ (3 / 2 : ℝ)
  have hf_sq : ∀ a : ℕ, (f a) ^ 2 = 4 * (a : ℝ) ^ 3 / 27 := by
    intro a
    dsimp only [f]
    rw [mul_pow, mul_pow]
    have h3 : ((3 : ℝ) ^ (-3 / 2 : ℝ)) ^ (2 : ℕ) = (27 : ℝ)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have ha3 : ((a : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) = (a : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg a)]
      norm_num
    rw [h3, ha3]
    ring
  have hcard_sum : (box M).card =
      ∑ a ∈ Finset.Icc 1 N, ((Finset.Icc 1 M).filter fun b => 27 * b ^ 2 < 4 * a ^ 3).card := by
    have hdecomp : box M = (Finset.Icc 1 N).biUnion
        (fun a => ((Finset.Icc 1 M).filter fun b => 27 * b ^ 2 < 4 * a ^ 3).image (fun b => (a, b))) := by
      ext ⟨a, b⟩
      simp only [mem_box_iff, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
        Finset.mem_Icc, Prod.mk.injEq]
      constructor
      · rintro ⟨ha1, hb1, h4a, h27b⟩
        have hbM : b ≤ M := by
          have : b ≤ b ^ 2 := Nat.le_self_pow (by norm_num) b
          omega
        refine ⟨a, ?_, b, ⟨⟨hb1, hbM⟩, h27b⟩, rfl, rfl⟩
        have := (ha_iff a).mp ⟨ha1, h4a⟩
        simpa [Finset.mem_Icc] using this
      · rintro ⟨a', ha', b', ⟨⟨hb1, _⟩, h27b⟩, rfl, rfl⟩
        have ha_ok := (ha_iff a').mpr (by simpa [Finset.mem_Icc] using ha')
        exact ⟨ha_ok.1, hb1, ha_ok.2, h27b⟩
    rw [hdecomp, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun a _ => ?_
      exact Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
    · intro a₁ _ a₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_image] at hx1 hx2
      rcases hx1 with ⟨_, _, rfl⟩
      rcases hx2 with ⟨_, _, h⟩
      exact hne (congrArg Prod.fst h).symm
  have hfiber_bounds : ∀ a ∈ Finset.Icc 1 N,
      f a - 1 ≤ (((Finset.Icc 1 M).filter fun b => 27 * b ^ 2 < 4 * a ^ 3).card : ℝ) ∧
      (((Finset.Icc 1 M).filter fun b => 27 * b ^ 2 < 4 * a ^ 3).card : ℝ) ≤ f a := by
    intro a ha
    have ha_ok := (ha_iff a).mpr ha
    have hf0 : 0 ≤ f a := by dsimp only [f]; positivity
    have hb_lt_iff : ∀ b : ℕ, 27 * b ^ 2 < 4 * a ^ 3 ↔ (b : ℝ) < f a := by
      intro b
      constructor
      · intro h
        have h' : (b : ℝ) ^ 2 < (f a) ^ 2 := by
          rw [hf_sq]
          have hR : (27 : ℝ) * (b : ℝ) ^ 2 < 4 * (a : ℝ) ^ 3 := by exact_mod_cast h
          linarith
        nlinarith [Nat.cast_nonneg (α := ℝ) b, hf0]
      · intro h
        have h' : (b : ℝ) ^ 2 < (f a) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) b, hf0]
        rw [hf_sq] at h'
        have hR : (27 : ℝ) * (b : ℝ) ^ 2 < 4 * (a : ℝ) ^ 3 := by linarith
        exact_mod_cast hR
    constructor
    · by_cases hf1 : f a ≤ 1
      · linarith [Nat.cast_nonneg (α := ℝ) (((Finset.Icc 1 M).filter fun b => 27 * b ^ 2 < 4 * a ^ 3).card)]
      · push Not at hf1
        let m : ℕ := Nat.ceil (f a) - 1
        have hceil_pos : 1 ≤ Nat.ceil (f a) := by
          have : (1 : ℝ) < (Nat.ceil (f a) : ℝ) := lt_of_lt_of_le hf1 (Nat.le_ceil _)
          exact_mod_cast this.le
        have hm_lt : (m : ℝ) < f a := by
          have h1 : (m : ℝ) = (Nat.ceil (f a) : ℝ) - 1 := by
            simpa [m] using Nat.cast_sub (R := ℝ) hceil_pos
          rw [h1]
          linarith [Nat.ceil_lt_add_one hf0]
        have hsub : Finset.Icc 1 m ⊆ (Finset.Icc 1 M).filter fun b => 27 * b ^ 2 < 4 * a ^ 3 := by
          intro b hb
          simp only [Finset.mem_Icc, Finset.mem_filter] at hb ⊢
          have hbf : (b : ℝ) < f a := lt_of_le_of_lt (by exact_mod_cast hb.2) hm_lt
          have h27 : 27 * b ^ 2 < 4 * a ^ 3 := (hb_lt_iff b).mpr hbf
          have hbM : b ≤ M := by
            have : b ≤ b ^ 2 := Nat.le_self_pow (by norm_num) b
            omega
          exact ⟨⟨hb.1, hbM⟩, h27⟩
        have hle := Finset.card_le_card hsub
        simp only [Nat.card_Icc, add_tsub_cancel_right] at hle
        have hm_ge : f a - 1 ≤ (m : ℝ) := by
          have h1 : (m : ℝ) = (Nat.ceil (f a) : ℝ) - 1 := by
            simpa [m] using Nat.cast_sub (R := ℝ) hceil_pos
          linarith [Nat.le_ceil (f a)]
        exact le_trans hm_ge (by exact_mod_cast hle)
    · have hsub : ((Finset.Icc 1 M).filter fun b => 27 * b ^ 2 < 4 * a ^ 3) ⊆
          Finset.Icc 1 (Nat.floor (f a)) := by
        intro b hb
        simp only [Finset.mem_filter, Finset.mem_Icc] at hb ⊢
        refine ⟨hb.1.1, Nat.le_floor ((hb_lt_iff b).mp hb.2).le⟩
      have hle := Finset.card_le_card hsub
      simp only [Nat.card_Icc, add_tsub_cancel_right] at hle
      exact le_trans (by exact_mod_cast hle) (Nat.floor_le hf0)
  have hsum_bounds : (∑ a ∈ Finset.Icc 1 N, f a) - (N : ℝ) ≤ ((box M).card : ℝ) ∧
      ((box M).card : ℝ) ≤ ∑ a ∈ Finset.Icc 1 N, f a := by
    rw [hcard_sum, Nat.cast_sum]
    constructor
    · have h1 := Finset.sum_le_sum fun a ha => (hfiber_bounds a ha).1
      rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right,
        nsmul_eq_mul, mul_one] at h1
      exact h1
    · exact Finset.sum_le_sum fun a ha => (hfiber_bounds a ha).2
  have hsum_f : ∑ a ∈ Finset.Icc 1 N, f a =
      2 * (3 : ℝ) ^ (-3 / 2 : ℝ) * ∑ a ∈ Finset.Icc 1 N, (a : ℝ) ^ (3 / 2 : ℝ) := by
    dsimp only [f]
    rw [Finset.mul_sum]
  have hmain_id : (4 / 5 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ) * X ^ (5 / 2 : ℝ) =
      cBox * (M : ℝ) ^ (5 / 6 : ℝ) := by
    have hX52 : X ^ (5 / 2 : ℝ) = (2 : ℝ) ^ (-5 / 3 : ℝ) * (M : ℝ) ^ (5 / 6 : ℝ) := by
      dsimp only [X]
      rw [← Real.rpow_mul (by positivity), show (1 / 3 : ℝ) * (5 / 2) = 5 / 6 by norm_num,
        Real.div_rpow (Nat.cast_nonneg M) (by norm_num)]
      have h4 : (4 : ℝ) ^ (5 / 6 : ℝ) = (2 : ℝ) ^ (5 / 3 : ℝ) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [h4, div_eq_mul_inv, ← Real.rpow_neg (by norm_num), show -(5 / 3 : ℝ) = -5 / 3 by norm_num, mul_comm]
    rw [hX52]
    dsimp only [cBox]
    have h2pow : (4 / 5 : ℝ) * (2 : ℝ) ^ (-5 / 3 : ℝ) = (1 / 10 : ℝ) * (2 : ℝ) ^ (4 / 3 : ℝ) := by
      have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
      have hadd : (2 : ℝ) ^ (3 : ℝ) * (2 : ℝ) ^ (-5 / 3 : ℝ) = (2 : ℝ) ^ (4 / 3 : ℝ) := by
        rw [← Real.rpow_add (by norm_num)]
        norm_num
      calc
        (4 / 5 : ℝ) * (2 : ℝ) ^ (-5 / 3 : ℝ)
            = (1 / 10 : ℝ) * ((2 : ℝ) ^ (3 : ℝ) * (2 : ℝ) ^ (-5 / 3 : ℝ)) := by rw [← h8]; ring
        _ = (1 / 10 : ℝ) * (2 : ℝ) ^ (4 / 3 : ℝ) := by rw [hadd]
    calc
      (4 / 5 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ) * ((2 : ℝ) ^ (-5 / 3 : ℝ) * (M : ℝ) ^ (5 / 6 : ℝ))
          = ((4 / 5 : ℝ) * (2 : ℝ) ^ (-5 / 3 : ℝ)) * (3 : ℝ) ^ (-3 / 2 : ℝ) * (M : ℝ) ^ (5 / 6 : ℝ) := by ring
      _ = (1 / 10 : ℝ) * (2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ) * (M : ℝ) ^ (5 / 6 : ℝ) := by
          rw [h2pow]
  have hconst_le : (2 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ) ≤ 1 := by
    have h3 : (3 : ℝ) ^ (-3 / 2 : ℝ) ≤ 1 / 2 := by
      have hsq : (2 : ℝ) ≤ (3 : ℝ) ^ (3 / 2 : ℝ) := by
        have h1 : (4 : ℝ) ≤ (3 : ℝ) ^ (3 : ℕ) := by norm_num
        have h2 := Real.rpow_le_rpow (by norm_num) h1 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        have hl : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
        have hr : ((3 : ℝ) ^ (3 : ℕ)) ^ (1 / 2 : ℝ) = (3 : ℝ) ^ (3 / 2 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        rwa [hl, hr] at h2
      rw [show (-3 / 2 : ℝ) = -(3 / 2) by norm_num, Real.rpow_neg (by norm_num)]
      have := inv_anti₀ (by norm_num) hsq
      simpa using this
    linarith
  have hX_le_M1 : X ≤ ((M : ℝ) + 1) ^ (1 / 3 : ℝ) := by
    dsimp only [X]
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have hX1_32 : (X + 1) ^ (3 / 2 : ℝ) ≤ 3 * ((M : ℝ) + 1) ^ (1 / 2 : ℝ) := by
    have h1_le : (1 : ℝ) ≤ ((M : ℝ) + 1) ^ (1 / 3 : ℝ) :=
      Real.one_le_rpow (by linarith) (by norm_num)
    have hX1 : X + 1 ≤ 2 * ((M : ℝ) + 1) ^ (1 / 3 : ℝ) := by linarith
    have hpow := Real.rpow_le_rpow (by positivity) hX1 (show (0 : ℝ) ≤ 3 / 2 by norm_num)
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by positivity),
      show (1 / 3 : ℝ) * (3 / 2) = 1 / 2 by norm_num] at hpow
    have h232 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 3 := by
      have h1 : (2 : ℝ) ^ (3 : ℕ) ≤ 3 ^ (2 : ℕ) := by norm_num
      have h2 := Real.rpow_le_rpow (by norm_num) h1 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      have hl : ((2 : ℝ) ^ (3 : ℕ)) ^ (1 / 2 : ℝ) = (2 : ℝ) ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      have hr : ((3 : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      rwa [hl, hr] at h2
    exact le_trans hpow (mul_le_mul_of_nonneg_right h232 (by positivity))
  have hX_le_sqrt : X ≤ ((M : ℝ) + 1) ^ (1 / 2 : ℝ) := by
    have h1 : ((M : ℝ) + 1) ^ (1 / 3 : ℝ) ≤ ((M : ℝ) + 1) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    exact le_trans hX_le_M1 h1
  have hsum_32 := sum_rpow_three_halves_bounds N
  rw [abs_le]
  constructor
  · -- Lower bound: cBox * M^(5/6) - (box M).card ≤ 4 * (M + 1)^(1/2)
    have hlow1 : (4 / 5 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ) * (N : ℝ) ^ (5 / 2 : ℝ) - (N : ℝ) ≤
        ((box M).card : ℝ) := by
      have h1 : 2 * (3 : ℝ) ^ (-3 / 2 : ℝ) * ((2 / 5 : ℝ) * (N : ℝ) ^ (5 / 2 : ℝ)) ≤
          ∑ a ∈ Finset.Icc 1 N, f a := by
        rw [hsum_f]
        exact mul_le_mul_of_nonneg_left hsum_32.1 (by positivity)
      linarith [hsum_bounds.1]
    have hdiff_X : (4 / 5 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ) * (X ^ (5 / 2 : ℝ) - (N : ℝ) ^ (5 / 2 : ℝ)) ≤
        3 * ((M : ℝ) + 1) ^ (1 / 2 : ℝ) := by
      by_cases hNX : (N : ℝ) = X
      · rw [hNX, sub_self, mul_zero]; positivity
      · have hlt : (N : ℝ) < X := lt_of_le_of_ne hN_le_X hNX
        have hmvt := (rpow_five_halves_diff_bounds (Nat.cast_nonneg N) hlt).2
        have hXsub : X - (N : ℝ) ≤ 1 := by linarith
        have hstep : (2 / 5 : ℝ) * (X ^ (5 / 2 : ℝ) - (N : ℝ) ^ (5 / 2 : ℝ)) ≤
            (X + 1) ^ (3 / 2 : ℝ) := by
          have h1 : X ^ (3 / 2 : ℝ) * (X - (N : ℝ)) ≤ X ^ (3 / 2 : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hXsub (by positivity)
          have h2 : X ^ (3 / 2 : ℝ) ≤ (X + 1) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow hX0 (by linarith) (by norm_num)
          linarith
        have h3 : 2 * (3 : ℝ) ^ (-3 / 2 : ℝ) *
            ((2 / 5 : ℝ) * (X ^ (5 / 2 : ℝ) - (N : ℝ) ^ (5 / 2 : ℝ))) ≤
            1 * (3 * ((M : ℝ) + 1) ^ (1 / 2 : ℝ)) := by
          exact mul_le_mul hconst_le (le_trans hstep hX1_32)
            (mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.rpow_le_rpow (Nat.cast_nonneg N) hlt.le (by norm_num))))
            (by norm_num)
        linarith
    rw [← hmain_id]
    linarith
  · -- Upper bound: (box M).card - cBox * M^(5/6) ≤ 4 * (M + 1)^(1/2)
    have hup1 : ((box M).card : ℝ) ≤
        (4 / 5 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ) * ((N : ℝ) + 1) ^ (5 / 2 : ℝ) := by
      have h1 : ∑ a ∈ Finset.Icc 1 N, f a ≤
          2 * (3 : ℝ) ^ (-3 / 2 : ℝ) * ((2 / 5 : ℝ) * ((N : ℝ) + 1) ^ (5 / 2 : ℝ)) := by
        rw [hsum_f]
        exact mul_le_mul_of_nonneg_left hsum_32.2 (by positivity)
      linarith [hsum_bounds.2]
    have hN1_le : ((N : ℝ) + 1) ^ (5 / 2 : ℝ) ≤ (X + 1) ^ (5 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    have hmvt := (rpow_five_halves_diff_bounds (u := X) (v := X + 1) hX0 (by linarith)).2
    simp only [add_sub_cancel_left, mul_one] at hmvt
    have h3 : 2 * (3 : ℝ) ^ (-3 / 2 : ℝ) *
        ((2 / 5 : ℝ) * ((X + 1) ^ (5 / 2 : ℝ) - X ^ (5 / 2 : ℝ))) ≤
        1 * (3 * ((M : ℝ) + 1) ^ (1 / 2 : ℝ)) := by
      exact mul_le_mul hconst_le (le_trans hmvt hX1_32)
        (mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.rpow_le_rpow hX0 (by linarith) (by norm_num))))
        (by norm_num)
    have hup2 : (4 / 5 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ) * ((N : ℝ) + 1) ^ (5 / 2 : ℝ) ≤
        (4 / 5 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ) * (X + 1) ^ (5 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left hN1_le (by positivity)
    rw [← hmain_id]
    have hsqrt_nn : 0 ≤ ((M : ℝ) + 1) ^ (1 / 2 : ℝ) := by positivity
    linarith

private lemma rpow_five_sixths_sub_le_two {x : ℝ} (hx : 0 ≤ x) :
    (x + 1) ^ (5 / 6 : ℝ) - x ^ (5 / 6 : ℝ) ≤ 2 := by
  by_cases hx1 : x ≤ 1
  · have h1 : (x + 1) ^ (5 / 6 : ℝ) ≤ 2 := by
      have hle : x + 1 ≤ 2 := by linarith
      have hpow := Real.rpow_le_rpow (by linarith) hle (show (0 : ℝ) ≤ 5 / 6 by norm_num)
      have h2le : (2 : ℝ) ^ (5 / 6 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      rw [Real.rpow_one] at h2le
      exact le_trans hpow h2le
    have hnn : 0 ≤ x ^ (5 / 6 : ℝ) := Real.rpow_nonneg hx _
    linarith
  · push Not at hx1
    have hcont : ContinuousOn (fun t : ℝ => t ^ (5 / 6 : ℝ)) (Set.Icc x (x + 1)) :=
      ContinuousOn.rpow_const continuousOn_id fun t _ => Or.inr (by norm_num)
    have hderiv : ∀ t ∈ Set.Ioo x (x + 1),
        HasDerivAt (fun t : ℝ => t ^ (5 / 6 : ℝ)) ((5 / 6 : ℝ) * t ^ (-1 / 6 : ℝ)) t := by
      intro t ht
      have htpos : 0 < t := lt_trans (by linarith) ht.1
      have h1 := Real.hasDerivAt_rpow_const (p := (5 / 6 : ℝ)) (Or.inl htpos.ne')
      refine h1.congr_deriv ?_
      rw [show (5 / 6 : ℝ) - 1 = -1 / 6 by norm_num]
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (5 / 6 : ℝ))
      (fun t => (5 / 6 : ℝ) * t ^ (-1 / 6 : ℝ)) (by linarith) hcont hderiv
    simp only [add_sub_cancel_left, div_one] at hslope
    have hc1 : 1 ≤ c := le_trans hx1.le hc.1.le
    have hc_pow : c ^ (-1 / 6 : ℝ) ≤ 1 := by
      rw [show (-1 / 6 : ℝ) = -(1 / 6) by norm_num, Real.rpow_neg (by linarith)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hc1 (by norm_num))
    linarith

private lemma boxDiv_card_approx (H d : ℕ) (hd : 1 ≤ d) :
    |((boxDiv H d).card : ℝ) - cBox * ((d : ℝ) ^ (10 : ℕ))⁻¹ * (H : ℝ) ^ (5 / 6 : ℝ)| ≤
      6 * ((H : ℝ) + 1) ^ (1 / 2 : ℝ) := by
  rw [boxDiv_card_eq H d hd]
  let M : ℕ := H / d ^ 12
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd12_pos : 0 < d ^ 12 := pow_pos hd 12
  have hM_le : (M : ℝ) ≤ (H : ℝ) / (d : ℝ) ^ 12 := by
    have h1 : M * d ^ 12 ≤ H := Nat.div_mul_le_self H (d ^ 12)
    have h1' : (M : ℝ) * (d : ℝ) ^ 12 ≤ (H : ℝ) := by exact_mod_cast h1
    exact (le_div_iff₀ (pow_pos hd_pos 12)).mpr h1'
  have hM_ge : (H : ℝ) / (d : ℝ) ^ 12 ≤ (M : ℝ) + 1 := by
    have h1 : H < (M + 1) * d ^ 12 := by
      rw [add_mul, one_mul]
      exact Nat.lt_div_mul_add (a := H) hd12_pos
    have h1' : (H : ℝ) < ((M : ℝ) + 1) * (d : ℝ) ^ 12 := by exact_mod_cast h1
    exact (div_le_iff₀ (pow_pos hd_pos 12)).mpr h1'.le
  have hscale : ((H : ℝ) / (d : ℝ) ^ 12) ^ (5 / 6 : ℝ) =
      ((d : ℝ) ^ (10 : ℕ))⁻¹ * (H : ℝ) ^ (5 / 6 : ℝ) := by
    rw [Real.div_rpow (Nat.cast_nonneg H) (by positivity)]
    have hd10 : ((d : ℝ) ^ (12 : ℕ)) ^ (5 / 6 : ℝ) = (d : ℝ) ^ (10 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]
      norm_num
    rw [hd10, div_eq_mul_inv, mul_comm]
  have hdiff_M : |((M : ℝ) ^ (5 / 6 : ℝ)) - ((d : ℝ) ^ (10 : ℕ))⁻¹ * (H : ℝ) ^ (5 / 6 : ℝ)| ≤ 2 := by
    rw [← hscale, abs_le]
    have hle1 : (M : ℝ) ^ (5 / 6 : ℝ) ≤ ((H : ℝ) / (d : ℝ) ^ 12) ^ (5 / 6 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg M) hM_le (by norm_num)
    have hle2 : ((H : ℝ) / (d : ℝ) ^ 12) ^ (5 / 6 : ℝ) ≤ ((M : ℝ) + 1) ^ (5 / 6 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hM_ge (by norm_num)
    have hsub := rpow_five_sixths_sub_le_two (Nat.cast_nonneg M)
    constructor <;> linarith
  have hcBox_le : cBox ≤ 1 := by
    dsimp only [cBox]
    have h2 : (2 : ℝ) ^ (4 / 3 : ℝ) ≤ 4 := by
      have h := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) (show (4 / 3 : ℝ) ≤ 2 by norm_num)
      norm_num at h
      exact h
    have h3 : (3 : ℝ) ^ (-3 / 2 : ℝ) ≤ 1 := by
      rw [show (-3 / 2 : ℝ) = -(3 / 2) by norm_num, Real.rpow_neg (by norm_num)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by norm_num) (by norm_num))
    nlinarith [Real.rpow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (4 / 3 : ℝ),
      Real.rpow_nonneg (show (0 : ℝ) ≤ 3 by norm_num) (-3 / 2 : ℝ)]
  have hcBox_nn : 0 ≤ cBox := by dsimp only [cBox]; positivity
  have hM_le_H : (M : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.div_le_self H (d ^ 12)
  have hsqrt_le : ((M : ℝ) + 1) ^ (1 / 2 : ℝ) ≤ ((H : ℝ) + 1) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have h1_le_sqrt : (1 : ℝ) ≤ ((H : ℝ) + 1) ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  have hbox := box_card_approx M
  calc
    |((box M).card : ℝ) - cBox * ((d : ℝ) ^ (10 : ℕ))⁻¹ * (H : ℝ) ^ (5 / 6 : ℝ)|
        = |(((box M).card : ℝ) - cBox * (M : ℝ) ^ (5 / 6 : ℝ)) +
            cBox * ((M : ℝ) ^ (5 / 6 : ℝ) - ((d : ℝ) ^ (10 : ℕ))⁻¹ * (H : ℝ) ^ (5 / 6 : ℝ))| := by
          congr 1; ring
    _ ≤ |((box M).card : ℝ) - cBox * (M : ℝ) ^ (5 / 6 : ℝ)| +
          |cBox * ((M : ℝ) ^ (5 / 6 : ℝ) - ((d : ℝ) ^ (10 : ℕ))⁻¹ * (H : ℝ) ^ (5 / 6 : ℝ))| :=
          abs_add_le _ _
    _ ≤ 4 * ((M : ℝ) + 1) ^ (1 / 2 : ℝ) + cBox * 2 := by
          rw [abs_mul, abs_of_nonneg hcBox_nn]
          exact add_le_add hbox (mul_le_mul_of_nonneg_left hdiff_M hcBox_nn)
    _ ≤ 6 * ((H : ℝ) + 1) ^ (1 / 2 : ℝ) := by linarith

private lemma sum_powerset_euler (Y : ℕ) :
    ∑ s ∈ (Nat.primesBelow Y).powerset,
      (-1 : ℝ) ^ s.card * (((∏ p ∈ s, p : ℕ) : ℝ) ^ (10 : ℕ))⁻¹ =
      ∏ p ∈ Nat.primesBelow Y, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹) := by
  have h1 : ∏ p ∈ Nat.primesBelow Y, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹) =
      ∏ p ∈ Nat.primesBelow Y, (1 + (-((p : ℝ) ^ (10 : ℕ))⁻¹)) := by
    refine Finset.prod_congr rfl fun p _ => by ring
  rw [h1, Finset.prod_one_add]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.prod_neg, Nat.cast_prod, ← Finset.prod_pow, Finset.prod_inv_distrib]

private lemma primes_prod_pos (Y : ℕ) :
    0 < ∏ p ∈ Nat.primesBelow Y, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹) := by
  refine Finset.prod_pos fun p hp => ?_
  have h2 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_lt
  have h1 : (1 : ℝ) < (p : ℝ) ^ (10 : ℕ) := one_lt_pow₀ h2 (by norm_num)
  linarith [inv_lt_one_of_one_lt₀ h1]

end AvgRank885Count

theorem OMA.solution :
    OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H3_R1_H1_R1.H1 := by
  intro Y ε hε
  let P := Nat.primesBelow Y
  let E_prod : ℝ := ∏ p ∈ P, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹)
  let K : ℝ := (1 / 5 : ℝ) * ((2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ) * E_prod)
  have hE_pos : 0 < E_prod := AvgRank885Count.primes_prod_pos Y
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  let C_err : ℝ := 24 * (P.powerset.card : ℝ)
  have hC_nn : 0 ≤ C_err := by dsimp only [C_err]; positivity
  let H₀ : ℕ := max 1 (Nat.ceil ((C_err / (ε * K)) ^ (3 : ℕ)))
  rw [Filter.eventually_atTop]
  refine ⟨H₀, fun H hH => ?_⟩
  have hH1 : 1 ≤ H := le_trans (le_max_left _ _) hH
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH1
  have hncard : (({E ∈ heightLE H | E.A ≠ 0 ∧ E.B ≠ 0 ∧ 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0}.ncard : ℕ) : ℝ) ≤
      2 * ((AvgRank885Count.sieved Y H).card : ℝ) := by
    exact_mod_cast AvgRank885Count.ncard_le_two_mul_sieved Y H
  have hsieved_le : ((AvgRank885Count.sieved Y H).card : ℝ) ≤
      AvgRank885Count.cBox * E_prod * (H : ℝ) ^ (5 / 6 : ℝ) +
        6 * (P.powerset.card : ℝ) * ((H : ℝ) + 1) ^ (1 / 2 : ℝ) := by
    rw [AvgRank885Count.sieved_card_eq_sum]
    have hsplit : ∑ s ∈ P.powerset, (-1 : ℝ) ^ s.card *
        ((AvgRank885Count.boxDiv H (∏ p ∈ s, p)).card : ℝ) =
        ∑ s ∈ P.powerset, (-1 : ℝ) ^ s.card *
          (AvgRank885Count.cBox * (((∏ p ∈ s, p : ℕ) : ℝ) ^ (10 : ℕ))⁻¹ * (H : ℝ) ^ (5 / 6 : ℝ)) +
        ∑ s ∈ P.powerset, (-1 : ℝ) ^ s.card *
          (((AvgRank885Count.boxDiv H (∏ p ∈ s, p)).card : ℝ) -
            AvgRank885Count.cBox * (((∏ p ∈ s, p : ℕ) : ℝ) ^ (10 : ℕ))⁻¹ * (H : ℝ) ^ (5 / 6 : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [hsplit]
    have hmain : ∑ s ∈ P.powerset, (-1 : ℝ) ^ s.card *
        (AvgRank885Count.cBox * (((∏ p ∈ s, p : ℕ) : ℝ) ^ (10 : ℕ))⁻¹ * (H : ℝ) ^ (5 / 6 : ℝ)) =
        AvgRank885Count.cBox * E_prod * (H : ℝ) ^ (5 / 6 : ℝ) := by
      have hfac : ∑ s ∈ P.powerset, (-1 : ℝ) ^ s.card *
          (AvgRank885Count.cBox * (((∏ p ∈ s, p : ℕ) : ℝ) ^ (10 : ℕ))⁻¹ * (H : ℝ) ^ (5 / 6 : ℝ)) =
          AvgRank885Count.cBox *
            (∑ s ∈ P.powerset, (-1 : ℝ) ^ s.card * (((∏ p ∈ s, p : ℕ) : ℝ) ^ (10 : ℕ))⁻¹) *
            (H : ℝ) ^ (5 / 6 : ℝ) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => by ring
      rw [hfac, AvgRank885Count.sum_powerset_euler]
    have herr : ∑ s ∈ P.powerset, (-1 : ℝ) ^ s.card *
        (((AvgRank885Count.boxDiv H (∏ p ∈ s, p)).card : ℝ) -
          AvgRank885Count.cBox * (((∏ p ∈ s, p : ℕ) : ℝ) ^ (10 : ℕ))⁻¹ * (H : ℝ) ^ (5 / 6 : ℝ)) ≤
        6 * (P.powerset.card : ℝ) * ((H : ℝ) + 1) ^ (1 / 2 : ℝ) := by
      calc
        _ ≤ ∑ s ∈ P.powerset, |(-1 : ℝ) ^ s.card *
              (((AvgRank885Count.boxDiv H (∏ p ∈ s, p)).card : ℝ) -
                AvgRank885Count.cBox * (((∏ p ∈ s, p : ℕ) : ℝ) ^ (10 : ℕ))⁻¹ * (H : ℝ) ^ (5 / 6 : ℝ))| :=
            Finset.sum_le_sum fun s _ => le_abs_self _
        _ ≤ ∑ _s ∈ P.powerset, (6 * ((H : ℝ) + 1) ^ (1 / 2 : ℝ)) := by
            refine Finset.sum_le_sum fun s hs => ?_
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
            have hd1 : 1 ≤ ∏ p ∈ s, p :=
              Finset.one_le_prod' fun p hp =>
                (Nat.prime_of_mem_primesBelow (Finset.mem_powerset.mp hs hp)).one_le
            exact AvgRank885Count.boxDiv_card_approx H (∏ p ∈ s, p) hd1
        _ = 6 * (P.powerset.card : ℝ) * ((H : ℝ) + 1) ^ (1 / 2 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    linarith
  have h2cBox : 2 * (AvgRank885Count.cBox * E_prod * (H : ℝ) ^ (5 / 6 : ℝ)) =
      K * (H : ℝ) ^ (5 / 6 : ℝ) := by
    dsimp only [K, AvgRank885Count.cBox]
    ring
  have hsqrt_bound : ((H : ℝ) + 1) ^ (1 / 2 : ℝ) ≤ 2 * (H : ℝ) ^ (1 / 2 : ℝ) := by
    have hH2 : (H : ℝ) + 1 ≤ 4 * (H : ℝ) := by
      have : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH1
      linarith
    have hpow := Real.rpow_le_rpow (by positivity) hH2 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    rw [Real.mul_rpow (by norm_num) hH_pos.le] at hpow
    have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rwa [h4] at hpow
  have herr_small : C_err * (H : ℝ) ^ (1 / 2 : ℝ) ≤ ε * K * (H : ℝ) ^ (5 / 6 : ℝ) := by
    have hH_ge : (C_err / (ε * K)) ^ (3 : ℕ) ≤ (H : ℝ) := by
      have h1 : Nat.ceil ((C_err / (ε * K)) ^ (3 : ℕ)) ≤ H := le_trans (le_max_right _ _) hH
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have h13 := Real.rpow_le_rpow (by positivity) hH_ge (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    have hlhs : ((C_err / (ε * K)) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) = C_err / (ε * K) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hlhs, div_le_iff₀ (mul_pos hε hK_pos)] at h13
    have hmul := mul_le_mul_of_nonneg_right h13 (Real.rpow_nonneg hH_pos.le (1 / 2 : ℝ))
    have hexp : (H : ℝ) ^ (1 / 3 : ℝ) * (H : ℝ) ^ (1 / 2 : ℝ) = (H : ℝ) ^ (5 / 6 : ℝ) := by
      rw [← Real.rpow_add hH_pos]
      norm_num
    calc
      C_err * (H : ℝ) ^ (1 / 2 : ℝ)
          ≤ (H : ℝ) ^ (1 / 3 : ℝ) * (ε * K) * (H : ℝ) ^ (1 / 2 : ℝ) := hmul
      _ = ε * K * ((H : ℝ) ^ (1 / 3 : ℝ) * (H : ℝ) ^ (1 / 2 : ℝ)) := by ring
      _ = ε * K * (H : ℝ) ^ (5 / 6 : ℝ) := by rw [hexp]
  have hgoal_eq : (1 + ε) * (1 / 5 : ℝ) *
      ((2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ) * E_prod) * (H : ℝ) ^ (5 / 6 : ℝ) =
      K * (H : ℝ) ^ (5 / 6 : ℝ) + ε * K * (H : ℝ) ^ (5 / 6 : ℝ) := by
    dsimp only [K]; ring
  rw [hgoal_eq]
  have h2err : 2 * (6 * (P.powerset.card : ℝ) * ((H : ℝ) + 1) ^ (1 / 2 : ℝ)) ≤
      C_err * (H : ℝ) ^ (1 / 2 : ℝ) := by
    dsimp only [C_err]
    have hnn : (0 : ℝ) ≤ 12 * (P.powerset.card : ℝ) := by positivity
    nlinarith
  linarith
