import OMAReductions.R_oeis_a221671_R1
import Mathlib

/-
Certifies `OMA.R_oeis_a221671_R1.H1`:
Fermat's four-squares theorem (proved by Euler): no four squares form a non-constant
arithmetic progression, so `numSq 4 i d ≤ 3` for all `i d : ℤ` with `0 < d`.

Proof by elementary Fermat infinite descent:
1. Any primitive solution to `a^2, b^2, c^2, e^2` in AP yields `p, q, X, Y` with
   `p^2 - q^2 = X^2 - Y^2` and `p * q = 2 * X * Y`.
2. Any coprime solution to `s^2 - t^2 = m^2 - n^2` and `s * t = 2 * m * n` yields a
   coprime solution to `V^2 + Z^2 = U^2` and `V^2 + 4 * Z^2 = W^2` with `U ≤ m`.
3. Any coprime solution to `V^2 + Z^2 = U^2` and `V^2 + 4 * Z^2 = W^2` descends
   (either by halving `V, W` when `2 ∣ V`, or via Pythagorean parameterization to
   `s^2 - t^2 = m^2 - n^2`, `s * t = 2 * m * n` with `m < U` when `Odd V`).
-/

open Finset OMA.S_oeis_a221671

private lemma exists_sq_of_coprime_mul_sq {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : a * b = c ^ 2) (hcop : Nat.Coprime a b) : ∃ x y : ℕ, a = x ^ 2 ∧ b = y ^ 2 := by
  have hhalf : ∀ u v : ℕ, 0 < u → 0 < v → u * v = c ^ 2 → Nat.Coprime u v → ∃ x : ℕ, u = x ^ 2 := by
    intro u v hu hv huv hcu
    refine ⟨∏ p ∈ u.primeFactors, p ^ (u.factorization p / 2), ?_⟩
    rw [← Finset.prod_pow]
    have hmul2 : ∀ p ∈ u.primeFactors, (p ^ (u.factorization p / 2)) ^ 2 = p ^ u.factorization p := by
      intro p hp
      rw [← pow_mul]
      congr 1
      have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hnotv : ¬ p ∣ v := fun hdv =>
        hpr.not_dvd_one (hcu.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hdv)
      have hv0 : v.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnotv
      have heq : (u * v).factorization p = (c ^ 2).factorization p :=
        congrArg (fun n => n.factorization p) huv
      rw [Nat.factorization_mul hu.ne' hv.ne', Finsupp.add_apply, hv0, add_zero,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at heq
      omega
    rw [Finset.prod_congr rfl hmul2, ← Nat.support_factorization]
    exact (Nat.prod_factorization_pow_eq_self hu.ne').symm
  obtain ⟨x, hx⟩ := hhalf a b ha hb hc hcop
  obtain ⟨y, hy⟩ := hhalf b a hb ha (by rwa [mul_comm]) hcop.symm
  exact ⟨x, y, hx, hy⟩

private lemma coprime_four_factor {u v r s : ℕ} (hu : 0 < u) (_hv : 0 < v) (hr : 0 < r) (hs : 0 < s)
    (heq : u * v = r * s) (huv : Nat.Coprime u v) (hrs : Nat.Coprime r s) :
    ∃ p q x y : ℕ, 0 < p ∧ 0 < q ∧ 0 < x ∧ 0 < y ∧
      u = p * x ∧ r = p * y ∧ s = q * x ∧ v = q * y ∧
      Nat.Coprime p q ∧ Nat.Coprime x y ∧ Nat.Coprime p x ∧ Nat.Coprime q y := by
  let p := Nat.gcd u r
  have hp_pos : 0 < p := Nat.gcd_pos_of_pos_left r hu
  have hpu : p ∣ u := Nat.gcd_dvd_left u r
  have hpr : p ∣ r := Nat.gcd_dvd_right u r
  let x := u / p
  let y := r / p
  have hux : u = p * x := (Nat.mul_div_cancel' hpu).symm
  have hry : r = p * y := (Nat.mul_div_cancel' hpr).symm
  have hx_pos : 0 < x := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hux; omega
  have hy_pos : 0 < y := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hry; omega
  have hxy : Nat.Coprime x y := Nat.coprime_div_gcd_div_gcd hp_pos
  have hxv : x * v = y * s := by
    apply Nat.eq_of_mul_eq_mul_left hp_pos
    calc p * (x * v) = (p * x) * v := by ring
      _ = u * v := by rw [← hux]
      _ = r * s := heq
      _ = (p * y) * s := by rw [hry]
      _ = p * (y * s) := by ring
  have hxs : x ∣ s := hxy.dvd_of_dvd_mul_left ⟨v, hxv.symm⟩
  let q := s / x
  have hsqx : s = q * x := by rw [mul_comm]; exact (Nat.mul_div_cancel' hxs).symm
  have hvqy : v = q * y := by
    apply Nat.eq_of_mul_eq_mul_left hx_pos
    calc x * v = y * s := hxv
      _ = y * (q * x) := by rw [hsqx]
      _ = x * (q * y) := by ring
  have hq_pos : 0 < q := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hsqx; omega
  have huv' : Nat.Coprime (p * x) (q * y) := by rwa [← hux, ← hvqy]
  have hrs' : Nat.Coprime (p * y) (q * x) := by rwa [← hry, ← hsqx]
  refine ⟨p, q, x, y, hp_pos, hq_pos, hx_pos, hy_pos, hux, hry, hsqx, hvqy,
    ?_, hxy, ?_, ?_⟩
  · exact (Nat.coprime_mul_iff_left.mp (Nat.coprime_mul_iff_right.mp huv').1).1
  · exact (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp hrs').1).2
  · exact (Nat.coprime_mul_iff_left.mp (Nat.coprime_mul_iff_right.mp hrs').1).2.symm

private lemma coprime_half_add_sub {a b : ℕ} (hab : b < a) (ha : a % 2 = 1) (hb : b % 2 = 1)
    (hcop : Nat.Coprime a b) : Nat.Coprime ((a + b) / 2) ((a - b) / 2) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set g := Nat.gcd ((a + b) / 2) ((a - b) / 2)
  have h1 : g ∣ (a + b) / 2 := Nat.gcd_dvd_left _ _
  have h2 : g ∣ (a - b) / 2 := Nat.gcd_dvd_right _ _
  have hsum : (a + b) / 2 + (a - b) / 2 = a := by omega
  have hdiff : (a + b) / 2 - (a - b) / 2 = b := by omega
  have hga : g ∣ a := hsum ▸ Nat.dvd_add h1 h2
  have hgb : g ∣ b := hdiff ▸ Nat.dvd_sub h1 h2
  exact Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hga hgb)

private lemma sq_mod_four (k : ℕ) :
    (k % 2 = 0 ∧ k ^ 2 % 4 = 0) ∨ (k % 2 = 1 ∧ k ^ 2 % 4 = 1) := by
  rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
  · left
    refine ⟨h0, ?_⟩
    have hk : k = 2 * (k / 2) := by omega
    rw [hk]
    have : (2 * (k / 2)) ^ 2 = 4 * (k / 2) ^ 2 := by ring
    omega
  · right
    refine ⟨h1, ?_⟩
    have hk : k = 2 * (k / 2) + 1 := by omega
    rw [hk]
    have : (2 * (k / 2) + 1) ^ 2 = 4 * ((k / 2) ^ 2 + k / 2) + 1 := by ring
    omega

private lemma pyth_param_odd {U V Z : ℕ} (hV : 0 < V) (hZ : 0 < Z) (hcop : Nat.Coprime V Z)
    (hVodd : V % 2 = 1) (hsq : V ^ 2 + Z ^ 2 = U ^ 2) :
    ∃ m n : ℕ, 0 < n ∧ n < m ∧ Nat.Coprime m n ∧
      U = m ^ 2 + n ^ 2 ∧ V = m ^ 2 - n ^ 2 ∧ Z = 2 * m * n := by
  have hZeven : Z % 2 = 0 := by
    rcases sq_mod_four V with ⟨h0, _⟩ | ⟨_, hV4⟩
    · omega
    · rcases sq_mod_four Z with ⟨h0, _⟩ | ⟨_, hZ4⟩
      · exact h0
      · rcases sq_mod_four U with ⟨_, hU4⟩ | ⟨_, hU4⟩ <;> omega
  have hUodd : U % 2 = 1 := by
    rcases sq_mod_four V with ⟨h0, _⟩ | ⟨_, hV4⟩
    · omega
    · rcases sq_mod_four Z with ⟨_, hZ4⟩ | ⟨h1, _⟩
      · rcases sq_mod_four U with ⟨_, hU4⟩ | ⟨h1, _⟩
        · omega
        · exact h1
      · omega
  have hVU : V < U := by nlinarith
  have hcopUV : Nat.Coprime U V := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hpU : p ∣ U := dvd_trans hpd (Nat.gcd_dvd_left U V)
    have hpV : p ∣ V := dvd_trans hpd (Nat.gcd_dvd_right U V)
    have hpZ2 : p ∣ Z ^ 2 := by
      have : Z ^ 2 = U ^ 2 - V ^ 2 := by omega
      rw [this]
      exact Nat.dvd_sub (dvd_pow hpU (by decide : 2 ≠ 0)) (dvd_pow hpV (by decide : 2 ≠ 0))
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpV (hp.dvd_of_dvd_pow hpZ2))
  have hcopHalf : Nat.Coprime ((U + V) / 2) ((U - V) / 2) :=
    coprime_half_add_sub hVU hUodd hVodd hcopUV
  have hprod : ((U + V) / 2) * ((U - V) / 2) = (Z / 2) ^ 2 := by
    have h1 : 2 * ((U + V) / 2) = U + V := by omega
    have h2 : 2 * ((U - V) / 2) = U - V := by omega
    have h3 : 2 * (Z / 2) = Z := by omega
    have h4 : (U + V) * (U - V) = Z ^ 2 := by
      zify [hVU.le] at hsq ⊢
      linear_combination -hsq
    nlinarith
  obtain ⟨m, n, hm, hn⟩ := exists_sq_of_coprime_mul_sq (by omega) (by omega) hprod hcopHalf
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hn; omega
  have hnm : n < m := by
    have hsq_lt : n ^ 2 < m ^ 2 := by omega
    nlinarith
  have hcopmn : Nat.Coprime m n := by
    have h1 : Nat.Coprime (m ^ 2) (n ^ 2) := by rwa [← hm, ← hn]
    exact (Nat.coprime_pow_left_iff (by decide : 0 < 2) m n).mp
      ((Nat.coprime_pow_right_iff (by decide : 0 < 2) (m ^ 2) n).mp h1)
  have hUeq : U = m ^ 2 + n ^ 2 := by omega
  have hVeq : V = m ^ 2 - n ^ 2 := by omega
  have hZeq : Z = 2 * m * n := by
    have h1 : (Z / 2) ^ 2 = (m * n) ^ 2 := by rw [← hprod, hm, hn]; ring
    have h2 : Z / 2 = m * n := (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp h1
    have h3 : Z = 2 * (Z / 2) := by omega
    rw [h3, h2]
    ring
  exact ⟨m, n, hn_pos, hnm, hcopmn, hUeq, hVeq, hZeq⟩

private lemma mod_three_sq_add_sq {a b : ℕ} (hcop : Nat.Coprime a b) : ¬ 3 ∣ a ^ 2 + b ^ 2 := by
  intro h3
  have hmod := Nat.mod_eq_zero_of_dvd h3
  rw [Nat.add_mod, Nat.pow_mod a, Nat.pow_mod b] at hmod
  have ha3 : a % 3 < 3 := Nat.mod_lt a (by decide)
  have hb3 : b % 3 < 3 := Nat.mod_lt b (by decide)
  have ha0 : a % 3 = 0 ∧ b % 3 = 0 := by
    revert hmod ha3 hb3
    generalize a % 3 = ra
    generalize b % 3 = rb
    intro hmod ha3 hb3
    interval_cases ra <;> interval_cases rb <;> (try exact ⟨rfl, rfl⟩) <;> norm_num at hmod
  have h1 : 3 ∣ 1 := hcop.gcd_eq_one ▸
    Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero ha0.1) (Nat.dvd_of_mod_eq_zero ha0.2)
  omega

private lemma pair_of_diff_prod_even_s {s' t m n : ℕ} (hs' : 0 < s') (ht : 0 < t) (hn : 0 < n)
    (hts : t < 2 * s') (hnm : n < m) (hcop1 : Nat.Coprime s' t) (hcop2 : Nat.Coprime m n)
    (hdiff : (2 * s') ^ 2 - t ^ 2 = m ^ 2 - n ^ 2) (hmul : m * n = s' * t) :
    ∃ U V W Z : ℕ, U ≤ m ∧ 0 < V ∧ 0 < Z ∧ Nat.Coprime V Z ∧
      V ^ 2 + Z ^ 2 = U ^ 2 ∧ V ^ 2 + 4 * Z ^ 2 = W ^ 2 := by
  have hm0 : 0 < m := by omega
  obtain ⟨α, δ, β, γ, hα, hδ, hβ, hγ, hm_eq, hs'_eq, ht_eq, hn_eq, hαδ, hβγ, _, _⟩ :=
    coprime_four_factor hm0 hn hs' ht hmul hcop2 hcop1
  have hmain : β ^ 2 * (α ^ 2 + δ ^ 2) = γ ^ 2 * (4 * α ^ 2 + δ ^ 2) := by
    have hts2 : t ^ 2 ≤ (2 * s') ^ 2 := Nat.pow_le_pow_left hts.le 2
    have hnm2 : n ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hnm.le 2
    have hadd : (2 * s') ^ 2 + n ^ 2 = m ^ 2 + t ^ 2 := by omega
    rw [hs'_eq, hn_eq, hm_eq, ht_eq] at hadd
    linarith [show (2 * (α * γ)) ^ 2 + (δ * γ) ^ 2 = γ ^ 2 * (4 * α ^ 2 + δ ^ 2) by ring,
      show (α * β) ^ 2 + (δ * β) ^ 2 = β ^ 2 * (α ^ 2 + δ ^ 2) by ring]
  have hcop_rhs : Nat.Coprime (α ^ 2 + δ ^ 2) (4 * α ^ 2 + δ ^ 2) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := Nat.gcd (α ^ 2 + δ ^ 2) (4 * α ^ 2 + δ ^ 2)
    have h1 : g ∣ α ^ 2 + δ ^ 2 := Nat.gcd_dvd_left _ _
    have h2 : g ∣ 4 * α ^ 2 + δ ^ 2 := Nat.gcd_dvd_right _ _
    have h3a : g ∣ 3 * α ^ 2 := by
      have : 3 * α ^ 2 = (4 * α ^ 2 + δ ^ 2) - (α ^ 2 + δ ^ 2) := by omega
      rw [this]; exact Nat.dvd_sub h2 h1
    have h3d : g ∣ 3 * δ ^ 2 := by
      have : 3 * δ ^ 2 = 4 * (α ^ 2 + δ ^ 2) - (4 * α ^ 2 + δ ^ 2) := by omega
      rw [this]; exact Nat.dvd_sub (dvd_mul_of_dvd_right h1 4) h2
    have hcop_sq : Nat.Coprime (α ^ 2) (δ ^ 2) := hαδ.pow 2 2
    have hg3 : g ∣ 3 := by
      have := Nat.dvd_gcd h3a h3d
      rw [Nat.gcd_mul_left, hcop_sq.gcd_eq_one, mul_one] at this
      exact this
    have hnot3 : ¬ 3 ∣ g := fun h3g => mod_three_sq_add_sq hαδ (dvd_trans h3g h1)
    have hg_le : g ≤ 3 := Nat.le_of_dvd (by decide) hg3
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (by positivity)
    interval_cases g
    · rfl
    · omega
    · exact absurd dvd_rfl hnot3
  have hcop_bg : Nat.Coprime (β ^ 2) (γ ^ 2) := hβγ.pow 2 2
  have h1 : β ^ 2 ∣ 4 * α ^ 2 + δ ^ 2 :=
    hcop_bg.dvd_of_dvd_mul_left ⟨α ^ 2 + δ ^ 2, hmain.symm⟩
  have h2 : 4 * α ^ 2 + δ ^ 2 ∣ β ^ 2 :=
    hcop_rhs.symm.dvd_of_dvd_mul_right ⟨γ ^ 2, by rw [hmain, mul_comm]⟩
  have hβ2 : β ^ 2 = 4 * α ^ 2 + δ ^ 2 := Nat.dvd_antisymm h1 h2
  have hγ2 : γ ^ 2 = α ^ 2 + δ ^ 2 := by
    have hpos : 0 < 4 * α ^ 2 + δ ^ 2 := by positivity
    rw [hβ2] at hmain
    exact Nat.eq_of_mul_eq_mul_right hpos (by rw [← hmain, mul_comm])
  have hγ_le_m : γ ≤ m := by
    have hγβ : γ ≤ β := by nlinarith [hβ2, hγ2]
    have hβm : β ≤ m := by rw [hm_eq]; exact Nat.le_mul_of_pos_left β hα
    omega
  exact ⟨γ, δ, β, α, hγ_le_m, hδ, hα, hαδ.symm, by linarith, by linarith⟩

private lemma pair_of_diff_prod_even_t {s t' m n : ℕ} (ht' : 0 < t') (hn : 0 < n)
    (hts : 2 * t' < s) (hnm : n < m) (hcop1 : Nat.Coprime s t') (hcop2 : Nat.Coprime m n)
    (hdiff : s ^ 2 - (2 * t') ^ 2 = m ^ 2 - n ^ 2) (hmul : m * n = s * t') :
    ∃ U V W Z : ℕ, U ≤ m ∧ 0 < V ∧ 0 < Z ∧ Nat.Coprime V Z ∧
      V ^ 2 + Z ^ 2 = U ^ 2 ∧ V ^ 2 + 4 * Z ^ 2 = W ^ 2 := by
  have hm0 : 0 < m := by omega
  have hs0 : 0 < s := by omega
  obtain ⟨α, δ, β, γ, hα, hδ, hβ, hγ, hm_eq, hs_eq, ht'_eq, hn_eq, hαδ, hβγ, _, _⟩ :=
    coprime_four_factor hm0 hn hs0 ht' hmul hcop2 hcop1
  have hadd : α ^ 2 * γ ^ 2 + δ ^ 2 * γ ^ 2 = α ^ 2 * β ^ 2 + 4 * δ ^ 2 * β ^ 2 := by
    have hts2 : (2 * t') ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left hts.le 2
    have hnm2 : n ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hnm.le 2
    have h0 : s ^ 2 + n ^ 2 = m ^ 2 + (2 * t') ^ 2 := by omega
    rw [hs_eq, hn_eq, hm_eq, ht'_eq] at h0
    linarith [show (α * γ) ^ 2 + (δ * γ) ^ 2 = α ^ 2 * γ ^ 2 + δ ^ 2 * γ ^ 2 by ring,
      show (α * β) ^ 2 + (2 * (δ * β)) ^ 2 = α ^ 2 * β ^ 2 + 4 * δ ^ 2 * β ^ 2 by ring]
  have hβ_lt_γ : β < γ := by
    by_contra hle
    have hle' : γ ^ 2 ≤ β ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h1 : α ^ 2 * γ ^ 2 ≤ α ^ 2 * β ^ 2 := Nat.mul_le_mul_left (α ^ 2) hle'
    have h2 : δ ^ 2 * γ ^ 2 ≤ δ ^ 2 * β ^ 2 := Nat.mul_le_mul_left (δ ^ 2) hle'
    have h3 : 0 < δ ^ 2 * β ^ 2 := by positivity
    linarith [hadd, h1, h2, h3]
  have hγ2_lt : γ ^ 2 < 4 * β ^ 2 := by
    by_contra hge
    have hge' : 4 * β ^ 2 ≤ γ ^ 2 := by omega
    have h1 : α ^ 2 * β ^ 2 < α ^ 2 * γ ^ 2 :=
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hβ_lt_γ (by decide)) (by positivity)
    have h2 : 4 * δ ^ 2 * β ^ 2 ≤ δ ^ 2 * γ ^ 2 := by
      have := Nat.mul_le_mul_left (δ ^ 2) hge'
      linarith
    omega
  have hβ2_le_γ2 : β ^ 2 ≤ γ ^ 2 := Nat.pow_le_pow_left hβ_lt_γ.le 2
  have hmain : α ^ 2 * (γ ^ 2 - β ^ 2) = δ ^ 2 * (4 * β ^ 2 - γ ^ 2) := by
    zify [hβ2_le_γ2, hγ2_lt.le]
    zify at hadd
    linarith
  set A := γ ^ 2 - β ^ 2
  set B := 4 * β ^ 2 - γ ^ 2
  have hA_pos : 0 < A := by
    have : β ^ 2 < γ ^ 2 := Nat.pow_lt_pow_left hβ_lt_γ (by decide)
    omega
  have hB_pos : 0 < B := by omega
  set g := Nat.gcd A B
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left B hA_pos
  have hgA : g ∣ A := Nat.gcd_dvd_left A B
  have hgB : g ∣ B := Nat.gcd_dvd_right A B
  have hg3b : g ∣ 3 * β ^ 2 := by
    have : 3 * β ^ 2 = A + B := by omega
    rw [this]; exact Nat.dvd_add hgA hgB
  have hg3g : g ∣ 3 * γ ^ 2 := by
    have : 3 * γ ^ 2 = 4 * A + B := by omega
    rw [this]; exact Nat.dvd_add (dvd_mul_of_dvd_right hgA 4) hgB
  have hcop_bg : Nat.Coprime (β ^ 2) (γ ^ 2) := hβγ.pow 2 2
  have hg3 : g ∣ 3 := by
    have := Nat.dvd_gcd hg3b hg3g
    rw [Nat.gcd_mul_left, hcop_bg.gcd_eq_one, mul_one] at this
    exact this
  have hcop_ad : Nat.Coprime (α ^ 2) (δ ^ 2) := hαδ.pow 2 2
  have hcop_AB : Nat.Coprime (A / g) (B / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  have hmain_div : α ^ 2 * (A / g) = δ ^ 2 * (B / g) := by
    apply Nat.eq_of_mul_eq_mul_left hg_pos
    have hAg : g * (A / g) = A := Nat.mul_div_cancel' hgA
    have hBg : g * (B / g) = B := Nat.mul_div_cancel' hgB
    calc g * (α ^ 2 * (A / g)) = α ^ 2 * (g * (A / g)) := by ring
      _ = α ^ 2 * A := by rw [hAg]
      _ = δ ^ 2 * B := hmain
      _ = δ ^ 2 * (g * (B / g)) := by rw [hBg]
      _ = g * (δ ^ 2 * (B / g)) := by ring
  have hAg_eq : A / g = δ ^ 2 :=
    Nat.dvd_antisymm
      (hcop_AB.dvd_of_dvd_mul_right ⟨α ^ 2, by rw [← hmain_div, mul_comm]⟩)
      (hcop_ad.symm.dvd_of_dvd_mul_left ⟨B / g, hmain_div⟩)
  have hBg_eq : B / g = α ^ 2 :=
    Nat.dvd_antisymm
      (hcop_AB.symm.dvd_of_dvd_mul_right ⟨δ ^ 2, by rw [hmain_div, mul_comm]⟩)
      (hcop_ad.dvd_of_dvd_mul_left ⟨A / g, hmain_div.symm⟩)
  have hA_eq : A = g * δ ^ 2 := by rw [← hAg_eq, Nat.mul_div_cancel' hgA]
  have hB_eq : B = g * α ^ 2 := by rw [← hBg_eq, Nat.mul_div_cancel' hgB]
  have hg_le : g ≤ 3 := Nat.le_of_dvd (by decide) hg3
  interval_cases g
  · have hsum : α ^ 2 + δ ^ 2 = 3 * β ^ 2 := by omega
    exact absurd ⟨β ^ 2, hsum⟩ (mod_three_sq_add_sq hαδ)
  · omega
  · have hβ2 : α ^ 2 + δ ^ 2 = β ^ 2 := by omega
    have hγ2 : α ^ 2 + 4 * δ ^ 2 = γ ^ 2 := by omega
    have hβ_le_m : β ≤ m := by rw [hm_eq]; exact Nat.le_mul_of_pos_left β hα
    exact ⟨β, α, γ, δ, hβ_le_m, hα, hδ, hαδ, hβ2, hγ2⟩

private lemma pair_of_diff_prod {s t m n : ℕ} (ht : 0 < t) (hn : 0 < n) (hts : t < s)
    (hnm : n < m) (hcop1 : Nat.Coprime s t) (hcop2 : Nat.Coprime m n)
    (hdiff : s ^ 2 - t ^ 2 = m ^ 2 - n ^ 2) (hprod : s * t = 2 * m * n) :
    ∃ U V W Z : ℕ, U ≤ m ∧ 0 < V ∧ 0 < Z ∧ Nat.Coprime V Z ∧
      V ^ 2 + Z ^ 2 = U ^ 2 ∧ V ^ 2 + 4 * Z ^ 2 = W ^ 2 := by
  have h2st : 2 ∣ s * t := ⟨m * n, by linarith⟩
  rcases (Nat.Prime.dvd_mul Nat.prime_two).mp h2st with ⟨s', hs'⟩ | ⟨t', ht'⟩
  · subst hs'
    have hcop' : Nat.Coprime s' t := (Nat.coprime_mul_iff_left.mp hcop1).2
    exact pair_of_diff_prod_even_s (by omega) ht hn hts hnm hcop' hcop2 hdiff (by linarith)
  · subst ht'
    have hcop' : Nat.Coprime s t' := (Nat.coprime_mul_iff_right.mp hcop1).2
    exact pair_of_diff_prod_even_t (by omega) hn hts hnm hcop' hcop2 hdiff (by linarith)

private lemma no_pair_squares : ∀ U : ℕ, ∀ V W Z : ℕ,
    0 < V → 0 < Z → Nat.Coprime V Z →
    V ^ 2 + Z ^ 2 = U ^ 2 → V ^ 2 + 4 * Z ^ 2 = W ^ 2 → False := by
  intro U
  induction U using Nat.strong_induction_on with
  | h U ih =>
    intro V W Z hV hZ hcop h1 h2
    rcases Nat.mod_two_eq_zero_or_one V with hVeven | hVodd
    · obtain ⟨V', hV'⟩ : ∃ V', V = 2 * V' := ⟨V / 2, by omega⟩
      have hW2even : 2 ∣ W ^ 2 := ⟨2 * V' ^ 2 + 2 * Z ^ 2, by rw [← h2, hV']; ring⟩
      obtain ⟨W', hW'⟩ := Nat.Prime.dvd_of_dvd_pow Nat.prime_two hW2even
      have hV'_pos : 0 < V' := by omega
      have hcop' : Nat.Coprime Z V' :=
        (Nat.coprime_mul_iff_right.mp (hV' ▸ hcop.symm)).2
      have h1' : Z ^ 2 + V' ^ 2 = W' ^ 2 := by rw [hV', hW'] at h2; linarith
      have h2' : Z ^ 2 + 4 * V' ^ 2 = U ^ 2 := by rw [hV'] at h1; linarith
      have hW'_lt : W' < U := by
        have : W' ^ 2 < U ^ 2 := by nlinarith [sq_pos_of_pos hV'_pos]
        nlinarith
      exact ih W' hW'_lt Z U V' hZ hV'_pos hcop' h1' h2'
    · obtain ⟨m, n, hn_pos, hnm, hcop_mn, hU_eq, hV_eq, hZ_eq⟩ :=
        pyth_param_odd hV hZ hcop hVodd h1
      have hWodd : W % 2 = 1 := by
        rcases sq_mod_four V with ⟨h0, _⟩ | ⟨_, hV4⟩
        · omega
        · rcases sq_mod_four W with ⟨_, hW4⟩ | ⟨h1, _⟩
          · omega
          · exact h1
      have hVW : V < W := by nlinarith [sq_pos_of_pos hZ]
      have hcopWV : Nat.Coprime W V := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
        have hpW : p ∣ W := dvd_trans hpd (Nat.gcd_dvd_left W V)
        have hpV : p ∣ V := dvd_trans hpd (Nat.gcd_dvd_right W V)
        have hp2 : p ≠ 2 := fun h2p => by subst h2p; omega
        have hp4Z2 : p ∣ 4 * Z ^ 2 := by
          have : 4 * Z ^ 2 = W ^ 2 - V ^ 2 := by omega
          rw [this]
          exact Nat.dvd_sub (dvd_pow hpW (by decide : 2 ≠ 0)) (dvd_pow hpV (by decide : 2 ≠ 0))
        have hp_cop2 : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr fun h2p =>
          hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2p)
        have hpZ2 : p ∣ Z ^ 2 :=
          (hp_cop2.pow_right 2).dvd_of_dvd_mul_left (by simpa using hp4Z2)
        exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpV (hp.dvd_of_dvd_pow hpZ2))
      have hcopHalf : Nat.Coprime ((W + V) / 2) ((W - V) / 2) :=
        coprime_half_add_sub hVW hWodd hVodd hcopWV
      have hprod : ((W + V) / 2) * ((W - V) / 2) = Z ^ 2 := by
        have h1' : 2 * ((W + V) / 2) = W + V := by omega
        have h2' : 2 * ((W - V) / 2) = W - V := by omega
        have h3' : (W + V) * (W - V) = 4 * Z ^ 2 := by
          zify [hVW.le] at h2 ⊢
          linear_combination -h2
        have h4' : 4 * (((W + V) / 2) * ((W - V) / 2)) = 4 * Z ^ 2 := by
          calc 4 * (((W + V) / 2) * ((W - V) / 2))
              = (2 * ((W + V) / 2)) * (2 * ((W - V) / 2)) := by ring
            _ = (W + V) * (W - V) := by rw [h1', h2']
            _ = 4 * Z ^ 2 := h3'
        omega
      obtain ⟨s, t, hs, ht⟩ := exists_sq_of_coprime_mul_sq (by omega) (by omega) hprod hcopHalf
      have ht_pos : 0 < t := Nat.pos_of_ne_zero fun h0 => by rw [h0] at ht; omega
      have hts : t < s := by
        have hts2 : t ^ 2 < s ^ 2 := by omega
        nlinarith only [hts2]
      have hcop_st : Nat.Coprime s t := by
        have hst2 : Nat.Coprime (s ^ 2) (t ^ 2) := by rwa [← hs, ← ht]
        exact (Nat.coprime_pow_left_iff (by decide : 0 < 2) s t).mp
          ((Nat.coprime_pow_right_iff (by decide : 0 < 2) (s ^ 2) t).mp hst2)
      have hdiff_st : s ^ 2 - t ^ 2 = m ^ 2 - n ^ 2 := by omega
      have hprod_st : s * t = 2 * m * n := by
        have hst_sq : (s * t) ^ 2 = Z ^ 2 := by rw [← hprod, hs, ht]; ring
        have hstZ : s * t = Z := (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp hst_sq
        omega
      obtain ⟨U', V', W', Z', hU'le, hV', hZ', hcop', h1', h2'⟩ :=
        pair_of_diff_prod ht_pos hn_pos hts hnm hcop_st hcop_mn hdiff_st hprod_st
      have hm_lt_U : m < U := by
        rw [hU_eq]
        have : m ≤ m ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) m
        have : 0 < n ^ 2 := by positivity
        omega
      exact ih U' (lt_of_le_of_lt hU'le hm_lt_U) V' W' Z' hV' hZ' hcop' h1' h2'

private lemma no_two_diff_prod {p q x y : ℕ} (hq : 0 < q) (hx : 0 < x) (hqp : q < p) (hxy : x < y)
    (hcop_pq : Nat.Coprime p q) (hcop_xy : Nat.Coprime x y)
    (h1 : p ^ 2 - q ^ 2 = x * y) (h2 : y ^ 2 - x ^ 2 = 2 * p * q) : False := by
  have hy2 : x ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left hxy.le 2
  have h2_add : y ^ 2 = x ^ 2 + 2 * p * q := by omega
  have hxy_par : x % 2 = y % 2 := by
    have hev : (2 * p * q) % 2 = 0 := by rw [mul_assoc]; exact Nat.mul_mod_right 2 (p * q)
    have hmod2 : y ^ 2 % 2 = x ^ 2 % 2 := by omega
    rcases sq_mod_four x with ⟨hx0, hx4⟩ | ⟨hx1, hx4⟩ <;>
    rcases sq_mod_four y with ⟨hy0, hy4⟩ | ⟨hy1, hy4⟩ <;> omega
  have hx_odd : x % 2 = 1 := by
    by_contra h
    have hx0 : x % 2 = 0 := by omega
    have hy0 : y % 2 = 0 := by omega
    have h2g : 2 ∣ 1 := hcop_xy.gcd_eq_one ▸
      Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hx0) (Nat.dvd_of_mod_eq_zero hy0)
    omega
  have hy_odd : y % 2 = 1 := by omega
  let X := (y + x) / 2
  let Y := (y - x) / 2
  have hY_pos : 0 < Y := by omega
  have hYX : Y < X := by omega
  have hcopXY : Nat.Coprime X Y := coprime_half_add_sub hxy hy_odd hx_odd hcop_xy.symm
  have hX2 : 2 * X = y + x := by omega
  have hY2 : 2 * Y = y - x := by omega
  have hXY_diff : X ^ 2 - Y ^ 2 = x * y := by
    have hY2X2 : Y ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left hYX.le 2
    have h4 : 4 * (X ^ 2 - Y ^ 2) = 4 * (x * y) := by
      zify [hY2X2, hxy.le] at hX2 hY2 ⊢
      linear_combination (2 * (X : ℤ) + (y : ℤ) + (x : ℤ)) * hX2 -
        (2 * (Y : ℤ) + (y : ℤ) - (x : ℤ)) * hY2
    omega
  have hdiffXY : p ^ 2 - q ^ 2 = X ^ 2 - Y ^ 2 := by omega
  have hprodXY : p * q = 2 * X * Y := by
    have h4 : 4 * (X * Y) = y ^ 2 - x ^ 2 := by
      zify [hy2, hxy.le] at hX2 hY2 ⊢
      linear_combination (2 * (Y : ℤ)) * hX2 + ((y : ℤ) + (x : ℤ)) * hY2
    linarith [h4, h2]
  obtain ⟨U, V, W, Z, _, hV, hZ, hcop', h1', h2'⟩ :=
    pair_of_diff_prod hq hY_pos hqp hYX hcop_pq hcopXY hdiffXY hprodXY
  exact no_pair_squares U V W Z hV hZ hcop' h1' h2'

private lemma no_four_squares_ap_prim {a b c e d : ℕ} (hd : 0 < d) (hcop_ab : Nat.Coprime a b)
    (h1 : b ^ 2 = a ^ 2 + d) (h2 : c ^ 2 = b ^ 2 + d) (h3 : e ^ 2 = c ^ 2 + d) : False := by
  have ha_pos : 0 < a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    rw [ha0] at hcop_ab h1
    have hb1 : b = 1 := by simpa [Nat.coprime_zero_left] using hcop_ab
    have hc2 : c ^ 2 = 2 := by rw [hb1] at h1 h2; omega
    have : c ≤ 1 ∨ 2 ≤ c := by omega
    rcases this with h | h <;> nlinarith
  have hab : a < b := by nlinarith
  have hbc : b < c := by nlinarith
  have hce : c < e := by nlinarith
  have ha_odd : a % 2 = 1 := by
    rcases sq_mod_four a with ⟨ha0, ha4⟩ | ⟨ha1, _⟩
    · rcases sq_mod_four b with ⟨hb0, _⟩ | ⟨_, hb4⟩
      · have : 2 ∣ 1 := hcop_ab.gcd_eq_one ▸
          Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero ha0) (Nat.dvd_of_mod_eq_zero hb0)
        omega
      · rcases sq_mod_four c with ⟨_, hc4⟩ | ⟨_, hc4⟩ <;> omega
    · exact ha1
  have hb_odd : b % 2 = 1 := by
    rcases sq_mod_four a with ⟨_, _⟩ | ⟨_, ha4⟩
    · omega
    · rcases sq_mod_four b with ⟨_, hb4⟩ | ⟨hb1, _⟩
      · rcases sq_mod_four c with ⟨_, hc4⟩ | ⟨_, hc4⟩ <;> omega
      · exact hb1
  have hc_odd : c % 2 = 1 := by
    rcases sq_mod_four a with ⟨_, _⟩ | ⟨_, ha4⟩
    · omega
    · rcases sq_mod_four b with ⟨_, _⟩ | ⟨_, hb4⟩
      · omega
      · rcases sq_mod_four c with ⟨_, hc4⟩ | ⟨hc1, _⟩
        · omega
        · exact hc1
  have he_odd : e % 2 = 1 := by
    rcases sq_mod_four b with ⟨_, _⟩ | ⟨_, hb4⟩
    · omega
    · rcases sq_mod_four c with ⟨_, _⟩ | ⟨_, hc4⟩
      · omega
      · rcases sq_mod_four e with ⟨_, he4⟩ | ⟨he1, _⟩
        · omega
        · exact he1
  have hcop_ac : Nat.Coprime a c := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hpa : p ∣ a := dvd_trans hpd (Nat.gcd_dvd_left a c)
    have hpc : p ∣ c := dvd_trans hpd (Nat.gcd_dvd_right a c)
    have hp2 : p ≠ 2 := fun h2p => by subst h2p; omega
    have hp2b2 : p ∣ 2 * b ^ 2 := by
      have : 2 * b ^ 2 = a ^ 2 + c ^ 2 := by omega
      rw [this]
      exact Nat.dvd_add (dvd_pow hpa (by decide : 2 ≠ 0)) (dvd_pow hpc (by decide : 2 ≠ 0))
    have hpb2 : p ∣ b ^ 2 :=
      (hp.coprime_iff_not_dvd.mpr fun h2p =>
        hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2p)).dvd_of_dvd_mul_left hp2b2
    exact hp.not_dvd_one (hcop_ab.gcd_eq_one ▸ Nat.dvd_gcd hpa (hp.dvd_of_dvd_pow hpb2))
  have hcop_be : Nat.Coprime b e := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hpb : p ∣ b := dvd_trans hpd (Nat.gcd_dvd_left b e)
    have hpe : p ∣ e := dvd_trans hpd (Nat.gcd_dvd_right b e)
    have hp2 : p ≠ 2 := fun h2p => by subst h2p; omega
    have hp2c2 : p ∣ 2 * c ^ 2 := by
      have : 2 * c ^ 2 = b ^ 2 + e ^ 2 := by omega
      rw [this]
      exact Nat.dvd_add (dvd_pow hpb (by decide : 2 ≠ 0)) (dvd_pow hpe (by decide : 2 ≠ 0))
    have hpc2 : p ∣ c ^ 2 :=
      (hp.coprime_iff_not_dvd.mpr fun h2p =>
        hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2p)).dvd_of_dvd_mul_left hp2c2
    have hpc : p ∣ c := hp.dvd_of_dvd_pow hpc2
    have hpa2 : p ∣ a ^ 2 := by
      have : a ^ 2 = 2 * b ^ 2 - c ^ 2 := by omega
      rw [this]
      exact Nat.dvd_sub (dvd_mul_of_dvd_right (dvd_pow hpb (by decide : 2 ≠ 0)) 2)
        (dvd_pow hpc (by decide : 2 ≠ 0))
    exact hp.not_dvd_one (hcop_ab.gcd_eq_one ▸ Nat.dvd_gcd (hp.dvd_of_dvd_pow hpa2) hpb)
  let u := (c + a) / 2
  let v := (c - a) / 2
  let r := (e + b) / 2
  let s := (e - b) / 2
  have hv_pos : 0 < v := by omega
  have hu_pos : 0 < u := by omega
  have hs_pos : 0 < s := by omega
  have hr_pos : 0 < r := by omega
  have hcop_uv : Nat.Coprime u v := coprime_half_add_sub (lt_trans hab hbc) hc_odd ha_odd hcop_ac.symm
  have hcop_rs : Nat.Coprime r s := coprime_half_add_sub (lt_trans hbc hce) he_odd hb_odd hcop_be.symm
  have hu2 : 2 * u = c + a := by omega
  have hv2 : 2 * v = c - a := by omega
  have hr2 : 2 * r = e + b := by omega
  have hs2 : 2 * s = e - b := by omega
  have huv_eq_rs : u * v = r * s := by
    have h4 : 4 * (u * v) = 4 * (r * s) := by
      zify [(lt_trans hab hbc).le, (lt_trans hbc hce).le] at hu2 hv2 hr2 hs2 h1 h2 h3 ⊢
      linear_combination (2 * (v : ℤ)) * hu2 + ((c : ℤ) + (a : ℤ)) * hv2 -
        (2 * (s : ℤ)) * hr2 - ((e : ℤ) + (b : ℤ)) * hs2 + h1 + h2 - h2 - h3
    omega
  have hrs_sq : r ^ 2 + s ^ 2 = (u + v) ^ 2 := by
    have h4 : 4 * (r ^ 2 + s ^ 2) = 4 * (u + v) ^ 2 := by
      have huv_c : u + v = c := by omega
      zify [(lt_trans hbc hce).le] at hr2 hs2 h2 h3 huv_c ⊢
      linear_combination (2 * (r : ℤ) + (e : ℤ) + (b : ℤ)) * hr2 +
        (2 * (s : ℤ) + (e : ℤ) - (b : ℤ)) * hs2 + 2 * h3 - 2 * h2 -
        4 * ((u : ℤ) + (v : ℤ) + (c : ℤ)) * huv_c
    omega
  obtain ⟨p, q, x, y, hp, hq, hx, hy, hu_eq, hr_eq, hs_eq, hv_eq, hcop_pq, hcop_xy, _, _⟩ :=
    coprime_four_factor hu_pos hv_pos hr_pos hs_pos huv_eq_rs hcop_uv hcop_rs
  have hkeyZ : ((p : ℤ) ^ 2 - (q : ℤ) ^ 2) * ((y : ℤ) ^ 2 - (x : ℤ) ^ 2) =
      2 * (p : ℤ) * (q : ℤ) * (x : ℤ) * (y : ℤ) := by
    have hZ : ((r : ℤ) ^ 2 + (s : ℤ) ^ 2) = ((u : ℤ) + (v : ℤ)) ^ 2 := by exact_mod_cast hrs_sq
    rw [hr_eq, hs_eq, hu_eq, hv_eq] at hZ
    push_cast at hZ
    linear_combination hZ
  have hqp : q < p := by
    have h1' : q * y < p * x := by omega
    have h2' : q * x < p * y := by omega
    have h3' : q ^ 2 * (x * y) < p ^ 2 * (x * y) := by
      calc q ^ 2 * (x * y) = (q * y) * (q * x) := by ring
        _ < (p * x) * (p * y) := Nat.mul_lt_mul'' h1' h2'
        _ = p ^ 2 * (x * y) := by ring
    have h4' : q ^ 2 < p ^ 2 := Nat.lt_of_mul_lt_mul_right h3'
    nlinarith only [h4']
  have hxy : x < y := by
    have hpq_pos : 0 < (p : ℤ) ^ 2 - (q : ℤ) ^ 2 := by
      have : (q : ℤ) < (p : ℤ) := by exact_mod_cast hqp
      have : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
      nlinarith only [‹(q : ℤ) < (p : ℤ)›, ‹(0 : ℤ) < (q : ℤ)›]
    have hrhs_pos : 0 < 2 * (p : ℤ) * (q : ℤ) * (x : ℤ) * (y : ℤ) := by positivity
    have hyx_pos : 0 < (y : ℤ) ^ 2 - (x : ℤ) ^ 2 := by nlinarith only [hkeyZ, hpq_pos, hrhs_pos]
    have : (x : ℤ) < (y : ℤ) := by nlinarith only [hyx_pos, show (0 : ℤ) < (x : ℤ) by exact_mod_cast hx, show (0 : ℤ) < (y : ℤ) by exact_mod_cast hy]
    exact_mod_cast this
  have hkey : (p ^ 2 - q ^ 2) * (y ^ 2 - x ^ 2) = 2 * (p * q) * (x * y) := by
    have h1' : q ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hqp.le 2
    have h2' : x ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left hxy.le 2
    zify [h1', h2']
    linear_combination hkeyZ
  have hcop_sub_pq : Nat.Coprime (p ^ 2 - q ^ 2) (p * q) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨r0, hr0, hdv⟩ := Nat.exists_prime_and_dvd hne
    have h1' : r0 ∣ p ^ 2 - q ^ 2 := dvd_trans hdv (Nat.gcd_dvd_left _ _)
    have h2' : r0 ∣ p * q := dvd_trans hdv (Nat.gcd_dvd_right _ _)
    have hq2p2 : q ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hqp.le 2
    rcases hr0.dvd_mul.mp h2' with hrp | hrq
    · have : r0 ∣ q ^ 2 := by
        have heq : q ^ 2 = p ^ 2 - (p ^ 2 - q ^ 2) := by omega
        rw [heq]; exact Nat.dvd_sub (dvd_pow hrp (by decide : 2 ≠ 0)) h1'
      exact hr0.not_dvd_one (hcop_pq.gcd_eq_one ▸ Nat.dvd_gcd hrp (hr0.dvd_of_dvd_pow this))
    · have : r0 ∣ p ^ 2 := by
        have heq : p ^ 2 = (p ^ 2 - q ^ 2) + q ^ 2 := by omega
        rw [heq]; exact Nat.dvd_add h1' (dvd_pow hrq (by decide : 2 ≠ 0))
      exact hr0.not_dvd_one (hcop_pq.gcd_eq_one ▸ Nat.dvd_gcd (hr0.dvd_of_dvd_pow this) hrq)
  have hcop_sub_xy : Nat.Coprime (y ^ 2 - x ^ 2) (x * y) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨r0, hr0, hdv⟩ := Nat.exists_prime_and_dvd hne
    have h1' : r0 ∣ y ^ 2 - x ^ 2 := dvd_trans hdv (Nat.gcd_dvd_left _ _)
    have h2' : r0 ∣ x * y := dvd_trans hdv (Nat.gcd_dvd_right _ _)
    have hx2y2 : x ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left hxy.le 2
    rcases hr0.dvd_mul.mp h2' with hrx | hry
    · have : r0 ∣ y ^ 2 := by
        have heq : y ^ 2 = (y ^ 2 - x ^ 2) + x ^ 2 := by omega
        rw [heq]; exact Nat.dvd_add h1' (dvd_pow hrx (by decide : 2 ≠ 0))
      exact hr0.not_dvd_one (hcop_xy.gcd_eq_one ▸ Nat.dvd_gcd hrx (hr0.dvd_of_dvd_pow this))
    · have : r0 ∣ x ^ 2 := by
        have heq : x ^ 2 = y ^ 2 - (y ^ 2 - x ^ 2) := by omega
        rw [heq]; exact Nat.dvd_sub (dvd_pow hry (by decide : 2 ≠ 0)) h1'
      exact hr0.not_dvd_one (hcop_xy.gcd_eq_one ▸ Nat.dvd_gcd (hr0.dvd_of_dvd_pow this) hry)
  obtain ⟨k1, hk1⟩ : x * y ∣ p ^ 2 - q ^ 2 :=
    hcop_sub_xy.symm.dvd_of_dvd_mul_right ⟨2 * (p * q), by rw [hkey]; ring⟩
  obtain ⟨k2, hk2⟩ : p * q ∣ y ^ 2 - x ^ 2 :=
    hcop_sub_pq.symm.dvd_of_dvd_mul_left ⟨2 * (x * y), by rw [hkey]; ring⟩
  have hk_prod : k1 * k2 = 2 := by
    have hpos : 0 < (p * q) * (x * y) := by positivity
    apply Nat.eq_of_mul_eq_mul_left hpos
    calc ((p * q) * (x * y)) * (k1 * k2)
        = (x * y * k1) * (p * q * k2) := by ring
      _ = (p ^ 2 - q ^ 2) * (y ^ 2 - x ^ 2) := by rw [← hk1, ← hk2]
      _ = 2 * (p * q) * (x * y) := hkey
      _ = ((p * q) * (x * y)) * 2 := by ring
  have hk1_le : k1 ≤ 2 := Nat.le_of_dvd (by decide) ⟨k2, hk_prod.symm⟩
  have hcases : (k1 = 1 ∧ k2 = 2) ∨ (k1 = 2 ∧ k2 = 1) := by
    rcases (show k1 = 0 ∨ k1 = 1 ∨ k1 = 2 by omega) with h0 | h1' | h2'
    · rw [h0, zero_mul] at hk_prod; omega
    · exact Or.inl ⟨h1', by rw [h1', one_mul] at hk_prod; exact hk_prod⟩
    · exact Or.inr ⟨h2', by rw [h2'] at hk_prod; omega⟩
  rcases hcases with ⟨h1k, h2k⟩ | ⟨h1k, h2k⟩
  · exact no_two_diff_prod hq hx hqp hxy hcop_pq hcop_xy
      (by rw [hk1, h1k, mul_one]) (by rw [hk2, h2k]; ring)
  · exact no_two_diff_prod hx hq hxy hqp hcop_xy.symm hcop_pq.symm
      (by rw [hk2, h2k, mul_one, mul_comm]) (by rw [hk1, h1k]; ring)

private lemma no_four_squares_ap_nat (a b c e d : ℕ) (hd : 0 < d)
    (h1 : b ^ 2 = a ^ 2 + d) (h2 : c ^ 2 = b ^ 2 + d) (h3 : e ^ 2 = c ^ 2 + d) : False := by
  have hb_pos : 0 < b := by nlinarith
  let g := Nat.gcd a b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a hb_pos
  have hga : g ∣ a := Nat.gcd_dvd_left a b
  have hgb : g ∣ b := Nat.gcd_dvd_right a b
  have hgd : g ^ 2 ∣ d := by
    have : d = b ^ 2 - a ^ 2 := by omega
    rw [this]
    exact Nat.dvd_sub (pow_dvd_pow_of_dvd hgb 2) (pow_dvd_pow_of_dvd hga 2)
  have hgc : g ∣ c := by
    have : g ^ 2 ∣ c ^ 2 := by rw [h2]; exact Nat.dvd_add (pow_dvd_pow_of_dvd hgb 2) hgd
    exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp this
  have hge : g ∣ e := by
    have : g ^ 2 ∣ e ^ 2 := by rw [h3]; exact Nat.dvd_add (pow_dvd_pow_of_dvd hgc 2) hgd
    exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp this
  let a' := a / g
  let b' := b / g
  let c' := c / g
  let e' := e / g
  let d' := d / g ^ 2
  have ha_eq : g * a' = a := Nat.mul_div_cancel' hga
  have hb_eq : g * b' = b := Nat.mul_div_cancel' hgb
  have hc_eq : g * c' = c := Nat.mul_div_cancel' hgc
  have he_eq : g * e' = e := Nat.mul_div_cancel' hge
  have hd_eq : g ^ 2 * d' = d := Nat.mul_div_cancel' hgd
  have hg2_pos : 0 < g ^ 2 := by positivity
  have hd' : 0 < d' := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hd_eq; omega
  have h1' : b' ^ 2 = a' ^ 2 + d' := by
    apply Nat.eq_of_mul_eq_mul_left hg2_pos
    calc g ^ 2 * b' ^ 2 = (g * b') ^ 2 := by ring
      _ = b ^ 2 := by rw [hb_eq]
      _ = a ^ 2 + d := h1
      _ = (g * a') ^ 2 + g ^ 2 * d' := by rw [ha_eq, hd_eq]
      _ = g ^ 2 * (a' ^ 2 + d') := by ring
  have h2' : c' ^ 2 = b' ^ 2 + d' := by
    apply Nat.eq_of_mul_eq_mul_left hg2_pos
    calc g ^ 2 * c' ^ 2 = (g * c') ^ 2 := by ring
      _ = c ^ 2 := by rw [hc_eq]
      _ = b ^ 2 + d := h2
      _ = (g * b') ^ 2 + g ^ 2 * d' := by rw [hb_eq, hd_eq]
      _ = g ^ 2 * (b' ^ 2 + d') := by ring
  have h3' : e' ^ 2 = c' ^ 2 + d' := by
    apply Nat.eq_of_mul_eq_mul_left hg2_pos
    calc g ^ 2 * e' ^ 2 = (g * e') ^ 2 := by ring
      _ = e ^ 2 := by rw [he_eq]
      _ = c ^ 2 + d := h3
      _ = (g * c') ^ 2 + g ^ 2 * d' := by rw [hc_eq, hd_eq]
      _ = g ^ 2 * (c' ^ 2 + d') := by ring
  exact no_four_squares_ap_prim hd' (Nat.coprime_div_gcd_div_gcd hg_pos) h1' h2' h3'

theorem OMA.solution : OMA.R_oeis_a221671_R1.H1 := by
  intro i d hd
  by_contra hgt
  have h4 : 4 ≤ numSq 4 i d := by omega
  unfold numSq at h4
  set S : Set ℕ := {t : ℕ | t < 4 ∧ IsSquare (i + (t : ℤ) * d)}
  have hsub : S ⊆ (Finset.range 4 : Set ℕ) := fun t ht => by
    simp only [Finset.coe_range, Set.mem_Iio]
    exact ht.1
  have hcard_le : S.ncard ≤ 4 := by
    calc S.ncard ≤ (Finset.range 4 : Set ℕ).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = 4 := by rw [Set.ncard_coe_finset, Finset.card_range]
  have hcard_eq : S.ncard = (Finset.range 4 : Set ℕ).ncard := by
    rw [Set.ncard_coe_finset, Finset.card_range]; omega
  have hSeq : S = (Finset.range 4 : Set ℕ) :=
    Set.eq_of_subset_of_ncard_le hsub (le_of_eq hcard_eq.symm) (Finset.finite_toSet _)
  have hmem : ∀ t : ℕ, t < 4 → IsSquare (i + (t : ℤ) * d) := by
    intro t ht
    have : t ∈ S := by
      rw [hSeq, Finset.mem_coe, Finset.mem_range]
      exact ht
    exact this.2
  obtain ⟨r0, hr0⟩ := hmem 0 (by decide)
  obtain ⟨r1, hr1⟩ := hmem 1 (by decide)
  obtain ⟨r2, hr2⟩ := hmem 2 (by decide)
  obtain ⟨r3, hr3⟩ := hmem 3 (by decide)
  have hnat_sq : ∀ (x r : ℤ), x = r * r → x = ((r.natAbs : ℕ) : ℤ) ^ 2 := by
    intro x r hx
    rw [hx, sq]
    exact (Int.natAbs_mul_self (a := r)).symm
  have ha := hnat_sq _ r0 hr0
  have hb := hnat_sq _ r1 hr1
  have hc := hnat_sq _ r2 hr2
  have he := hnat_sq _ r3 hr3
  rw [Nat.cast_zero, zero_mul, add_zero] at ha
  rw [Nat.cast_one, one_mul] at hb
  rw [Nat.cast_ofNat] at hc he
  have hd_nat : d = (d.toNat : ℤ) := (Int.toNat_of_nonneg hd.le).symm
  have hd_pos : 0 < d.toNat := by omega
  have h1 : r1.natAbs ^ 2 = r0.natAbs ^ 2 + d.toNat := by
    exact_mod_cast (show ((r1.natAbs : ℤ) ^ 2) = (r0.natAbs : ℤ) ^ 2 + (d.toNat : ℤ) by
      linarith only [ha, hb, hd_nat])
  have h2 : r2.natAbs ^ 2 = r1.natAbs ^ 2 + d.toNat := by
    exact_mod_cast (show ((r2.natAbs : ℤ) ^ 2) = (r1.natAbs : ℤ) ^ 2 + (d.toNat : ℤ) by
      linarith only [hb, hc, hd_nat])
  have h3 : r3.natAbs ^ 2 = r2.natAbs ^ 2 + d.toNat := by
    exact_mod_cast (show ((r3.natAbs : ℤ) ^ 2) = (r2.natAbs : ℤ) ^ 2 + (d.toNat : ℤ) by
      linarith only [hc, he, hd_nat])
  exact no_four_squares_ap_nat r0.natAbs r1.natAbs r2.natAbs r3.natAbs d.toNat hd_pos h1 h2 h3
