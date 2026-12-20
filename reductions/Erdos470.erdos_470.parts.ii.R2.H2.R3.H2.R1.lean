import OMAReductions.R_Erdos470_erdos_470_parts_ii_R2_H2_R3
import Mathlib

/-!
# Counting prime powers along an explicit quotient row

Credit: @ihor-sokoliuk

The two strict inequalities give an exact interval of indices. The
interval contains the last floor(M/(d+1)) indices, including j=M,
and at most one earlier index. Primality of a row value forces the
nonzero remainder. A sufficient distribution input counts prime powers,
with the proper powers removed by separation for each fixed exponent.
-/

namespace OMA.R_Erdos470_erdos_470_parts_ii_R2_H2_R3_H2_R1

/-- A sufficient prime-power count. J is the least permitted index and
M*p/d is the largest quotient. This is stronger than needing one prime. -/
def H1 : Prop :=
  ∀ K : ℕ, ∃ k d : ℕ, K ≤ k ∧ 4 ≤ k ∧ 2 ≤ d ∧
    let M := 2 ^ (k + 1) - 1
    let p := M + d
    let C := M * (p + 1)
    let J := (d * (C / (d + 1) + 1) - 1) / p + 1
    M ^ 2 ≤ d ^ 3 ∧ d ^ 3 ≤ 8 * M ^ 2 ∧ p.Prime ∧
      ∃ A ⊆ (Finset.Icc J M).image (fun j => j * p / d),
        Nat.log 2 (M * p / d) - 1 < A.card ∧ ∀ q ∈ A, IsPrimePow q

/-- A logarithmic upper bound for proper powers in the open quotient window. -/
def H2 : Prop :=
  ∀ (d C U : ℕ) (A : Finset ℕ), 2 ≤ d → C ≤ 4 * d ^ 3 →
    (∀ q ∈ A, C < (d + 1) * q ∧ d * q < C ∧ q ≤ U ∧
      ∃ a e : ℕ, 2 ≤ a ∧ 2 ≤ e ∧ a ^ e = q) →
    A.card ≤ Nat.log 2 U - 1

/-- Removing both floors at the lower endpoint requires the ceiling of
d times the first integer above C/(d+1), divided by p. -/
lemma lower_endpoint {d p : ℕ} (hd : 0 < d) (hp : 0 < p) (C j : ℕ) :
    C < (d + 1) * (j * p / d) ↔ (d * (C / (d + 1) + 1) - 1) / p + 1 ≤ j := by
  rw [mul_comm (d + 1), ← Nat.div_lt_iff_lt_mul (by omega : 0 < d + 1)]
  change (C / (d + 1) + 1 ≤ j * p / d) ↔ _ / p < j
  rw [Nat.le_div_iff_mul_le hd, mul_comm _ d, Nat.div_lt_iff_lt_mul hp]
  have : 0 < d * (C / (d + 1) + 1) := by positivity
  omega

lemma upper_endpoint {M d : ℕ} (hd : 0 < d) (hm : 0 < M) (j : ℕ) :
    d * (j * (M + d) / d) < M * (M + d + 1) ↔ j ≤ M := by
  have hdiv := Nat.div_add_mod (j * (M + d)) d
  have hmod := Nat.mod_lt (j * (M + d)) hd
  constructor
  · intro h
    by_contra! hgt
    have hmul := Nat.mul_le_mul_right (M + d) (show M + 1 ≤ j from hgt)
    nlinarith
  intro h
  have hmul := Nat.mul_le_mul_right (M + d) h
  rw [mul_add M (M + d) 1, mul_one]
  omega

lemma exact_window {M d : ℕ} (hd : 2 ≤ d) (hm : d < M) (j : ℕ) :
    let p := M + d
    let C := M * (p + 1)
    let J := (d * (C / (d + 1) + 1) - 1) / p + 1
    let q := j * p / d
    (C < (d + 1) * q ∧ d * q < C) ↔ j ∈ Finset.Icc J M := by
  dsimp only
  rw [lower_endpoint (by omega) (by omega), upper_endpoint (by omega) (by omega),
    Finset.mem_Icc]

/-- The complementary index i=M-j gives the exact excess, including the
remainder. No asymptotic estimate is used in testing the endpoints. -/
lemma excess {M d i : ℕ} (hi : i ≤ M) :
    let p := M + d
    let j := M - i
    let q := j * p / d
    d * q + (i * p + M + (j * M) % d) = M * (p + 1) := by
  dsimp only
  have hdiv := Nat.div_add_mod ((M - i) * (M + d)) d
  rw [show ((M - i) * (M + d)) % d = ((M - i) * M) % d by
    rw [mul_add, Nat.add_mul_mod_self_right]] at hdiv
  have hmul := congrArg (fun z => z * (M + d)) (Nat.sub_add_cancel hi)
  nlinarith

/-- All indices i below floor(M/(d+1)) work, without restrictions
on the residue. -/
lemma interior {M d i : ℕ} (hd : 2 ≤ d) (hi : i < M / (d + 1)) :
    let p := M + d
    let q := (M - i) * p / d
    let C := M * (p + 1)
    C < (d + 1) * q ∧ d * q < C := by
  have hstep := (Nat.le_div_iff_mul_le (by omega : 0 < d + 1)).mp
    (show i + 1 ≤ M / (d + 1) from hi)
  rw [mul_add, mul_one] at hstep
  have he := excess (M := M) (d := d) (i := i) (by omega)
  dsimp only at he ⊢
  have hq : (i + 1) * (M + d) ≤ (M - i) * (M + d) / d := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ (by omega)
  have hr := Nat.mod_lt ((M - i) * M) (by omega : 0 < d)
  rw [add_mul, one_mul] at hq
  rw [add_mul, one_mul]
  omega

lemma last_possible {M d i : ℕ} (hd : 2 ≤ d) (hi : i ≤ M)
    (h : M * (M + d + 1) < (d + 1) * ((M - i) * (M + d) / d)) :
    i * (d + 1) < M := by
  have he := excess (d := d) hi
  dsimp only at he
  rw [add_mul, one_mul] at h
  have hq : i * (M + d) < (M - i) * (M + d) / d := by omega
  have hh := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mp
    (show i * (M + d) + 1 ≤ (M - i) * (M + d) / d from hq)
  rw [add_mul, one_mul, mul_right_comm] at hh
  have hlt : i * d < M - i := by
    by_contra! hle
    have := Nat.mul_le_mul_right (M + d) hle
    omega
  rw [mul_add, mul_one]
  omega

/-- In particular, the endpoint j=M always passes the strict inequalities. -/
lemma at_top {M d : ℕ} (hd : 2 ≤ d) (hm : d < M) :
    let q := M * (M + d) / d
    let C := M * (M + d + 1)
    C < (d + 1) * q ∧ d * q < C := by
  exact interior (M := M) (i := 0) hd
    ((Nat.le_div_iff_mul_le (by omega : 0 < d + 1)).mpr (by omega))

lemma row_strict {M d : ℕ} (hd : 2 ≤ d) :
    StrictMono (fun j => j * (M + d) / d) := by
  intro a b hab
  change a * (M + d) / d < b * (M + d) / d
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mpr
  have h1 := Nat.mul_le_mul_right (M + d) (show a + 1 ≤ b from hab)
  have h2 := Nat.mod_lt (b * (M + d)) (by omega : 0 < d)
  have h3 := Nat.div_add_mod' (b * (M + d)) d
  rw [add_mul, one_mul] at h1
  omega

/-- The exact row consists of either s or s+1 distinct numbers. -/
lemma row_size {M d : ℕ} (hd : 2 ≤ d) (hm : d < M) :
    let p := M + d
    let C := M * (p + 1)
    let J := (d * (C / (d + 1) + 1) - 1) / p + 1
    let A := (Finset.Icc J M).image (fun j => j * p / d)
    let s := M / (d + 1)
    A.card = s ∨ A.card = s + 1 := by
  let p := M + d
  let C := M * (p + 1)
  let J := (d * (C / (d + 1) + 1) - 1) / p + 1
  let s := M / (d + 1)
  have hs : 0 < s := (Nat.le_div_iff_mul_le (by omega : 0 < d + 1)).mpr (by omega)
  have le : s ≤ M := Nat.div_le_self _ _
  have hem : M - (s - 1) ∈ Finset.Icc J M :=
    (exact_window hd hm _).mp (interior (i := s - 1) hd (show s - 1 < s by omega))
  obtain ⟨hj, _⟩ := Finset.mem_Icc.mp hem
  have hJM : J ≤ M := by omega
  have hlow := ((exact_window hd hm J).mpr (Finset.mem_Icc.mpr ⟨le_rfl, hJM⟩)).1
  have hbound : M - J ≤ s := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < d + 1)).mpr
    apply le_of_lt
    apply last_possible hd (Nat.sub_le _ _)
    rwa [Nat.sub_sub_self hJM]
  dsimp only
  rw [Finset.card_image_iff.mpr (row_strict (M := M) hd).injective.injOn, Nat.card_Icc]
  change M + 1 - J = s ∨ M + 1 - J = s + 1
  omega

/-- Cubic scaling makes the interval long on the dyadic sequence. -/
lemma width_growth {M d : ℕ} (hd : 2 ≤ d) (hu : d ^ 3 ≤ 8 * M ^ 2) :
    M < 27 * (M / (d + 1) + 1) ^ 3 := by
  let s := M / (d + 1)
  have cmp := Nat.pow_le_pow_left (show 2 * (d + 1) ≤ 3 * d by omega) 3
  rw [mul_pow, mul_pow] at cmp
  have hd3 : (d + 1) ^ 3 ≤ 27 * M ^ 2 := by omega
  have hlt : M < (d + 1) * (s + 1) := Nat.lt_mul_div_succ M (by omega)
  have cube : M ^ 3 < ((d + 1) * (s + 1)) ^ 3 := by gcongr
  rw [mul_pow] at cube
  apply Nat.lt_of_mul_lt_mul_left (a := M ^ 2)
  calc
    _ = M ^ 3 := by ring
    _ < _ := cube
    _ ≤ 27 * M ^ 2 * (s + 1) ^ 3 := Nat.mul_le_mul_right _ hd3
    _ = _ := by dsimp [s]; ring

/-- For even d and i the complementary index gives an odd numerator.
In particular this covers i=0, the top index. -/
lemma even_offset {M d i : ℕ} (hm : Odd M) (hd : Even d) (hi : Even i) (hle : i ≤ M) :
    0 < ((M - i) * (M + d)) % d := by
  rw [Nat.odd_iff] at hm
  rw [Nat.even_iff] at hd hi
  have odd : (M - i) * (M + d) % 2 = 1 := by
    rw [Nat.mul_mod, show (M - i) % 2 = 1 by omega, show (M + d) % 2 = 1 by omega]
  by_contra! he
  have dvd : 2 ∣ (M - i) * (M + d) :=
    (Nat.dvd_of_mod_eq_zero hd).trans (Nat.dvd_of_mod_eq_zero (by omega))
  omega

/-- A prime row value above p cannot come from an exact division. -/
lemma prime_remainder {p d j : ℕ} (hd : 2 ≤ d) (hpd : d < p)
    (hp : p.Prime) (hq : (j * p / d).Prime) (hlt : p < j * p / d) :
    0 < (j * p) % d := by
  by_contra! hzero
  have hmul : d * (j * p / d) = j * p := by
    have := Nat.div_add_mod (j * p) d
    omega
  have div : p ∣ d * (j * p / d) := by rw [hmul]; exact dvd_mul_left _ _
  rcases hp.dvd_mul.mp div with h | h
  · exact hpd.not_ge (Nat.le_of_dvd (by omega) h)
  exact hlt.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)

lemma scale {M d : ℕ} (hm : 31 ≤ M)
    (hl : M ^ 2 ≤ d ^ 3) (hu : d ^ 3 ≤ 8 * M ^ 2) :
    d < M ∧ M * (M + d + 1) ≤ 4 * d ^ 3 := by
  have lt : d < M := by
    by_contra! h
    have hpow := (Nat.pow_le_pow_left h 3).trans hu
    have hlt := Nat.mul_lt_mul_of_pos_right (show 8 < M by omega)
      (by positivity : 0 < M ^ 2)
    nlinarith
  refine ⟨lt, ?_⟩
  have h1 := Nat.mul_le_mul_left M (show d + 1 ≤ M from lt)
  nlinarith

lemma count_yields_prime (h2 : H2) {d C U : ℕ} {A : Finset ℕ}
    (hd : 2 ≤ d) (hc : C ≤ 4 * d ^ 3)
    (ha : ∀ q ∈ A, C < (d + 1) * q ∧ d * q < C ∧ q ≤ U)
    (hcount : Nat.log 2 U - 1 < A.card) (hpow : ∀ q ∈ A, IsPrimePow q) :
    ∃ q ∈ A, q.Prime := by
  by_contra! hn
  apply hcount.not_ge
  apply h2 d C U A hd hc
  intro q hq
  obtain ⟨lo, hi, le⟩ := ha q hq
  obtain ⟨a, e, hp, he, eq⟩ := (isPrimePow_nat_iff q).mp (hpow q hq)
  have ne : e ≠ 1 := by
    intro h
    rw [h, pow_one] at eq
    exact hn q hq (eq ▸ hp)
  exact ⟨lo, hi, le, a, e, hp.two_le, by omega, eq⟩

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_parts_ii_R2_H2_R3.H2 := by
  intro h1 h2 K
  obtain ⟨k, d, hk, hk4, hd, data⟩ := h1 K
  let M := 2 ^ (k + 1) - 1
  let p := M + d
  let C := M * (p + 1)
  let J := (d * (C / (d + 1) + 1) - 1) / p + 1
  let U := M * p / d
  change M ^ 2 ≤ d ^ 3 ∧ d ^ 3 ≤ 8 * M ^ 2 ∧ p.Prime ∧
    ∃ A ⊆ (Finset.Icc J M).image (fun j => j * p / d),
      Nat.log 2 U - 1 < A.card ∧ ∀ q ∈ A, IsPrimePow q at data
  obtain ⟨lo, hi, hp, A, sub, cnt, pp⟩ := data
  have hM : 31 ≤ M := by
    have hx := Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ k + 1 by omega)
    dsimp [M]
    omega
  obtain ⟨hm, hc⟩ := scale hM lo hi
  have row : ∀ q ∈ A, C < (d + 1) * q ∧ d * q < C ∧ q ≤ U := by
    intro q hq
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (sub hq)
    obtain ⟨hlo, hhi⟩ := (exact_window hd hm j).mpr hj
    exact ⟨hlo, hhi, Nat.div_le_div_right (Nat.mul_le_mul_right p (Finset.mem_Icc.mp hj).2)⟩
  obtain ⟨q, hq, prime⟩ := count_yields_prime h2 hd hc row cnt pp
  obtain ⟨low, high, _⟩ := row q hq
  have lt : p < q := by
    have he : (d + 1) * p ≤ C :=
      Nat.mul_le_mul (show d + 1 ≤ M from hm) (Nat.le_succ _)
    exact Nat.lt_of_mul_lt_mul_left (he.trans_lt low)
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (sub hq)
  exact ⟨k, d, j, hk, hk4, hd, lo, hi, hp, prime, lt,
    prime_remainder (p := p) (j := j) hd (by dsimp [p]; omega) hp prime lt, low, high⟩

end OMA.R_Erdos470_erdos_470_parts_ii_R2_H2_R3_H2_R1

