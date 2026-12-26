import OMAReductions.R_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

-- Proof of mo-326123.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2:
-- no prime p in [7200000, 8400000) with p % 8 = 3 satisfies p ^ 9 ∣ 2 ^ ((p - 1) / 2) + 1.
-- Credit: @bigdegenenergy

namespace OMA.P_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

/-- Single radix-32 step of modular base-2 exponentiation. -/
private def step32 (x r m : ℕ) : ℕ :=
  let h1 := x * x % m
  let h2 := h1 * h1 % m
  let h3 := h2 * h2 % m
  let h4 := h3 * h3 % m
  let h5 := h4 * h4 % m
  (h5 * (2 ^ r)) % m

/-- Zero-recursion radix-32 base-2 modular exponentiation. -/
private def pow2ModFlat (e m : ℕ) : ℕ :=
  let a0 := step32 ((2 ^ (e / 32768)) % m) ((e / 1024) % 32) m
  let b0 := step32 a0 ((e / 32) % 32) m
  step32 b0 (e % 32) m

private theorem step32_eq (q r m : ℕ) :
    step32 ((2 ^ q) % m) r m = (2 ^ (32 * q + r)) % m := by
  unfold step32
  set h1 := (2 ^ q % m) * (2 ^ q % m) % m
  have hh1 : h1 = 2 ^ (2 * q) % m := by
    change (2 ^ q % m) * (2 ^ q % m) % m = _
    rw [← Nat.mul_mod, ← pow_add, two_mul]
  set h2 := h1 * h1 % m
  have hh2 : h2 = 2 ^ (4 * q) % m := by
    change h1 * h1 % m = _
    rw [hh1, ← Nat.mul_mod, ← pow_add, show 2 * q + 2 * q = 4 * q by ring]
  set h3 := h2 * h2 % m
  have hh3 : h3 = 2 ^ (8 * q) % m := by
    change h2 * h2 % m = _
    rw [hh2, ← Nat.mul_mod, ← pow_add, show 4 * q + 4 * q = 8 * q by ring]
  set h4 := h3 * h3 % m
  have hh4 : h4 = 2 ^ (16 * q) % m := by
    change h3 * h3 % m = _
    rw [hh3, ← Nat.mul_mod, ← pow_add, show 8 * q + 8 * q = 16 * q by ring]
  set h5 := h4 * h4 % m
  have hh5 : h5 = 2 ^ (32 * q) % m := by
    change h4 * h4 % m = _
    rw [hh4, ← Nat.mul_mod, ← pow_add, show 16 * q + 16 * q = 32 * q by ring]
  change (h5 * 2 ^ r) % m = _
  rw [hh5, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_add]

private theorem pow2ModFlat_eq (e m : ℕ) : pow2ModFlat e m = (2 ^ e) % m := by
  unfold pow2ModFlat
  simp only [step32_eq]
  congr 2
  omega

/-- Check that `p = 8 * k + 3` is either divisible by an odd prime `7 ≤ q ≤ 199`, or fails
`2 ^ (4 * k + 1) ≡ -1 (mod p)`, or fails `2 ^ (4 * k + 1) ≡ -1 (mod p ^ 2)`. -/
private def checkOne (k : ℕ) : Bool :=
  let p := 8 * k + 3
  p % 7 == 0 ||
    p % 11 == 0 ||
    p % 13 == 0 ||
    p % 17 == 0 ||
    p % 19 == 0 ||
    p % 23 == 0 ||
    p % 29 == 0 ||
    p % 31 == 0 ||
    p % 37 == 0 ||
    p % 41 == 0 ||
    p % 43 == 0 ||
    p % 47 == 0 ||
    p % 53 == 0 ||
    p % 59 == 0 ||
    p % 61 == 0 ||
    p % 67 == 0 ||
    p % 71 == 0 ||
    p % 73 == 0 ||
    p % 79 == 0 ||
    p % 83 == 0 ||
    p % 89 == 0 ||
    p % 97 == 0 ||
    p % 101 == 0 ||
    p % 103 == 0 ||
    p % 107 == 0 ||
    p % 109 == 0 ||
    p % 113 == 0 ||
    p % 127 == 0 ||
    p % 131 == 0 ||
    p % 137 == 0 ||
    p % 139 == 0 ||
    p % 149 == 0 ||
    p % 151 == 0 ||
    p % 157 == 0 ||
    p % 163 == 0 ||
    p % 167 == 0 ||
    p % 173 == 0 ||
    p % 179 == 0 ||
    p % 181 == 0 ||
    p % 191 == 0 ||
    p % 193 == 0 ||
    p % 197 == 0 ||
    p % 199 == 0 ||
    pow2ModFlat (4 * k + 1) p != p - 1 ||
    pow2ModFlat (4 * k + 1) (p * p) != p * p - 1

/-- Check the 8 wheel-15 residues `k = 15 * t + r` where `gcd(8 * k + 3, 15) = 1`. -/
private def checkBlock15 (t : ℕ) : Bool :=
  let b := 15 * t
  checkOne (b + 1) && checkOne (b + 2) && checkOne (b + 5) && checkOne (b + 7) &&
    checkOne (b + 8) && checkOne (b + 10) && checkOne (b + 11) && checkOne (b + 13)

private def checkRange15 (lo : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => checkBlock15 (lo + len) && checkRange15 lo len

private theorem checkRange15_sound (lo : ℕ) :
    ∀ len, checkRange15 lo len = true → ∀ t, lo ≤ t → t < lo + len → checkBlock15 t = true
  | 0, _, _, h1, h2 => by omega
  | len + 1, h, t, h1, h2 => by
    simp only [checkRange15, Bool.and_eq_true] at h
    by_cases ht : t = lo + len
    · exact ht ▸ h.1
    · exact checkRange15_sound lo len h.2 t h1 (by omega)

private theorem not_mod_zero_of_prime {p q : ℕ} (hp : p.Prime) (hp200 : 200 ≤ p)
    (hq2 : 2 ≤ q) (hq199 : q ≤ 199) : p % q ≠ 0 := by
  intro h0
  have hd : q ∣ p := Nat.dvd_of_mod_eq_zero h0
  rcases hp.eq_one_or_self_of_dvd q hd with rfl | rfl <;> omega

private theorem checkBlock15_sound {k p : ℕ} (hb : checkBlock15 (k / 15) = true)
    (hp : p.Prime) (hp200 : 200 ≤ p) (hpeq : p = 8 * k + 3) : checkOne k = true := by
  have h3 : p % 3 ≠ 0 := not_mod_zero_of_prime hp hp200 (by norm_num) (by norm_num)
  have h5 : p % 5 ≠ 0 := not_mod_zero_of_prime hp hp200 (by norm_num) (by norm_num)
  simp only [checkBlock15, Bool.and_eq_true] at hb
  have hr : k % 15 = 1 ∨ k % 15 = 2 ∨ k % 15 = 5 ∨ k % 15 = 7 ∨
      k % 15 = 8 ∨ k % 15 = 10 ∨ k % 15 = 11 ∨ k % 15 = 13 := by
    rw [hpeq] at h3 h5
    have hlt : k % 15 < 15 := Nat.mod_lt k (by norm_num)
    have hdiv : k = 15 * (k / 15) + k % 15 := (Nat.div_add_mod k 15).symm
    interval_cases hm : k % 15
    · omega
    · left; rfl
    · right; left; rfl
    · omega
    · omega
    · right; right; left; rfl
    · omega
    · right; right; right; left; rfl
    · right; right; right; right; left; rfl
    · omega
    · right; right; right; right; right; left; rfl
    · right; right; right; right; right; right; left; rfl
    · omega
    · right; right; right; right; right; right; right; rfl
    · omega
  rcases hr with h | h | h | h | h | h | h | h
  · have : k = 15 * (k / 15) + 1 := by omega
    rw [this]; exact hb.1.1.1.1.1.1.1
  · have : k = 15 * (k / 15) + 2 := by omega
    rw [this]; exact hb.1.1.1.1.1.1.2
  · have : k = 15 * (k / 15) + 5 := by omega
    rw [this]; exact hb.1.1.1.1.1.2
  · have : k = 15 * (k / 15) + 7 := by omega
    rw [this]; exact hb.1.1.1.1.2
  · have : k = 15 * (k / 15) + 8 := by omega
    rw [this]; exact hb.1.1.1.2
  · have : k = 15 * (k / 15) + 10 := by omega
    rw [this]; exact hb.1.1.2
  · have : k = 15 * (k / 15) + 11 := by omega
    rw [this]; exact hb.1.2
  · have : k = 15 * (k / 15) + 13 := by omega
    rw [this]; exact hb.2

private theorem checkOne_sound {k p : ℕ} (hcheck : checkOne k = true) (hp : p.Prime)
    (hp200 : 200 ≤ p) (hpeq : p = 8 * k + 3) :
    pow2ModFlat (4 * k + 1) p ≠ p - 1 ∨
      pow2ModFlat (4 * k + 1) (p * p) ≠ p * p - 1 := by
  have hmod : ∀ q : ℕ, 2 ≤ q → q ≤ 199 → ((8 * k + 3) % q == 0) = false := by
    intro q hq2 hq199
    rw [← hpeq, beq_eq_false_iff_ne]
    exact not_mod_zero_of_prime hp hp200 hq2 hq199
  simp only [checkOne,
    hmod 7 (by norm_num) (by norm_num),
    hmod 11 (by norm_num) (by norm_num),
    hmod 13 (by norm_num) (by norm_num),
    hmod 17 (by norm_num) (by norm_num),
    hmod 19 (by norm_num) (by norm_num),
    hmod 23 (by norm_num) (by norm_num),
    hmod 29 (by norm_num) (by norm_num),
    hmod 31 (by norm_num) (by norm_num),
    hmod 37 (by norm_num) (by norm_num),
    hmod 41 (by norm_num) (by norm_num),
    hmod 43 (by norm_num) (by norm_num),
    hmod 47 (by norm_num) (by norm_num),
    hmod 53 (by norm_num) (by norm_num),
    hmod 59 (by norm_num) (by norm_num),
    hmod 61 (by norm_num) (by norm_num),
    hmod 67 (by norm_num) (by norm_num),
    hmod 71 (by norm_num) (by norm_num),
    hmod 73 (by norm_num) (by norm_num),
    hmod 79 (by norm_num) (by norm_num),
    hmod 83 (by norm_num) (by norm_num),
    hmod 89 (by norm_num) (by norm_num),
    hmod 97 (by norm_num) (by norm_num),
    hmod 101 (by norm_num) (by norm_num),
    hmod 103 (by norm_num) (by norm_num),
    hmod 107 (by norm_num) (by norm_num),
    hmod 109 (by norm_num) (by norm_num),
    hmod 113 (by norm_num) (by norm_num),
    hmod 127 (by norm_num) (by norm_num),
    hmod 131 (by norm_num) (by norm_num),
    hmod 137 (by norm_num) (by norm_num),
    hmod 139 (by norm_num) (by norm_num),
    hmod 149 (by norm_num) (by norm_num),
    hmod 151 (by norm_num) (by norm_num),
    hmod 157 (by norm_num) (by norm_num),
    hmod 163 (by norm_num) (by norm_num),
    hmod 167 (by norm_num) (by norm_num),
    hmod 173 (by norm_num) (by norm_num),
    hmod 179 (by norm_num) (by norm_num),
    hmod 181 (by norm_num) (by norm_num),
    hmod 191 (by norm_num) (by norm_num),
    hmod 193 (by norm_num) (by norm_num),
    hmod 197 (by norm_num) (by norm_num),
    hmod 199 (by norm_num) (by norm_num),
    Bool.false_or, Bool.or_eq_true, bne_iff_ne] at hcheck
  simpa [hpeq] using hcheck

private theorem chunk_000 : checkRange15 60000 40 = true := by decide +kernel
private theorem chunk_001 : checkRange15 60040 40 = true := by decide +kernel
private theorem chunk_002 : checkRange15 60080 40 = true := by decide +kernel
private theorem chunk_003 : checkRange15 60120 40 = true := by decide +kernel
private theorem chunk_004 : checkRange15 60160 40 = true := by decide +kernel
private theorem chunk_005 : checkRange15 60200 40 = true := by decide +kernel
private theorem chunk_006 : checkRange15 60240 40 = true := by decide +kernel
private theorem chunk_007 : checkRange15 60280 40 = true := by decide +kernel
private theorem chunk_008 : checkRange15 60320 40 = true := by decide +kernel
private theorem chunk_009 : checkRange15 60360 40 = true := by decide +kernel
private theorem chunk_010 : checkRange15 60400 40 = true := by decide +kernel
private theorem chunk_011 : checkRange15 60440 40 = true := by decide +kernel
private theorem chunk_012 : checkRange15 60480 40 = true := by decide +kernel
private theorem chunk_013 : checkRange15 60520 40 = true := by decide +kernel
private theorem chunk_014 : checkRange15 60560 40 = true := by decide +kernel
private theorem chunk_015 : checkRange15 60600 40 = true := by decide +kernel
private theorem chunk_016 : checkRange15 60640 40 = true := by decide +kernel
private theorem chunk_017 : checkRange15 60680 40 = true := by decide +kernel
private theorem chunk_018 : checkRange15 60720 40 = true := by decide +kernel
private theorem chunk_019 : checkRange15 60760 40 = true := by decide +kernel
private theorem chunk_020 : checkRange15 60800 40 = true := by decide +kernel
private theorem chunk_021 : checkRange15 60840 40 = true := by decide +kernel
private theorem chunk_022 : checkRange15 60880 40 = true := by decide +kernel
private theorem chunk_023 : checkRange15 60920 40 = true := by decide +kernel
private theorem chunk_024 : checkRange15 60960 40 = true := by decide +kernel
private theorem chunk_025 : checkRange15 61000 40 = true := by decide +kernel
private theorem chunk_026 : checkRange15 61040 40 = true := by decide +kernel
private theorem chunk_027 : checkRange15 61080 40 = true := by decide +kernel
private theorem chunk_028 : checkRange15 61120 40 = true := by decide +kernel
private theorem chunk_029 : checkRange15 61160 40 = true := by decide +kernel
private theorem chunk_030 : checkRange15 61200 40 = true := by decide +kernel
private theorem chunk_031 : checkRange15 61240 40 = true := by decide +kernel
private theorem chunk_032 : checkRange15 61280 40 = true := by decide +kernel
private theorem chunk_033 : checkRange15 61320 40 = true := by decide +kernel
private theorem chunk_034 : checkRange15 61360 40 = true := by decide +kernel
private theorem chunk_035 : checkRange15 61400 40 = true := by decide +kernel
private theorem chunk_036 : checkRange15 61440 40 = true := by decide +kernel
private theorem chunk_037 : checkRange15 61480 40 = true := by decide +kernel
private theorem chunk_038 : checkRange15 61520 40 = true := by decide +kernel
private theorem chunk_039 : checkRange15 61560 40 = true := by decide +kernel
private theorem chunk_040 : checkRange15 61600 40 = true := by decide +kernel
private theorem chunk_041 : checkRange15 61640 40 = true := by decide +kernel
private theorem chunk_042 : checkRange15 61680 40 = true := by decide +kernel
private theorem chunk_043 : checkRange15 61720 40 = true := by decide +kernel
private theorem chunk_044 : checkRange15 61760 40 = true := by decide +kernel
private theorem chunk_045 : checkRange15 61800 40 = true := by decide +kernel
private theorem chunk_046 : checkRange15 61840 40 = true := by decide +kernel
private theorem chunk_047 : checkRange15 61880 40 = true := by decide +kernel
private theorem chunk_048 : checkRange15 61920 40 = true := by decide +kernel
private theorem chunk_049 : checkRange15 61960 40 = true := by decide +kernel
private theorem chunk_050 : checkRange15 62000 40 = true := by decide +kernel
private theorem chunk_051 : checkRange15 62040 40 = true := by decide +kernel
private theorem chunk_052 : checkRange15 62080 40 = true := by decide +kernel
private theorem chunk_053 : checkRange15 62120 40 = true := by decide +kernel
private theorem chunk_054 : checkRange15 62160 40 = true := by decide +kernel
private theorem chunk_055 : checkRange15 62200 40 = true := by decide +kernel
private theorem chunk_056 : checkRange15 62240 40 = true := by decide +kernel
private theorem chunk_057 : checkRange15 62280 40 = true := by decide +kernel
private theorem chunk_058 : checkRange15 62320 40 = true := by decide +kernel
private theorem chunk_059 : checkRange15 62360 40 = true := by decide +kernel
private theorem chunk_060 : checkRange15 62400 40 = true := by decide +kernel
private theorem chunk_061 : checkRange15 62440 40 = true := by decide +kernel
private theorem chunk_062 : checkRange15 62480 40 = true := by decide +kernel
private theorem chunk_063 : checkRange15 62520 40 = true := by decide +kernel
private theorem chunk_064 : checkRange15 62560 40 = true := by decide +kernel
private theorem chunk_065 : checkRange15 62600 40 = true := by decide +kernel
private theorem chunk_066 : checkRange15 62640 40 = true := by decide +kernel
private theorem chunk_067 : checkRange15 62680 40 = true := by decide +kernel
private theorem chunk_068 : checkRange15 62720 40 = true := by decide +kernel
private theorem chunk_069 : checkRange15 62760 40 = true := by decide +kernel
private theorem chunk_070 : checkRange15 62800 40 = true := by decide +kernel
private theorem chunk_071 : checkRange15 62840 40 = true := by decide +kernel
private theorem chunk_072 : checkRange15 62880 40 = true := by decide +kernel
private theorem chunk_073 : checkRange15 62920 40 = true := by decide +kernel
private theorem chunk_074 : checkRange15 62960 40 = true := by decide +kernel
private theorem chunk_075 : checkRange15 63000 40 = true := by decide +kernel
private theorem chunk_076 : checkRange15 63040 40 = true := by decide +kernel
private theorem chunk_077 : checkRange15 63080 40 = true := by decide +kernel
private theorem chunk_078 : checkRange15 63120 40 = true := by decide +kernel
private theorem chunk_079 : checkRange15 63160 40 = true := by decide +kernel
private theorem chunk_080 : checkRange15 63200 40 = true := by decide +kernel
private theorem chunk_081 : checkRange15 63240 40 = true := by decide +kernel
private theorem chunk_082 : checkRange15 63280 40 = true := by decide +kernel
private theorem chunk_083 : checkRange15 63320 40 = true := by decide +kernel
private theorem chunk_084 : checkRange15 63360 40 = true := by decide +kernel
private theorem chunk_085 : checkRange15 63400 40 = true := by decide +kernel
private theorem chunk_086 : checkRange15 63440 40 = true := by decide +kernel
private theorem chunk_087 : checkRange15 63480 40 = true := by decide +kernel
private theorem chunk_088 : checkRange15 63520 40 = true := by decide +kernel
private theorem chunk_089 : checkRange15 63560 40 = true := by decide +kernel
private theorem chunk_090 : checkRange15 63600 40 = true := by decide +kernel
private theorem chunk_091 : checkRange15 63640 40 = true := by decide +kernel
private theorem chunk_092 : checkRange15 63680 40 = true := by decide +kernel
private theorem chunk_093 : checkRange15 63720 40 = true := by decide +kernel
private theorem chunk_094 : checkRange15 63760 40 = true := by decide +kernel
private theorem chunk_095 : checkRange15 63800 40 = true := by decide +kernel
private theorem chunk_096 : checkRange15 63840 40 = true := by decide +kernel
private theorem chunk_097 : checkRange15 63880 40 = true := by decide +kernel
private theorem chunk_098 : checkRange15 63920 40 = true := by decide +kernel
private theorem chunk_099 : checkRange15 63960 40 = true := by decide +kernel
private theorem chunk_100 : checkRange15 64000 40 = true := by decide +kernel
private theorem chunk_101 : checkRange15 64040 40 = true := by decide +kernel
private theorem chunk_102 : checkRange15 64080 40 = true := by decide +kernel
private theorem chunk_103 : checkRange15 64120 40 = true := by decide +kernel
private theorem chunk_104 : checkRange15 64160 40 = true := by decide +kernel
private theorem chunk_105 : checkRange15 64200 40 = true := by decide +kernel
private theorem chunk_106 : checkRange15 64240 40 = true := by decide +kernel
private theorem chunk_107 : checkRange15 64280 40 = true := by decide +kernel
private theorem chunk_108 : checkRange15 64320 40 = true := by decide +kernel
private theorem chunk_109 : checkRange15 64360 40 = true := by decide +kernel
private theorem chunk_110 : checkRange15 64400 40 = true := by decide +kernel
private theorem chunk_111 : checkRange15 64440 40 = true := by decide +kernel
private theorem chunk_112 : checkRange15 64480 40 = true := by decide +kernel
private theorem chunk_113 : checkRange15 64520 40 = true := by decide +kernel
private theorem chunk_114 : checkRange15 64560 40 = true := by decide +kernel
private theorem chunk_115 : checkRange15 64600 40 = true := by decide +kernel
private theorem chunk_116 : checkRange15 64640 40 = true := by decide +kernel
private theorem chunk_117 : checkRange15 64680 40 = true := by decide +kernel
private theorem chunk_118 : checkRange15 64720 40 = true := by decide +kernel
private theorem chunk_119 : checkRange15 64760 40 = true := by decide +kernel
private theorem chunk_120 : checkRange15 64800 40 = true := by decide +kernel
private theorem chunk_121 : checkRange15 64840 40 = true := by decide +kernel
private theorem chunk_122 : checkRange15 64880 40 = true := by decide +kernel
private theorem chunk_123 : checkRange15 64920 40 = true := by decide +kernel
private theorem chunk_124 : checkRange15 64960 40 = true := by decide +kernel
private theorem chunk_125 : checkRange15 65000 40 = true := by decide +kernel
private theorem chunk_126 : checkRange15 65040 40 = true := by decide +kernel
private theorem chunk_127 : checkRange15 65080 40 = true := by decide +kernel
private theorem chunk_128 : checkRange15 65120 40 = true := by decide +kernel
private theorem chunk_129 : checkRange15 65160 40 = true := by decide +kernel
private theorem chunk_130 : checkRange15 65200 40 = true := by decide +kernel
private theorem chunk_131 : checkRange15 65240 40 = true := by decide +kernel
private theorem chunk_132 : checkRange15 65280 40 = true := by decide +kernel
private theorem chunk_133 : checkRange15 65320 40 = true := by decide +kernel
private theorem chunk_134 : checkRange15 65360 40 = true := by decide +kernel
private theorem chunk_135 : checkRange15 65400 40 = true := by decide +kernel
private theorem chunk_136 : checkRange15 65440 40 = true := by decide +kernel
private theorem chunk_137 : checkRange15 65480 40 = true := by decide +kernel
private theorem chunk_138 : checkRange15 65520 40 = true := by decide +kernel
private theorem chunk_139 : checkRange15 65560 40 = true := by decide +kernel
private theorem chunk_140 : checkRange15 65600 40 = true := by decide +kernel
private theorem chunk_141 : checkRange15 65640 40 = true := by decide +kernel
private theorem chunk_142 : checkRange15 65680 40 = true := by decide +kernel
private theorem chunk_143 : checkRange15 65720 40 = true := by decide +kernel
private theorem chunk_144 : checkRange15 65760 40 = true := by decide +kernel
private theorem chunk_145 : checkRange15 65800 40 = true := by decide +kernel
private theorem chunk_146 : checkRange15 65840 40 = true := by decide +kernel
private theorem chunk_147 : checkRange15 65880 40 = true := by decide +kernel
private theorem chunk_148 : checkRange15 65920 40 = true := by decide +kernel
private theorem chunk_149 : checkRange15 65960 40 = true := by decide +kernel
private theorem chunk_150 : checkRange15 66000 40 = true := by decide +kernel
private theorem chunk_151 : checkRange15 66040 40 = true := by decide +kernel
private theorem chunk_152 : checkRange15 66080 40 = true := by decide +kernel
private theorem chunk_153 : checkRange15 66120 40 = true := by decide +kernel
private theorem chunk_154 : checkRange15 66160 40 = true := by decide +kernel
private theorem chunk_155 : checkRange15 66200 40 = true := by decide +kernel
private theorem chunk_156 : checkRange15 66240 40 = true := by decide +kernel
private theorem chunk_157 : checkRange15 66280 40 = true := by decide +kernel
private theorem chunk_158 : checkRange15 66320 40 = true := by decide +kernel
private theorem chunk_159 : checkRange15 66360 40 = true := by decide +kernel
private theorem chunk_160 : checkRange15 66400 40 = true := by decide +kernel
private theorem chunk_161 : checkRange15 66440 40 = true := by decide +kernel
private theorem chunk_162 : checkRange15 66480 40 = true := by decide +kernel
private theorem chunk_163 : checkRange15 66520 40 = true := by decide +kernel
private theorem chunk_164 : checkRange15 66560 40 = true := by decide +kernel
private theorem chunk_165 : checkRange15 66600 40 = true := by decide +kernel
private theorem chunk_166 : checkRange15 66640 40 = true := by decide +kernel
private theorem chunk_167 : checkRange15 66680 40 = true := by decide +kernel
private theorem chunk_168 : checkRange15 66720 40 = true := by decide +kernel
private theorem chunk_169 : checkRange15 66760 40 = true := by decide +kernel
private theorem chunk_170 : checkRange15 66800 40 = true := by decide +kernel
private theorem chunk_171 : checkRange15 66840 40 = true := by decide +kernel
private theorem chunk_172 : checkRange15 66880 40 = true := by decide +kernel
private theorem chunk_173 : checkRange15 66920 40 = true := by decide +kernel
private theorem chunk_174 : checkRange15 66960 40 = true := by decide +kernel
private theorem chunk_175 : checkRange15 67000 40 = true := by decide +kernel
private theorem chunk_176 : checkRange15 67040 40 = true := by decide +kernel
private theorem chunk_177 : checkRange15 67080 40 = true := by decide +kernel
private theorem chunk_178 : checkRange15 67120 40 = true := by decide +kernel
private theorem chunk_179 : checkRange15 67160 40 = true := by decide +kernel
private theorem chunk_180 : checkRange15 67200 40 = true := by decide +kernel
private theorem chunk_181 : checkRange15 67240 40 = true := by decide +kernel
private theorem chunk_182 : checkRange15 67280 40 = true := by decide +kernel
private theorem chunk_183 : checkRange15 67320 40 = true := by decide +kernel
private theorem chunk_184 : checkRange15 67360 40 = true := by decide +kernel
private theorem chunk_185 : checkRange15 67400 40 = true := by decide +kernel
private theorem chunk_186 : checkRange15 67440 40 = true := by decide +kernel
private theorem chunk_187 : checkRange15 67480 40 = true := by decide +kernel
private theorem chunk_188 : checkRange15 67520 40 = true := by decide +kernel
private theorem chunk_189 : checkRange15 67560 40 = true := by decide +kernel
private theorem chunk_190 : checkRange15 67600 40 = true := by decide +kernel
private theorem chunk_191 : checkRange15 67640 40 = true := by decide +kernel
private theorem chunk_192 : checkRange15 67680 40 = true := by decide +kernel
private theorem chunk_193 : checkRange15 67720 40 = true := by decide +kernel
private theorem chunk_194 : checkRange15 67760 40 = true := by decide +kernel
private theorem chunk_195 : checkRange15 67800 40 = true := by decide +kernel
private theorem chunk_196 : checkRange15 67840 40 = true := by decide +kernel
private theorem chunk_197 : checkRange15 67880 40 = true := by decide +kernel
private theorem chunk_198 : checkRange15 67920 40 = true := by decide +kernel
private theorem chunk_199 : checkRange15 67960 40 = true := by decide +kernel
private theorem chunk_200 : checkRange15 68000 40 = true := by decide +kernel
private theorem chunk_201 : checkRange15 68040 40 = true := by decide +kernel
private theorem chunk_202 : checkRange15 68080 40 = true := by decide +kernel
private theorem chunk_203 : checkRange15 68120 40 = true := by decide +kernel
private theorem chunk_204 : checkRange15 68160 40 = true := by decide +kernel
private theorem chunk_205 : checkRange15 68200 40 = true := by decide +kernel
private theorem chunk_206 : checkRange15 68240 40 = true := by decide +kernel
private theorem chunk_207 : checkRange15 68280 40 = true := by decide +kernel
private theorem chunk_208 : checkRange15 68320 40 = true := by decide +kernel
private theorem chunk_209 : checkRange15 68360 40 = true := by decide +kernel
private theorem chunk_210 : checkRange15 68400 40 = true := by decide +kernel
private theorem chunk_211 : checkRange15 68440 40 = true := by decide +kernel
private theorem chunk_212 : checkRange15 68480 40 = true := by decide +kernel
private theorem chunk_213 : checkRange15 68520 40 = true := by decide +kernel
private theorem chunk_214 : checkRange15 68560 40 = true := by decide +kernel
private theorem chunk_215 : checkRange15 68600 40 = true := by decide +kernel
private theorem chunk_216 : checkRange15 68640 40 = true := by decide +kernel
private theorem chunk_217 : checkRange15 68680 40 = true := by decide +kernel
private theorem chunk_218 : checkRange15 68720 40 = true := by decide +kernel
private theorem chunk_219 : checkRange15 68760 40 = true := by decide +kernel
private theorem chunk_220 : checkRange15 68800 40 = true := by decide +kernel
private theorem chunk_221 : checkRange15 68840 40 = true := by decide +kernel
private theorem chunk_222 : checkRange15 68880 40 = true := by decide +kernel
private theorem chunk_223 : checkRange15 68920 40 = true := by decide +kernel
private theorem chunk_224 : checkRange15 68960 40 = true := by decide +kernel
private theorem chunk_225 : checkRange15 69000 40 = true := by decide +kernel
private theorem chunk_226 : checkRange15 69040 40 = true := by decide +kernel
private theorem chunk_227 : checkRange15 69080 40 = true := by decide +kernel
private theorem chunk_228 : checkRange15 69120 40 = true := by decide +kernel
private theorem chunk_229 : checkRange15 69160 40 = true := by decide +kernel
private theorem chunk_230 : checkRange15 69200 40 = true := by decide +kernel
private theorem chunk_231 : checkRange15 69240 40 = true := by decide +kernel
private theorem chunk_232 : checkRange15 69280 40 = true := by decide +kernel
private theorem chunk_233 : checkRange15 69320 40 = true := by decide +kernel
private theorem chunk_234 : checkRange15 69360 40 = true := by decide +kernel
private theorem chunk_235 : checkRange15 69400 40 = true := by decide +kernel
private theorem chunk_236 : checkRange15 69440 40 = true := by decide +kernel
private theorem chunk_237 : checkRange15 69480 40 = true := by decide +kernel
private theorem chunk_238 : checkRange15 69520 40 = true := by decide +kernel
private theorem chunk_239 : checkRange15 69560 40 = true := by decide +kernel
private theorem chunk_240 : checkRange15 69600 40 = true := by decide +kernel
private theorem chunk_241 : checkRange15 69640 40 = true := by decide +kernel
private theorem chunk_242 : checkRange15 69680 40 = true := by decide +kernel
private theorem chunk_243 : checkRange15 69720 40 = true := by decide +kernel
private theorem chunk_244 : checkRange15 69760 40 = true := by decide +kernel
private theorem chunk_245 : checkRange15 69800 40 = true := by decide +kernel
private theorem chunk_246 : checkRange15 69840 40 = true := by decide +kernel
private theorem chunk_247 : checkRange15 69880 40 = true := by decide +kernel
private theorem chunk_248 : checkRange15 69920 40 = true := by decide +kernel
private theorem chunk_249 : checkRange15 69960 40 = true := by decide +kernel

private theorem group_00 (t : ℕ) (hlo : 60000 ≤ t) (hhi : t < 60400) : checkBlock15 t = true := by
  if h : t < 60040 then exact checkRange15_sound 60000 40 chunk_000 t hlo h
  else if h : t < 60080 then exact checkRange15_sound 60040 40 chunk_001 t (by omega) h
  else if h : t < 60120 then exact checkRange15_sound 60080 40 chunk_002 t (by omega) h
  else if h : t < 60160 then exact checkRange15_sound 60120 40 chunk_003 t (by omega) h
  else if h : t < 60200 then exact checkRange15_sound 60160 40 chunk_004 t (by omega) h
  else if h : t < 60240 then exact checkRange15_sound 60200 40 chunk_005 t (by omega) h
  else if h : t < 60280 then exact checkRange15_sound 60240 40 chunk_006 t (by omega) h
  else if h : t < 60320 then exact checkRange15_sound 60280 40 chunk_007 t (by omega) h
  else if h : t < 60360 then exact checkRange15_sound 60320 40 chunk_008 t (by omega) h
  else exact checkRange15_sound 60360 40 chunk_009 t (by omega) hhi
private theorem group_01 (t : ℕ) (hlo : 60400 ≤ t) (hhi : t < 60800) : checkBlock15 t = true := by
  if h : t < 60440 then exact checkRange15_sound 60400 40 chunk_010 t hlo h
  else if h : t < 60480 then exact checkRange15_sound 60440 40 chunk_011 t (by omega) h
  else if h : t < 60520 then exact checkRange15_sound 60480 40 chunk_012 t (by omega) h
  else if h : t < 60560 then exact checkRange15_sound 60520 40 chunk_013 t (by omega) h
  else if h : t < 60600 then exact checkRange15_sound 60560 40 chunk_014 t (by omega) h
  else if h : t < 60640 then exact checkRange15_sound 60600 40 chunk_015 t (by omega) h
  else if h : t < 60680 then exact checkRange15_sound 60640 40 chunk_016 t (by omega) h
  else if h : t < 60720 then exact checkRange15_sound 60680 40 chunk_017 t (by omega) h
  else if h : t < 60760 then exact checkRange15_sound 60720 40 chunk_018 t (by omega) h
  else exact checkRange15_sound 60760 40 chunk_019 t (by omega) hhi
private theorem group_02 (t : ℕ) (hlo : 60800 ≤ t) (hhi : t < 61200) : checkBlock15 t = true := by
  if h : t < 60840 then exact checkRange15_sound 60800 40 chunk_020 t hlo h
  else if h : t < 60880 then exact checkRange15_sound 60840 40 chunk_021 t (by omega) h
  else if h : t < 60920 then exact checkRange15_sound 60880 40 chunk_022 t (by omega) h
  else if h : t < 60960 then exact checkRange15_sound 60920 40 chunk_023 t (by omega) h
  else if h : t < 61000 then exact checkRange15_sound 60960 40 chunk_024 t (by omega) h
  else if h : t < 61040 then exact checkRange15_sound 61000 40 chunk_025 t (by omega) h
  else if h : t < 61080 then exact checkRange15_sound 61040 40 chunk_026 t (by omega) h
  else if h : t < 61120 then exact checkRange15_sound 61080 40 chunk_027 t (by omega) h
  else if h : t < 61160 then exact checkRange15_sound 61120 40 chunk_028 t (by omega) h
  else exact checkRange15_sound 61160 40 chunk_029 t (by omega) hhi
private theorem group_03 (t : ℕ) (hlo : 61200 ≤ t) (hhi : t < 61600) : checkBlock15 t = true := by
  if h : t < 61240 then exact checkRange15_sound 61200 40 chunk_030 t hlo h
  else if h : t < 61280 then exact checkRange15_sound 61240 40 chunk_031 t (by omega) h
  else if h : t < 61320 then exact checkRange15_sound 61280 40 chunk_032 t (by omega) h
  else if h : t < 61360 then exact checkRange15_sound 61320 40 chunk_033 t (by omega) h
  else if h : t < 61400 then exact checkRange15_sound 61360 40 chunk_034 t (by omega) h
  else if h : t < 61440 then exact checkRange15_sound 61400 40 chunk_035 t (by omega) h
  else if h : t < 61480 then exact checkRange15_sound 61440 40 chunk_036 t (by omega) h
  else if h : t < 61520 then exact checkRange15_sound 61480 40 chunk_037 t (by omega) h
  else if h : t < 61560 then exact checkRange15_sound 61520 40 chunk_038 t (by omega) h
  else exact checkRange15_sound 61560 40 chunk_039 t (by omega) hhi
private theorem group_04 (t : ℕ) (hlo : 61600 ≤ t) (hhi : t < 62000) : checkBlock15 t = true := by
  if h : t < 61640 then exact checkRange15_sound 61600 40 chunk_040 t hlo h
  else if h : t < 61680 then exact checkRange15_sound 61640 40 chunk_041 t (by omega) h
  else if h : t < 61720 then exact checkRange15_sound 61680 40 chunk_042 t (by omega) h
  else if h : t < 61760 then exact checkRange15_sound 61720 40 chunk_043 t (by omega) h
  else if h : t < 61800 then exact checkRange15_sound 61760 40 chunk_044 t (by omega) h
  else if h : t < 61840 then exact checkRange15_sound 61800 40 chunk_045 t (by omega) h
  else if h : t < 61880 then exact checkRange15_sound 61840 40 chunk_046 t (by omega) h
  else if h : t < 61920 then exact checkRange15_sound 61880 40 chunk_047 t (by omega) h
  else if h : t < 61960 then exact checkRange15_sound 61920 40 chunk_048 t (by omega) h
  else exact checkRange15_sound 61960 40 chunk_049 t (by omega) hhi
private theorem group_05 (t : ℕ) (hlo : 62000 ≤ t) (hhi : t < 62400) : checkBlock15 t = true := by
  if h : t < 62040 then exact checkRange15_sound 62000 40 chunk_050 t hlo h
  else if h : t < 62080 then exact checkRange15_sound 62040 40 chunk_051 t (by omega) h
  else if h : t < 62120 then exact checkRange15_sound 62080 40 chunk_052 t (by omega) h
  else if h : t < 62160 then exact checkRange15_sound 62120 40 chunk_053 t (by omega) h
  else if h : t < 62200 then exact checkRange15_sound 62160 40 chunk_054 t (by omega) h
  else if h : t < 62240 then exact checkRange15_sound 62200 40 chunk_055 t (by omega) h
  else if h : t < 62280 then exact checkRange15_sound 62240 40 chunk_056 t (by omega) h
  else if h : t < 62320 then exact checkRange15_sound 62280 40 chunk_057 t (by omega) h
  else if h : t < 62360 then exact checkRange15_sound 62320 40 chunk_058 t (by omega) h
  else exact checkRange15_sound 62360 40 chunk_059 t (by omega) hhi
private theorem group_06 (t : ℕ) (hlo : 62400 ≤ t) (hhi : t < 62800) : checkBlock15 t = true := by
  if h : t < 62440 then exact checkRange15_sound 62400 40 chunk_060 t hlo h
  else if h : t < 62480 then exact checkRange15_sound 62440 40 chunk_061 t (by omega) h
  else if h : t < 62520 then exact checkRange15_sound 62480 40 chunk_062 t (by omega) h
  else if h : t < 62560 then exact checkRange15_sound 62520 40 chunk_063 t (by omega) h
  else if h : t < 62600 then exact checkRange15_sound 62560 40 chunk_064 t (by omega) h
  else if h : t < 62640 then exact checkRange15_sound 62600 40 chunk_065 t (by omega) h
  else if h : t < 62680 then exact checkRange15_sound 62640 40 chunk_066 t (by omega) h
  else if h : t < 62720 then exact checkRange15_sound 62680 40 chunk_067 t (by omega) h
  else if h : t < 62760 then exact checkRange15_sound 62720 40 chunk_068 t (by omega) h
  else exact checkRange15_sound 62760 40 chunk_069 t (by omega) hhi
private theorem group_07 (t : ℕ) (hlo : 62800 ≤ t) (hhi : t < 63200) : checkBlock15 t = true := by
  if h : t < 62840 then exact checkRange15_sound 62800 40 chunk_070 t hlo h
  else if h : t < 62880 then exact checkRange15_sound 62840 40 chunk_071 t (by omega) h
  else if h : t < 62920 then exact checkRange15_sound 62880 40 chunk_072 t (by omega) h
  else if h : t < 62960 then exact checkRange15_sound 62920 40 chunk_073 t (by omega) h
  else if h : t < 63000 then exact checkRange15_sound 62960 40 chunk_074 t (by omega) h
  else if h : t < 63040 then exact checkRange15_sound 63000 40 chunk_075 t (by omega) h
  else if h : t < 63080 then exact checkRange15_sound 63040 40 chunk_076 t (by omega) h
  else if h : t < 63120 then exact checkRange15_sound 63080 40 chunk_077 t (by omega) h
  else if h : t < 63160 then exact checkRange15_sound 63120 40 chunk_078 t (by omega) h
  else exact checkRange15_sound 63160 40 chunk_079 t (by omega) hhi
private theorem group_08 (t : ℕ) (hlo : 63200 ≤ t) (hhi : t < 63600) : checkBlock15 t = true := by
  if h : t < 63240 then exact checkRange15_sound 63200 40 chunk_080 t hlo h
  else if h : t < 63280 then exact checkRange15_sound 63240 40 chunk_081 t (by omega) h
  else if h : t < 63320 then exact checkRange15_sound 63280 40 chunk_082 t (by omega) h
  else if h : t < 63360 then exact checkRange15_sound 63320 40 chunk_083 t (by omega) h
  else if h : t < 63400 then exact checkRange15_sound 63360 40 chunk_084 t (by omega) h
  else if h : t < 63440 then exact checkRange15_sound 63400 40 chunk_085 t (by omega) h
  else if h : t < 63480 then exact checkRange15_sound 63440 40 chunk_086 t (by omega) h
  else if h : t < 63520 then exact checkRange15_sound 63480 40 chunk_087 t (by omega) h
  else if h : t < 63560 then exact checkRange15_sound 63520 40 chunk_088 t (by omega) h
  else exact checkRange15_sound 63560 40 chunk_089 t (by omega) hhi
private theorem group_09 (t : ℕ) (hlo : 63600 ≤ t) (hhi : t < 64000) : checkBlock15 t = true := by
  if h : t < 63640 then exact checkRange15_sound 63600 40 chunk_090 t hlo h
  else if h : t < 63680 then exact checkRange15_sound 63640 40 chunk_091 t (by omega) h
  else if h : t < 63720 then exact checkRange15_sound 63680 40 chunk_092 t (by omega) h
  else if h : t < 63760 then exact checkRange15_sound 63720 40 chunk_093 t (by omega) h
  else if h : t < 63800 then exact checkRange15_sound 63760 40 chunk_094 t (by omega) h
  else if h : t < 63840 then exact checkRange15_sound 63800 40 chunk_095 t (by omega) h
  else if h : t < 63880 then exact checkRange15_sound 63840 40 chunk_096 t (by omega) h
  else if h : t < 63920 then exact checkRange15_sound 63880 40 chunk_097 t (by omega) h
  else if h : t < 63960 then exact checkRange15_sound 63920 40 chunk_098 t (by omega) h
  else exact checkRange15_sound 63960 40 chunk_099 t (by omega) hhi
private theorem group_10 (t : ℕ) (hlo : 64000 ≤ t) (hhi : t < 64400) : checkBlock15 t = true := by
  if h : t < 64040 then exact checkRange15_sound 64000 40 chunk_100 t hlo h
  else if h : t < 64080 then exact checkRange15_sound 64040 40 chunk_101 t (by omega) h
  else if h : t < 64120 then exact checkRange15_sound 64080 40 chunk_102 t (by omega) h
  else if h : t < 64160 then exact checkRange15_sound 64120 40 chunk_103 t (by omega) h
  else if h : t < 64200 then exact checkRange15_sound 64160 40 chunk_104 t (by omega) h
  else if h : t < 64240 then exact checkRange15_sound 64200 40 chunk_105 t (by omega) h
  else if h : t < 64280 then exact checkRange15_sound 64240 40 chunk_106 t (by omega) h
  else if h : t < 64320 then exact checkRange15_sound 64280 40 chunk_107 t (by omega) h
  else if h : t < 64360 then exact checkRange15_sound 64320 40 chunk_108 t (by omega) h
  else exact checkRange15_sound 64360 40 chunk_109 t (by omega) hhi
private theorem group_11 (t : ℕ) (hlo : 64400 ≤ t) (hhi : t < 64800) : checkBlock15 t = true := by
  if h : t < 64440 then exact checkRange15_sound 64400 40 chunk_110 t hlo h
  else if h : t < 64480 then exact checkRange15_sound 64440 40 chunk_111 t (by omega) h
  else if h : t < 64520 then exact checkRange15_sound 64480 40 chunk_112 t (by omega) h
  else if h : t < 64560 then exact checkRange15_sound 64520 40 chunk_113 t (by omega) h
  else if h : t < 64600 then exact checkRange15_sound 64560 40 chunk_114 t (by omega) h
  else if h : t < 64640 then exact checkRange15_sound 64600 40 chunk_115 t (by omega) h
  else if h : t < 64680 then exact checkRange15_sound 64640 40 chunk_116 t (by omega) h
  else if h : t < 64720 then exact checkRange15_sound 64680 40 chunk_117 t (by omega) h
  else if h : t < 64760 then exact checkRange15_sound 64720 40 chunk_118 t (by omega) h
  else exact checkRange15_sound 64760 40 chunk_119 t (by omega) hhi
private theorem group_12 (t : ℕ) (hlo : 64800 ≤ t) (hhi : t < 65200) : checkBlock15 t = true := by
  if h : t < 64840 then exact checkRange15_sound 64800 40 chunk_120 t hlo h
  else if h : t < 64880 then exact checkRange15_sound 64840 40 chunk_121 t (by omega) h
  else if h : t < 64920 then exact checkRange15_sound 64880 40 chunk_122 t (by omega) h
  else if h : t < 64960 then exact checkRange15_sound 64920 40 chunk_123 t (by omega) h
  else if h : t < 65000 then exact checkRange15_sound 64960 40 chunk_124 t (by omega) h
  else if h : t < 65040 then exact checkRange15_sound 65000 40 chunk_125 t (by omega) h
  else if h : t < 65080 then exact checkRange15_sound 65040 40 chunk_126 t (by omega) h
  else if h : t < 65120 then exact checkRange15_sound 65080 40 chunk_127 t (by omega) h
  else if h : t < 65160 then exact checkRange15_sound 65120 40 chunk_128 t (by omega) h
  else exact checkRange15_sound 65160 40 chunk_129 t (by omega) hhi
private theorem group_13 (t : ℕ) (hlo : 65200 ≤ t) (hhi : t < 65600) : checkBlock15 t = true := by
  if h : t < 65240 then exact checkRange15_sound 65200 40 chunk_130 t hlo h
  else if h : t < 65280 then exact checkRange15_sound 65240 40 chunk_131 t (by omega) h
  else if h : t < 65320 then exact checkRange15_sound 65280 40 chunk_132 t (by omega) h
  else if h : t < 65360 then exact checkRange15_sound 65320 40 chunk_133 t (by omega) h
  else if h : t < 65400 then exact checkRange15_sound 65360 40 chunk_134 t (by omega) h
  else if h : t < 65440 then exact checkRange15_sound 65400 40 chunk_135 t (by omega) h
  else if h : t < 65480 then exact checkRange15_sound 65440 40 chunk_136 t (by omega) h
  else if h : t < 65520 then exact checkRange15_sound 65480 40 chunk_137 t (by omega) h
  else if h : t < 65560 then exact checkRange15_sound 65520 40 chunk_138 t (by omega) h
  else exact checkRange15_sound 65560 40 chunk_139 t (by omega) hhi
private theorem group_14 (t : ℕ) (hlo : 65600 ≤ t) (hhi : t < 66000) : checkBlock15 t = true := by
  if h : t < 65640 then exact checkRange15_sound 65600 40 chunk_140 t hlo h
  else if h : t < 65680 then exact checkRange15_sound 65640 40 chunk_141 t (by omega) h
  else if h : t < 65720 then exact checkRange15_sound 65680 40 chunk_142 t (by omega) h
  else if h : t < 65760 then exact checkRange15_sound 65720 40 chunk_143 t (by omega) h
  else if h : t < 65800 then exact checkRange15_sound 65760 40 chunk_144 t (by omega) h
  else if h : t < 65840 then exact checkRange15_sound 65800 40 chunk_145 t (by omega) h
  else if h : t < 65880 then exact checkRange15_sound 65840 40 chunk_146 t (by omega) h
  else if h : t < 65920 then exact checkRange15_sound 65880 40 chunk_147 t (by omega) h
  else if h : t < 65960 then exact checkRange15_sound 65920 40 chunk_148 t (by omega) h
  else exact checkRange15_sound 65960 40 chunk_149 t (by omega) hhi
private theorem group_15 (t : ℕ) (hlo : 66000 ≤ t) (hhi : t < 66400) : checkBlock15 t = true := by
  if h : t < 66040 then exact checkRange15_sound 66000 40 chunk_150 t hlo h
  else if h : t < 66080 then exact checkRange15_sound 66040 40 chunk_151 t (by omega) h
  else if h : t < 66120 then exact checkRange15_sound 66080 40 chunk_152 t (by omega) h
  else if h : t < 66160 then exact checkRange15_sound 66120 40 chunk_153 t (by omega) h
  else if h : t < 66200 then exact checkRange15_sound 66160 40 chunk_154 t (by omega) h
  else if h : t < 66240 then exact checkRange15_sound 66200 40 chunk_155 t (by omega) h
  else if h : t < 66280 then exact checkRange15_sound 66240 40 chunk_156 t (by omega) h
  else if h : t < 66320 then exact checkRange15_sound 66280 40 chunk_157 t (by omega) h
  else if h : t < 66360 then exact checkRange15_sound 66320 40 chunk_158 t (by omega) h
  else exact checkRange15_sound 66360 40 chunk_159 t (by omega) hhi
private theorem group_16 (t : ℕ) (hlo : 66400 ≤ t) (hhi : t < 66800) : checkBlock15 t = true := by
  if h : t < 66440 then exact checkRange15_sound 66400 40 chunk_160 t hlo h
  else if h : t < 66480 then exact checkRange15_sound 66440 40 chunk_161 t (by omega) h
  else if h : t < 66520 then exact checkRange15_sound 66480 40 chunk_162 t (by omega) h
  else if h : t < 66560 then exact checkRange15_sound 66520 40 chunk_163 t (by omega) h
  else if h : t < 66600 then exact checkRange15_sound 66560 40 chunk_164 t (by omega) h
  else if h : t < 66640 then exact checkRange15_sound 66600 40 chunk_165 t (by omega) h
  else if h : t < 66680 then exact checkRange15_sound 66640 40 chunk_166 t (by omega) h
  else if h : t < 66720 then exact checkRange15_sound 66680 40 chunk_167 t (by omega) h
  else if h : t < 66760 then exact checkRange15_sound 66720 40 chunk_168 t (by omega) h
  else exact checkRange15_sound 66760 40 chunk_169 t (by omega) hhi
private theorem group_17 (t : ℕ) (hlo : 66800 ≤ t) (hhi : t < 67200) : checkBlock15 t = true := by
  if h : t < 66840 then exact checkRange15_sound 66800 40 chunk_170 t hlo h
  else if h : t < 66880 then exact checkRange15_sound 66840 40 chunk_171 t (by omega) h
  else if h : t < 66920 then exact checkRange15_sound 66880 40 chunk_172 t (by omega) h
  else if h : t < 66960 then exact checkRange15_sound 66920 40 chunk_173 t (by omega) h
  else if h : t < 67000 then exact checkRange15_sound 66960 40 chunk_174 t (by omega) h
  else if h : t < 67040 then exact checkRange15_sound 67000 40 chunk_175 t (by omega) h
  else if h : t < 67080 then exact checkRange15_sound 67040 40 chunk_176 t (by omega) h
  else if h : t < 67120 then exact checkRange15_sound 67080 40 chunk_177 t (by omega) h
  else if h : t < 67160 then exact checkRange15_sound 67120 40 chunk_178 t (by omega) h
  else exact checkRange15_sound 67160 40 chunk_179 t (by omega) hhi
private theorem group_18 (t : ℕ) (hlo : 67200 ≤ t) (hhi : t < 67600) : checkBlock15 t = true := by
  if h : t < 67240 then exact checkRange15_sound 67200 40 chunk_180 t hlo h
  else if h : t < 67280 then exact checkRange15_sound 67240 40 chunk_181 t (by omega) h
  else if h : t < 67320 then exact checkRange15_sound 67280 40 chunk_182 t (by omega) h
  else if h : t < 67360 then exact checkRange15_sound 67320 40 chunk_183 t (by omega) h
  else if h : t < 67400 then exact checkRange15_sound 67360 40 chunk_184 t (by omega) h
  else if h : t < 67440 then exact checkRange15_sound 67400 40 chunk_185 t (by omega) h
  else if h : t < 67480 then exact checkRange15_sound 67440 40 chunk_186 t (by omega) h
  else if h : t < 67520 then exact checkRange15_sound 67480 40 chunk_187 t (by omega) h
  else if h : t < 67560 then exact checkRange15_sound 67520 40 chunk_188 t (by omega) h
  else exact checkRange15_sound 67560 40 chunk_189 t (by omega) hhi
private theorem group_19 (t : ℕ) (hlo : 67600 ≤ t) (hhi : t < 68000) : checkBlock15 t = true := by
  if h : t < 67640 then exact checkRange15_sound 67600 40 chunk_190 t hlo h
  else if h : t < 67680 then exact checkRange15_sound 67640 40 chunk_191 t (by omega) h
  else if h : t < 67720 then exact checkRange15_sound 67680 40 chunk_192 t (by omega) h
  else if h : t < 67760 then exact checkRange15_sound 67720 40 chunk_193 t (by omega) h
  else if h : t < 67800 then exact checkRange15_sound 67760 40 chunk_194 t (by omega) h
  else if h : t < 67840 then exact checkRange15_sound 67800 40 chunk_195 t (by omega) h
  else if h : t < 67880 then exact checkRange15_sound 67840 40 chunk_196 t (by omega) h
  else if h : t < 67920 then exact checkRange15_sound 67880 40 chunk_197 t (by omega) h
  else if h : t < 67960 then exact checkRange15_sound 67920 40 chunk_198 t (by omega) h
  else exact checkRange15_sound 67960 40 chunk_199 t (by omega) hhi
private theorem group_20 (t : ℕ) (hlo : 68000 ≤ t) (hhi : t < 68400) : checkBlock15 t = true := by
  if h : t < 68040 then exact checkRange15_sound 68000 40 chunk_200 t hlo h
  else if h : t < 68080 then exact checkRange15_sound 68040 40 chunk_201 t (by omega) h
  else if h : t < 68120 then exact checkRange15_sound 68080 40 chunk_202 t (by omega) h
  else if h : t < 68160 then exact checkRange15_sound 68120 40 chunk_203 t (by omega) h
  else if h : t < 68200 then exact checkRange15_sound 68160 40 chunk_204 t (by omega) h
  else if h : t < 68240 then exact checkRange15_sound 68200 40 chunk_205 t (by omega) h
  else if h : t < 68280 then exact checkRange15_sound 68240 40 chunk_206 t (by omega) h
  else if h : t < 68320 then exact checkRange15_sound 68280 40 chunk_207 t (by omega) h
  else if h : t < 68360 then exact checkRange15_sound 68320 40 chunk_208 t (by omega) h
  else exact checkRange15_sound 68360 40 chunk_209 t (by omega) hhi
private theorem group_21 (t : ℕ) (hlo : 68400 ≤ t) (hhi : t < 68800) : checkBlock15 t = true := by
  if h : t < 68440 then exact checkRange15_sound 68400 40 chunk_210 t hlo h
  else if h : t < 68480 then exact checkRange15_sound 68440 40 chunk_211 t (by omega) h
  else if h : t < 68520 then exact checkRange15_sound 68480 40 chunk_212 t (by omega) h
  else if h : t < 68560 then exact checkRange15_sound 68520 40 chunk_213 t (by omega) h
  else if h : t < 68600 then exact checkRange15_sound 68560 40 chunk_214 t (by omega) h
  else if h : t < 68640 then exact checkRange15_sound 68600 40 chunk_215 t (by omega) h
  else if h : t < 68680 then exact checkRange15_sound 68640 40 chunk_216 t (by omega) h
  else if h : t < 68720 then exact checkRange15_sound 68680 40 chunk_217 t (by omega) h
  else if h : t < 68760 then exact checkRange15_sound 68720 40 chunk_218 t (by omega) h
  else exact checkRange15_sound 68760 40 chunk_219 t (by omega) hhi
private theorem group_22 (t : ℕ) (hlo : 68800 ≤ t) (hhi : t < 69200) : checkBlock15 t = true := by
  if h : t < 68840 then exact checkRange15_sound 68800 40 chunk_220 t hlo h
  else if h : t < 68880 then exact checkRange15_sound 68840 40 chunk_221 t (by omega) h
  else if h : t < 68920 then exact checkRange15_sound 68880 40 chunk_222 t (by omega) h
  else if h : t < 68960 then exact checkRange15_sound 68920 40 chunk_223 t (by omega) h
  else if h : t < 69000 then exact checkRange15_sound 68960 40 chunk_224 t (by omega) h
  else if h : t < 69040 then exact checkRange15_sound 69000 40 chunk_225 t (by omega) h
  else if h : t < 69080 then exact checkRange15_sound 69040 40 chunk_226 t (by omega) h
  else if h : t < 69120 then exact checkRange15_sound 69080 40 chunk_227 t (by omega) h
  else if h : t < 69160 then exact checkRange15_sound 69120 40 chunk_228 t (by omega) h
  else exact checkRange15_sound 69160 40 chunk_229 t (by omega) hhi
private theorem group_23 (t : ℕ) (hlo : 69200 ≤ t) (hhi : t < 69600) : checkBlock15 t = true := by
  if h : t < 69240 then exact checkRange15_sound 69200 40 chunk_230 t hlo h
  else if h : t < 69280 then exact checkRange15_sound 69240 40 chunk_231 t (by omega) h
  else if h : t < 69320 then exact checkRange15_sound 69280 40 chunk_232 t (by omega) h
  else if h : t < 69360 then exact checkRange15_sound 69320 40 chunk_233 t (by omega) h
  else if h : t < 69400 then exact checkRange15_sound 69360 40 chunk_234 t (by omega) h
  else if h : t < 69440 then exact checkRange15_sound 69400 40 chunk_235 t (by omega) h
  else if h : t < 69480 then exact checkRange15_sound 69440 40 chunk_236 t (by omega) h
  else if h : t < 69520 then exact checkRange15_sound 69480 40 chunk_237 t (by omega) h
  else if h : t < 69560 then exact checkRange15_sound 69520 40 chunk_238 t (by omega) h
  else exact checkRange15_sound 69560 40 chunk_239 t (by omega) hhi
private theorem group_24 (t : ℕ) (hlo : 69600 ≤ t) (hhi : t < 70000) : checkBlock15 t = true := by
  if h : t < 69640 then exact checkRange15_sound 69600 40 chunk_240 t hlo h
  else if h : t < 69680 then exact checkRange15_sound 69640 40 chunk_241 t (by omega) h
  else if h : t < 69720 then exact checkRange15_sound 69680 40 chunk_242 t (by omega) h
  else if h : t < 69760 then exact checkRange15_sound 69720 40 chunk_243 t (by omega) h
  else if h : t < 69800 then exact checkRange15_sound 69760 40 chunk_244 t (by omega) h
  else if h : t < 69840 then exact checkRange15_sound 69800 40 chunk_245 t (by omega) h
  else if h : t < 69880 then exact checkRange15_sound 69840 40 chunk_246 t (by omega) h
  else if h : t < 69920 then exact checkRange15_sound 69880 40 chunk_247 t (by omega) h
  else if h : t < 69960 then exact checkRange15_sound 69920 40 chunk_248 t (by omega) h
  else exact checkRange15_sound 69960 40 chunk_249 t (by omega) hhi

private theorem super_0 (t : ℕ) (hlo : 60000 ≤ t) (hhi : t < 63600) : checkBlock15 t = true := by
  if h : t < 60400 then exact group_00 t hlo h
  else if h : t < 60800 then exact group_01 t (by omega) h
  else if h : t < 61200 then exact group_02 t (by omega) h
  else if h : t < 61600 then exact group_03 t (by omega) h
  else if h : t < 62000 then exact group_04 t (by omega) h
  else if h : t < 62400 then exact group_05 t (by omega) h
  else if h : t < 62800 then exact group_06 t (by omega) h
  else if h : t < 63200 then exact group_07 t (by omega) h
  else exact group_08 t (by omega) hhi
private theorem super_1 (t : ℕ) (hlo : 63600 ≤ t) (hhi : t < 66800) : checkBlock15 t = true := by
  if h : t < 64000 then exact group_09 t hlo h
  else if h : t < 64400 then exact group_10 t (by omega) h
  else if h : t < 64800 then exact group_11 t (by omega) h
  else if h : t < 65200 then exact group_12 t (by omega) h
  else if h : t < 65600 then exact group_13 t (by omega) h
  else if h : t < 66000 then exact group_14 t (by omega) h
  else if h : t < 66400 then exact group_15 t (by omega) h
  else exact group_16 t (by omega) hhi
private theorem super_2 (t : ℕ) (hlo : 66800 ≤ t) (hhi : t < 70000) : checkBlock15 t = true := by
  if h : t < 67200 then exact group_17 t hlo h
  else if h : t < 67600 then exact group_18 t (by omega) h
  else if h : t < 68000 then exact group_19 t (by omega) h
  else if h : t < 68400 then exact group_20 t (by omega) h
  else if h : t < 68800 then exact group_21 t (by omega) h
  else if h : t < 69200 then exact group_22 t (by omega) h
  else if h : t < 69600 then exact group_23 t (by omega) h
  else exact group_24 t (by omega) hhi

private theorem checkBlock15_all (t : ℕ) (hlo : 60000 ≤ t) (hhi : t < 70000) : checkBlock15 t = true := by
  if h : t < 63600 then exact super_0 t hlo h
  else if h : t < 66800 then exact super_1 t (by omega) h
  else exact super_2 t (by omega) hhi

private theorem not_dvd_succ_of_mod_ne {M x : ℕ} (hM : 2 ≤ M) (hne : x % M ≠ M - 1) :
    ¬ M ∣ x + 1 := by
  rintro ⟨c, hc⟩
  have hcpos : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with rfl | hpos
    · omega
    · exact hpos
  have heq : x = M * (c - 1) + (M - 1) := by
    have : M * c = M * (c - 1) + M := by
      calc M * c = M * ((c - 1) + 1) := by congr 1; omega
        _ = M * (c - 1) + M := by ring
    omega
  apply hne
  rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

end OMA.P_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

open OMA.P_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2 in
theorem OMA.solution : OMA.R_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro p hp hlo hhi hmod hw
  set k := p / 8 with hkdef
  have hpeq : p = 8 * k + 3 := by omega
  have heq_exp : (p - 1) / 2 = 4 * k + 1 := by omega
  have hblk : checkBlock15 (k / 15) = true := checkBlock15_all (k / 15) (by omega) (by omega)
  have hchk : checkOne k = true := checkBlock15_sound hblk hp (by omega) hpeq
  have hdisj := checkOne_sound hchk hp (by omega) hpeq
  rcases hdisj with hp_ne | hpp_ne
  · rw [pow2ModFlat_eq (4 * k + 1) p, ← heq_exp] at hp_ne
    have hpdvd : p ∣ 2 ^ ((p - 1) / 2) + 1 :=
      (dvd_pow_self p (by norm_num : 9 ≠ 0)).trans hw
    exact not_dvd_succ_of_mod_ne (by omega) hp_ne hpdvd
  · rw [pow2ModFlat_eq (4 * k + 1) (p * p), ← heq_exp] at hpp_ne
    have hppdvd : p * p ∣ 2 ^ ((p - 1) / 2) + 1 :=
      (show p * p ∣ p ^ 9 from ⟨p ^ 7, by ring⟩).trans hw
    exact not_dvd_succ_of_mod_ne (by nlinarith) hpp_ne hppdvd
