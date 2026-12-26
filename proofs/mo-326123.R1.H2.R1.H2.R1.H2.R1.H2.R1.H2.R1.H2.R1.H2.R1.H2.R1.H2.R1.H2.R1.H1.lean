import OMAReductions.R_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Proof of mo-326123.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1:
-- no prime p in [8400000, 9600000) with p % 8 = 3 satisfies p ^ 10 ∣ 2 ^ ((p - 1) / 2) + 1.
-- Credit: @bigdegenenergy

namespace OMA.P_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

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
  p % 7 == 0 || p % 11 == 0 || p % 13 == 0 || p % 17 == 0 || p % 19 == 0 ||
    p % 23 == 0 || p % 29 == 0 || p % 31 == 0 || p % 37 == 0 || p % 41 == 0 ||
    p % 43 == 0 || p % 47 == 0 || p % 53 == 0 || p % 59 == 0 || p % 61 == 0 ||
    p % 67 == 0 || p % 71 == 0 || p % 73 == 0 || p % 79 == 0 || p % 83 == 0 ||
    p % 89 == 0 || p % 97 == 0 || p % 101 == 0 || p % 103 == 0 || p % 107 == 0 ||
    p % 109 == 0 || p % 113 == 0 || p % 127 == 0 || p % 131 == 0 || p % 137 == 0 ||
    p % 139 == 0 || p % 149 == 0 || p % 151 == 0 || p % 157 == 0 || p % 163 == 0 ||
    p % 167 == 0 || p % 173 == 0 || p % 179 == 0 || p % 181 == 0 || p % 191 == 0 ||
    p % 193 == 0 || p % 197 == 0 || p % 199 == 0 ||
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
    hmod 7 (by norm_num) (by norm_num), hmod 11 (by norm_num) (by norm_num),
    hmod 13 (by norm_num) (by norm_num), hmod 17 (by norm_num) (by norm_num),
    hmod 19 (by norm_num) (by norm_num), hmod 23 (by norm_num) (by norm_num),
    hmod 29 (by norm_num) (by norm_num), hmod 31 (by norm_num) (by norm_num),
    hmod 37 (by norm_num) (by norm_num), hmod 41 (by norm_num) (by norm_num),
    hmod 43 (by norm_num) (by norm_num), hmod 47 (by norm_num) (by norm_num),
    hmod 53 (by norm_num) (by norm_num), hmod 59 (by norm_num) (by norm_num),
    hmod 61 (by norm_num) (by norm_num), hmod 67 (by norm_num) (by norm_num),
    hmod 71 (by norm_num) (by norm_num), hmod 73 (by norm_num) (by norm_num),
    hmod 79 (by norm_num) (by norm_num), hmod 83 (by norm_num) (by norm_num),
    hmod 89 (by norm_num) (by norm_num), hmod 97 (by norm_num) (by norm_num),
    hmod 101 (by norm_num) (by norm_num), hmod 103 (by norm_num) (by norm_num),
    hmod 107 (by norm_num) (by norm_num), hmod 109 (by norm_num) (by norm_num),
    hmod 113 (by norm_num) (by norm_num), hmod 127 (by norm_num) (by norm_num),
    hmod 131 (by norm_num) (by norm_num), hmod 137 (by norm_num) (by norm_num),
    hmod 139 (by norm_num) (by norm_num), hmod 149 (by norm_num) (by norm_num),
    hmod 151 (by norm_num) (by norm_num), hmod 157 (by norm_num) (by norm_num),
    hmod 163 (by norm_num) (by norm_num), hmod 167 (by norm_num) (by norm_num),
    hmod 173 (by norm_num) (by norm_num), hmod 179 (by norm_num) (by norm_num),
    hmod 181 (by norm_num) (by norm_num), hmod 191 (by norm_num) (by norm_num),
    hmod 193 (by norm_num) (by norm_num), hmod 197 (by norm_num) (by norm_num),
    hmod 199 (by norm_num) (by norm_num),
    Bool.false_or, Bool.or_eq_true, bne_iff_ne] at hcheck
  simpa [hpeq] using hcheck

private theorem chunk_000 : checkRange15 70000 40 = true := by decide +kernel
private theorem chunk_001 : checkRange15 70040 40 = true := by decide +kernel
private theorem chunk_002 : checkRange15 70080 40 = true := by decide +kernel
private theorem chunk_003 : checkRange15 70120 40 = true := by decide +kernel
private theorem chunk_004 : checkRange15 70160 40 = true := by decide +kernel
private theorem chunk_005 : checkRange15 70200 40 = true := by decide +kernel
private theorem chunk_006 : checkRange15 70240 40 = true := by decide +kernel
private theorem chunk_007 : checkRange15 70280 40 = true := by decide +kernel
private theorem chunk_008 : checkRange15 70320 40 = true := by decide +kernel
private theorem chunk_009 : checkRange15 70360 40 = true := by decide +kernel
private theorem chunk_010 : checkRange15 70400 40 = true := by decide +kernel
private theorem chunk_011 : checkRange15 70440 40 = true := by decide +kernel
private theorem chunk_012 : checkRange15 70480 40 = true := by decide +kernel
private theorem chunk_013 : checkRange15 70520 40 = true := by decide +kernel
private theorem chunk_014 : checkRange15 70560 40 = true := by decide +kernel
private theorem chunk_015 : checkRange15 70600 40 = true := by decide +kernel
private theorem chunk_016 : checkRange15 70640 40 = true := by decide +kernel
private theorem chunk_017 : checkRange15 70680 40 = true := by decide +kernel
private theorem chunk_018 : checkRange15 70720 40 = true := by decide +kernel
private theorem chunk_019 : checkRange15 70760 40 = true := by decide +kernel
private theorem chunk_020 : checkRange15 70800 40 = true := by decide +kernel
private theorem chunk_021 : checkRange15 70840 40 = true := by decide +kernel
private theorem chunk_022 : checkRange15 70880 40 = true := by decide +kernel
private theorem chunk_023 : checkRange15 70920 40 = true := by decide +kernel
private theorem chunk_024 : checkRange15 70960 40 = true := by decide +kernel
private theorem chunk_025 : checkRange15 71000 40 = true := by decide +kernel
private theorem chunk_026 : checkRange15 71040 40 = true := by decide +kernel
private theorem chunk_027 : checkRange15 71080 40 = true := by decide +kernel
private theorem chunk_028 : checkRange15 71120 40 = true := by decide +kernel
private theorem chunk_029 : checkRange15 71160 40 = true := by decide +kernel
private theorem chunk_030 : checkRange15 71200 40 = true := by decide +kernel
private theorem chunk_031 : checkRange15 71240 40 = true := by decide +kernel
private theorem chunk_032 : checkRange15 71280 40 = true := by decide +kernel
private theorem chunk_033 : checkRange15 71320 40 = true := by decide +kernel
private theorem chunk_034 : checkRange15 71360 40 = true := by decide +kernel
private theorem chunk_035 : checkRange15 71400 40 = true := by decide +kernel
private theorem chunk_036 : checkRange15 71440 40 = true := by decide +kernel
private theorem chunk_037 : checkRange15 71480 40 = true := by decide +kernel
private theorem chunk_038 : checkRange15 71520 40 = true := by decide +kernel
private theorem chunk_039 : checkRange15 71560 40 = true := by decide +kernel
private theorem chunk_040 : checkRange15 71600 40 = true := by decide +kernel
private theorem chunk_041 : checkRange15 71640 40 = true := by decide +kernel
private theorem chunk_042 : checkRange15 71680 40 = true := by decide +kernel
private theorem chunk_043 : checkRange15 71720 40 = true := by decide +kernel
private theorem chunk_044 : checkRange15 71760 40 = true := by decide +kernel
private theorem chunk_045 : checkRange15 71800 40 = true := by decide +kernel
private theorem chunk_046 : checkRange15 71840 40 = true := by decide +kernel
private theorem chunk_047 : checkRange15 71880 40 = true := by decide +kernel
private theorem chunk_048 : checkRange15 71920 40 = true := by decide +kernel
private theorem chunk_049 : checkRange15 71960 40 = true := by decide +kernel
private theorem chunk_050 : checkRange15 72000 40 = true := by decide +kernel
private theorem chunk_051 : checkRange15 72040 40 = true := by decide +kernel
private theorem chunk_052 : checkRange15 72080 40 = true := by decide +kernel
private theorem chunk_053 : checkRange15 72120 40 = true := by decide +kernel
private theorem chunk_054 : checkRange15 72160 40 = true := by decide +kernel
private theorem chunk_055 : checkRange15 72200 40 = true := by decide +kernel
private theorem chunk_056 : checkRange15 72240 40 = true := by decide +kernel
private theorem chunk_057 : checkRange15 72280 40 = true := by decide +kernel
private theorem chunk_058 : checkRange15 72320 40 = true := by decide +kernel
private theorem chunk_059 : checkRange15 72360 40 = true := by decide +kernel
private theorem chunk_060 : checkRange15 72400 40 = true := by decide +kernel
private theorem chunk_061 : checkRange15 72440 40 = true := by decide +kernel
private theorem chunk_062 : checkRange15 72480 40 = true := by decide +kernel
private theorem chunk_063 : checkRange15 72520 40 = true := by decide +kernel
private theorem chunk_064 : checkRange15 72560 40 = true := by decide +kernel
private theorem chunk_065 : checkRange15 72600 40 = true := by decide +kernel
private theorem chunk_066 : checkRange15 72640 40 = true := by decide +kernel
private theorem chunk_067 : checkRange15 72680 40 = true := by decide +kernel
private theorem chunk_068 : checkRange15 72720 40 = true := by decide +kernel
private theorem chunk_069 : checkRange15 72760 40 = true := by decide +kernel
private theorem chunk_070 : checkRange15 72800 40 = true := by decide +kernel
private theorem chunk_071 : checkRange15 72840 40 = true := by decide +kernel
private theorem chunk_072 : checkRange15 72880 40 = true := by decide +kernel
private theorem chunk_073 : checkRange15 72920 40 = true := by decide +kernel
private theorem chunk_074 : checkRange15 72960 40 = true := by decide +kernel
private theorem chunk_075 : checkRange15 73000 40 = true := by decide +kernel
private theorem chunk_076 : checkRange15 73040 40 = true := by decide +kernel
private theorem chunk_077 : checkRange15 73080 40 = true := by decide +kernel
private theorem chunk_078 : checkRange15 73120 40 = true := by decide +kernel
private theorem chunk_079 : checkRange15 73160 40 = true := by decide +kernel
private theorem chunk_080 : checkRange15 73200 40 = true := by decide +kernel
private theorem chunk_081 : checkRange15 73240 40 = true := by decide +kernel
private theorem chunk_082 : checkRange15 73280 40 = true := by decide +kernel
private theorem chunk_083 : checkRange15 73320 40 = true := by decide +kernel
private theorem chunk_084 : checkRange15 73360 40 = true := by decide +kernel
private theorem chunk_085 : checkRange15 73400 40 = true := by decide +kernel
private theorem chunk_086 : checkRange15 73440 40 = true := by decide +kernel
private theorem chunk_087 : checkRange15 73480 40 = true := by decide +kernel
private theorem chunk_088 : checkRange15 73520 40 = true := by decide +kernel
private theorem chunk_089 : checkRange15 73560 40 = true := by decide +kernel
private theorem chunk_090 : checkRange15 73600 40 = true := by decide +kernel
private theorem chunk_091 : checkRange15 73640 40 = true := by decide +kernel
private theorem chunk_092 : checkRange15 73680 40 = true := by decide +kernel
private theorem chunk_093 : checkRange15 73720 40 = true := by decide +kernel
private theorem chunk_094 : checkRange15 73760 40 = true := by decide +kernel
private theorem chunk_095 : checkRange15 73800 40 = true := by decide +kernel
private theorem chunk_096 : checkRange15 73840 40 = true := by decide +kernel
private theorem chunk_097 : checkRange15 73880 40 = true := by decide +kernel
private theorem chunk_098 : checkRange15 73920 40 = true := by decide +kernel
private theorem chunk_099 : checkRange15 73960 40 = true := by decide +kernel
private theorem chunk_100 : checkRange15 74000 40 = true := by decide +kernel
private theorem chunk_101 : checkRange15 74040 40 = true := by decide +kernel
private theorem chunk_102 : checkRange15 74080 40 = true := by decide +kernel
private theorem chunk_103 : checkRange15 74120 40 = true := by decide +kernel
private theorem chunk_104 : checkRange15 74160 40 = true := by decide +kernel
private theorem chunk_105 : checkRange15 74200 40 = true := by decide +kernel
private theorem chunk_106 : checkRange15 74240 40 = true := by decide +kernel
private theorem chunk_107 : checkRange15 74280 40 = true := by decide +kernel
private theorem chunk_108 : checkRange15 74320 40 = true := by decide +kernel
private theorem chunk_109 : checkRange15 74360 40 = true := by decide +kernel
private theorem chunk_110 : checkRange15 74400 40 = true := by decide +kernel
private theorem chunk_111 : checkRange15 74440 40 = true := by decide +kernel
private theorem chunk_112 : checkRange15 74480 40 = true := by decide +kernel
private theorem chunk_113 : checkRange15 74520 40 = true := by decide +kernel
private theorem chunk_114 : checkRange15 74560 40 = true := by decide +kernel
private theorem chunk_115 : checkRange15 74600 40 = true := by decide +kernel
private theorem chunk_116 : checkRange15 74640 40 = true := by decide +kernel
private theorem chunk_117 : checkRange15 74680 40 = true := by decide +kernel
private theorem chunk_118 : checkRange15 74720 40 = true := by decide +kernel
private theorem chunk_119 : checkRange15 74760 40 = true := by decide +kernel
private theorem chunk_120 : checkRange15 74800 40 = true := by decide +kernel
private theorem chunk_121 : checkRange15 74840 40 = true := by decide +kernel
private theorem chunk_122 : checkRange15 74880 40 = true := by decide +kernel
private theorem chunk_123 : checkRange15 74920 40 = true := by decide +kernel
private theorem chunk_124 : checkRange15 74960 40 = true := by decide +kernel
private theorem chunk_125 : checkRange15 75000 40 = true := by decide +kernel
private theorem chunk_126 : checkRange15 75040 40 = true := by decide +kernel
private theorem chunk_127 : checkRange15 75080 40 = true := by decide +kernel
private theorem chunk_128 : checkRange15 75120 40 = true := by decide +kernel
private theorem chunk_129 : checkRange15 75160 40 = true := by decide +kernel
private theorem chunk_130 : checkRange15 75200 40 = true := by decide +kernel
private theorem chunk_131 : checkRange15 75240 40 = true := by decide +kernel
private theorem chunk_132 : checkRange15 75280 40 = true := by decide +kernel
private theorem chunk_133 : checkRange15 75320 40 = true := by decide +kernel
private theorem chunk_134 : checkRange15 75360 40 = true := by decide +kernel
private theorem chunk_135 : checkRange15 75400 40 = true := by decide +kernel
private theorem chunk_136 : checkRange15 75440 40 = true := by decide +kernel
private theorem chunk_137 : checkRange15 75480 40 = true := by decide +kernel
private theorem chunk_138 : checkRange15 75520 40 = true := by decide +kernel
private theorem chunk_139 : checkRange15 75560 40 = true := by decide +kernel
private theorem chunk_140 : checkRange15 75600 40 = true := by decide +kernel
private theorem chunk_141 : checkRange15 75640 40 = true := by decide +kernel
private theorem chunk_142 : checkRange15 75680 40 = true := by decide +kernel
private theorem chunk_143 : checkRange15 75720 40 = true := by decide +kernel
private theorem chunk_144 : checkRange15 75760 40 = true := by decide +kernel
private theorem chunk_145 : checkRange15 75800 40 = true := by decide +kernel
private theorem chunk_146 : checkRange15 75840 40 = true := by decide +kernel
private theorem chunk_147 : checkRange15 75880 40 = true := by decide +kernel
private theorem chunk_148 : checkRange15 75920 40 = true := by decide +kernel
private theorem chunk_149 : checkRange15 75960 40 = true := by decide +kernel
private theorem chunk_150 : checkRange15 76000 40 = true := by decide +kernel
private theorem chunk_151 : checkRange15 76040 40 = true := by decide +kernel
private theorem chunk_152 : checkRange15 76080 40 = true := by decide +kernel
private theorem chunk_153 : checkRange15 76120 40 = true := by decide +kernel
private theorem chunk_154 : checkRange15 76160 40 = true := by decide +kernel
private theorem chunk_155 : checkRange15 76200 40 = true := by decide +kernel
private theorem chunk_156 : checkRange15 76240 40 = true := by decide +kernel
private theorem chunk_157 : checkRange15 76280 40 = true := by decide +kernel
private theorem chunk_158 : checkRange15 76320 40 = true := by decide +kernel
private theorem chunk_159 : checkRange15 76360 40 = true := by decide +kernel
private theorem chunk_160 : checkRange15 76400 40 = true := by decide +kernel
private theorem chunk_161 : checkRange15 76440 40 = true := by decide +kernel
private theorem chunk_162 : checkRange15 76480 40 = true := by decide +kernel
private theorem chunk_163 : checkRange15 76520 40 = true := by decide +kernel
private theorem chunk_164 : checkRange15 76560 40 = true := by decide +kernel
private theorem chunk_165 : checkRange15 76600 40 = true := by decide +kernel
private theorem chunk_166 : checkRange15 76640 40 = true := by decide +kernel
private theorem chunk_167 : checkRange15 76680 40 = true := by decide +kernel
private theorem chunk_168 : checkRange15 76720 40 = true := by decide +kernel
private theorem chunk_169 : checkRange15 76760 40 = true := by decide +kernel
private theorem chunk_170 : checkRange15 76800 40 = true := by decide +kernel
private theorem chunk_171 : checkRange15 76840 40 = true := by decide +kernel
private theorem chunk_172 : checkRange15 76880 40 = true := by decide +kernel
private theorem chunk_173 : checkRange15 76920 40 = true := by decide +kernel
private theorem chunk_174 : checkRange15 76960 40 = true := by decide +kernel
private theorem chunk_175 : checkRange15 77000 40 = true := by decide +kernel
private theorem chunk_176 : checkRange15 77040 40 = true := by decide +kernel
private theorem chunk_177 : checkRange15 77080 40 = true := by decide +kernel
private theorem chunk_178 : checkRange15 77120 40 = true := by decide +kernel
private theorem chunk_179 : checkRange15 77160 40 = true := by decide +kernel
private theorem chunk_180 : checkRange15 77200 40 = true := by decide +kernel
private theorem chunk_181 : checkRange15 77240 40 = true := by decide +kernel
private theorem chunk_182 : checkRange15 77280 40 = true := by decide +kernel
private theorem chunk_183 : checkRange15 77320 40 = true := by decide +kernel
private theorem chunk_184 : checkRange15 77360 40 = true := by decide +kernel
private theorem chunk_185 : checkRange15 77400 40 = true := by decide +kernel
private theorem chunk_186 : checkRange15 77440 40 = true := by decide +kernel
private theorem chunk_187 : checkRange15 77480 40 = true := by decide +kernel
private theorem chunk_188 : checkRange15 77520 40 = true := by decide +kernel
private theorem chunk_189 : checkRange15 77560 40 = true := by decide +kernel
private theorem chunk_190 : checkRange15 77600 40 = true := by decide +kernel
private theorem chunk_191 : checkRange15 77640 40 = true := by decide +kernel
private theorem chunk_192 : checkRange15 77680 40 = true := by decide +kernel
private theorem chunk_193 : checkRange15 77720 40 = true := by decide +kernel
private theorem chunk_194 : checkRange15 77760 40 = true := by decide +kernel
private theorem chunk_195 : checkRange15 77800 40 = true := by decide +kernel
private theorem chunk_196 : checkRange15 77840 40 = true := by decide +kernel
private theorem chunk_197 : checkRange15 77880 40 = true := by decide +kernel
private theorem chunk_198 : checkRange15 77920 40 = true := by decide +kernel
private theorem chunk_199 : checkRange15 77960 40 = true := by decide +kernel
private theorem chunk_200 : checkRange15 78000 40 = true := by decide +kernel
private theorem chunk_201 : checkRange15 78040 40 = true := by decide +kernel
private theorem chunk_202 : checkRange15 78080 40 = true := by decide +kernel
private theorem chunk_203 : checkRange15 78120 40 = true := by decide +kernel
private theorem chunk_204 : checkRange15 78160 40 = true := by decide +kernel
private theorem chunk_205 : checkRange15 78200 40 = true := by decide +kernel
private theorem chunk_206 : checkRange15 78240 40 = true := by decide +kernel
private theorem chunk_207 : checkRange15 78280 40 = true := by decide +kernel
private theorem chunk_208 : checkRange15 78320 40 = true := by decide +kernel
private theorem chunk_209 : checkRange15 78360 40 = true := by decide +kernel
private theorem chunk_210 : checkRange15 78400 40 = true := by decide +kernel
private theorem chunk_211 : checkRange15 78440 40 = true := by decide +kernel
private theorem chunk_212 : checkRange15 78480 40 = true := by decide +kernel
private theorem chunk_213 : checkRange15 78520 40 = true := by decide +kernel
private theorem chunk_214 : checkRange15 78560 40 = true := by decide +kernel
private theorem chunk_215 : checkRange15 78600 40 = true := by decide +kernel
private theorem chunk_216 : checkRange15 78640 40 = true := by decide +kernel
private theorem chunk_217 : checkRange15 78680 40 = true := by decide +kernel
private theorem chunk_218 : checkRange15 78720 40 = true := by decide +kernel
private theorem chunk_219 : checkRange15 78760 40 = true := by decide +kernel
private theorem chunk_220 : checkRange15 78800 40 = true := by decide +kernel
private theorem chunk_221 : checkRange15 78840 40 = true := by decide +kernel
private theorem chunk_222 : checkRange15 78880 40 = true := by decide +kernel
private theorem chunk_223 : checkRange15 78920 40 = true := by decide +kernel
private theorem chunk_224 : checkRange15 78960 40 = true := by decide +kernel
private theorem chunk_225 : checkRange15 79000 40 = true := by decide +kernel
private theorem chunk_226 : checkRange15 79040 40 = true := by decide +kernel
private theorem chunk_227 : checkRange15 79080 40 = true := by decide +kernel
private theorem chunk_228 : checkRange15 79120 40 = true := by decide +kernel
private theorem chunk_229 : checkRange15 79160 40 = true := by decide +kernel
private theorem chunk_230 : checkRange15 79200 40 = true := by decide +kernel
private theorem chunk_231 : checkRange15 79240 40 = true := by decide +kernel
private theorem chunk_232 : checkRange15 79280 40 = true := by decide +kernel
private theorem chunk_233 : checkRange15 79320 40 = true := by decide +kernel
private theorem chunk_234 : checkRange15 79360 40 = true := by decide +kernel
private theorem chunk_235 : checkRange15 79400 40 = true := by decide +kernel
private theorem chunk_236 : checkRange15 79440 40 = true := by decide +kernel
private theorem chunk_237 : checkRange15 79480 40 = true := by decide +kernel
private theorem chunk_238 : checkRange15 79520 40 = true := by decide +kernel
private theorem chunk_239 : checkRange15 79560 40 = true := by decide +kernel
private theorem chunk_240 : checkRange15 79600 40 = true := by decide +kernel
private theorem chunk_241 : checkRange15 79640 40 = true := by decide +kernel
private theorem chunk_242 : checkRange15 79680 40 = true := by decide +kernel
private theorem chunk_243 : checkRange15 79720 40 = true := by decide +kernel
private theorem chunk_244 : checkRange15 79760 40 = true := by decide +kernel
private theorem chunk_245 : checkRange15 79800 40 = true := by decide +kernel
private theorem chunk_246 : checkRange15 79840 40 = true := by decide +kernel
private theorem chunk_247 : checkRange15 79880 40 = true := by decide +kernel
private theorem chunk_248 : checkRange15 79920 40 = true := by decide +kernel
private theorem chunk_249 : checkRange15 79960 40 = true := by decide +kernel

private theorem group_00 (t : ℕ) (hlo : 70000 ≤ t) (hhi : t < 70400) : checkBlock15 t = true := by
  if h : t < 70040 then exact checkRange15_sound 70000 40 chunk_000 t hlo h
  else if h : t < 70080 then exact checkRange15_sound 70040 40 chunk_001 t (by omega) h
  else if h : t < 70120 then exact checkRange15_sound 70080 40 chunk_002 t (by omega) h
  else if h : t < 70160 then exact checkRange15_sound 70120 40 chunk_003 t (by omega) h
  else if h : t < 70200 then exact checkRange15_sound 70160 40 chunk_004 t (by omega) h
  else if h : t < 70240 then exact checkRange15_sound 70200 40 chunk_005 t (by omega) h
  else if h : t < 70280 then exact checkRange15_sound 70240 40 chunk_006 t (by omega) h
  else if h : t < 70320 then exact checkRange15_sound 70280 40 chunk_007 t (by omega) h
  else if h : t < 70360 then exact checkRange15_sound 70320 40 chunk_008 t (by omega) h
  else exact checkRange15_sound 70360 40 chunk_009 t (by omega) hhi
private theorem group_01 (t : ℕ) (hlo : 70400 ≤ t) (hhi : t < 70800) : checkBlock15 t = true := by
  if h : t < 70440 then exact checkRange15_sound 70400 40 chunk_010 t hlo h
  else if h : t < 70480 then exact checkRange15_sound 70440 40 chunk_011 t (by omega) h
  else if h : t < 70520 then exact checkRange15_sound 70480 40 chunk_012 t (by omega) h
  else if h : t < 70560 then exact checkRange15_sound 70520 40 chunk_013 t (by omega) h
  else if h : t < 70600 then exact checkRange15_sound 70560 40 chunk_014 t (by omega) h
  else if h : t < 70640 then exact checkRange15_sound 70600 40 chunk_015 t (by omega) h
  else if h : t < 70680 then exact checkRange15_sound 70640 40 chunk_016 t (by omega) h
  else if h : t < 70720 then exact checkRange15_sound 70680 40 chunk_017 t (by omega) h
  else if h : t < 70760 then exact checkRange15_sound 70720 40 chunk_018 t (by omega) h
  else exact checkRange15_sound 70760 40 chunk_019 t (by omega) hhi
private theorem group_02 (t : ℕ) (hlo : 70800 ≤ t) (hhi : t < 71200) : checkBlock15 t = true := by
  if h : t < 70840 then exact checkRange15_sound 70800 40 chunk_020 t hlo h
  else if h : t < 70880 then exact checkRange15_sound 70840 40 chunk_021 t (by omega) h
  else if h : t < 70920 then exact checkRange15_sound 70880 40 chunk_022 t (by omega) h
  else if h : t < 70960 then exact checkRange15_sound 70920 40 chunk_023 t (by omega) h
  else if h : t < 71000 then exact checkRange15_sound 70960 40 chunk_024 t (by omega) h
  else if h : t < 71040 then exact checkRange15_sound 71000 40 chunk_025 t (by omega) h
  else if h : t < 71080 then exact checkRange15_sound 71040 40 chunk_026 t (by omega) h
  else if h : t < 71120 then exact checkRange15_sound 71080 40 chunk_027 t (by omega) h
  else if h : t < 71160 then exact checkRange15_sound 71120 40 chunk_028 t (by omega) h
  else exact checkRange15_sound 71160 40 chunk_029 t (by omega) hhi
private theorem group_03 (t : ℕ) (hlo : 71200 ≤ t) (hhi : t < 71600) : checkBlock15 t = true := by
  if h : t < 71240 then exact checkRange15_sound 71200 40 chunk_030 t hlo h
  else if h : t < 71280 then exact checkRange15_sound 71240 40 chunk_031 t (by omega) h
  else if h : t < 71320 then exact checkRange15_sound 71280 40 chunk_032 t (by omega) h
  else if h : t < 71360 then exact checkRange15_sound 71320 40 chunk_033 t (by omega) h
  else if h : t < 71400 then exact checkRange15_sound 71360 40 chunk_034 t (by omega) h
  else if h : t < 71440 then exact checkRange15_sound 71400 40 chunk_035 t (by omega) h
  else if h : t < 71480 then exact checkRange15_sound 71440 40 chunk_036 t (by omega) h
  else if h : t < 71520 then exact checkRange15_sound 71480 40 chunk_037 t (by omega) h
  else if h : t < 71560 then exact checkRange15_sound 71520 40 chunk_038 t (by omega) h
  else exact checkRange15_sound 71560 40 chunk_039 t (by omega) hhi
private theorem group_04 (t : ℕ) (hlo : 71600 ≤ t) (hhi : t < 72000) : checkBlock15 t = true := by
  if h : t < 71640 then exact checkRange15_sound 71600 40 chunk_040 t hlo h
  else if h : t < 71680 then exact checkRange15_sound 71640 40 chunk_041 t (by omega) h
  else if h : t < 71720 then exact checkRange15_sound 71680 40 chunk_042 t (by omega) h
  else if h : t < 71760 then exact checkRange15_sound 71720 40 chunk_043 t (by omega) h
  else if h : t < 71800 then exact checkRange15_sound 71760 40 chunk_044 t (by omega) h
  else if h : t < 71840 then exact checkRange15_sound 71800 40 chunk_045 t (by omega) h
  else if h : t < 71880 then exact checkRange15_sound 71840 40 chunk_046 t (by omega) h
  else if h : t < 71920 then exact checkRange15_sound 71880 40 chunk_047 t (by omega) h
  else if h : t < 71960 then exact checkRange15_sound 71920 40 chunk_048 t (by omega) h
  else exact checkRange15_sound 71960 40 chunk_049 t (by omega) hhi
private theorem group_05 (t : ℕ) (hlo : 72000 ≤ t) (hhi : t < 72400) : checkBlock15 t = true := by
  if h : t < 72040 then exact checkRange15_sound 72000 40 chunk_050 t hlo h
  else if h : t < 72080 then exact checkRange15_sound 72040 40 chunk_051 t (by omega) h
  else if h : t < 72120 then exact checkRange15_sound 72080 40 chunk_052 t (by omega) h
  else if h : t < 72160 then exact checkRange15_sound 72120 40 chunk_053 t (by omega) h
  else if h : t < 72200 then exact checkRange15_sound 72160 40 chunk_054 t (by omega) h
  else if h : t < 72240 then exact checkRange15_sound 72200 40 chunk_055 t (by omega) h
  else if h : t < 72280 then exact checkRange15_sound 72240 40 chunk_056 t (by omega) h
  else if h : t < 72320 then exact checkRange15_sound 72280 40 chunk_057 t (by omega) h
  else if h : t < 72360 then exact checkRange15_sound 72320 40 chunk_058 t (by omega) h
  else exact checkRange15_sound 72360 40 chunk_059 t (by omega) hhi
private theorem group_06 (t : ℕ) (hlo : 72400 ≤ t) (hhi : t < 72800) : checkBlock15 t = true := by
  if h : t < 72440 then exact checkRange15_sound 72400 40 chunk_060 t hlo h
  else if h : t < 72480 then exact checkRange15_sound 72440 40 chunk_061 t (by omega) h
  else if h : t < 72520 then exact checkRange15_sound 72480 40 chunk_062 t (by omega) h
  else if h : t < 72560 then exact checkRange15_sound 72520 40 chunk_063 t (by omega) h
  else if h : t < 72600 then exact checkRange15_sound 72560 40 chunk_064 t (by omega) h
  else if h : t < 72640 then exact checkRange15_sound 72600 40 chunk_065 t (by omega) h
  else if h : t < 72680 then exact checkRange15_sound 72640 40 chunk_066 t (by omega) h
  else if h : t < 72720 then exact checkRange15_sound 72680 40 chunk_067 t (by omega) h
  else if h : t < 72760 then exact checkRange15_sound 72720 40 chunk_068 t (by omega) h
  else exact checkRange15_sound 72760 40 chunk_069 t (by omega) hhi
private theorem group_07 (t : ℕ) (hlo : 72800 ≤ t) (hhi : t < 73200) : checkBlock15 t = true := by
  if h : t < 72840 then exact checkRange15_sound 72800 40 chunk_070 t hlo h
  else if h : t < 72880 then exact checkRange15_sound 72840 40 chunk_071 t (by omega) h
  else if h : t < 72920 then exact checkRange15_sound 72880 40 chunk_072 t (by omega) h
  else if h : t < 72960 then exact checkRange15_sound 72920 40 chunk_073 t (by omega) h
  else if h : t < 73000 then exact checkRange15_sound 72960 40 chunk_074 t (by omega) h
  else if h : t < 73040 then exact checkRange15_sound 73000 40 chunk_075 t (by omega) h
  else if h : t < 73080 then exact checkRange15_sound 73040 40 chunk_076 t (by omega) h
  else if h : t < 73120 then exact checkRange15_sound 73080 40 chunk_077 t (by omega) h
  else if h : t < 73160 then exact checkRange15_sound 73120 40 chunk_078 t (by omega) h
  else exact checkRange15_sound 73160 40 chunk_079 t (by omega) hhi
private theorem group_08 (t : ℕ) (hlo : 73200 ≤ t) (hhi : t < 73600) : checkBlock15 t = true := by
  if h : t < 73240 then exact checkRange15_sound 73200 40 chunk_080 t hlo h
  else if h : t < 73280 then exact checkRange15_sound 73240 40 chunk_081 t (by omega) h
  else if h : t < 73320 then exact checkRange15_sound 73280 40 chunk_082 t (by omega) h
  else if h : t < 73360 then exact checkRange15_sound 73320 40 chunk_083 t (by omega) h
  else if h : t < 73400 then exact checkRange15_sound 73360 40 chunk_084 t (by omega) h
  else if h : t < 73440 then exact checkRange15_sound 73400 40 chunk_085 t (by omega) h
  else if h : t < 73480 then exact checkRange15_sound 73440 40 chunk_086 t (by omega) h
  else if h : t < 73520 then exact checkRange15_sound 73480 40 chunk_087 t (by omega) h
  else if h : t < 73560 then exact checkRange15_sound 73520 40 chunk_088 t (by omega) h
  else exact checkRange15_sound 73560 40 chunk_089 t (by omega) hhi
private theorem group_09 (t : ℕ) (hlo : 73600 ≤ t) (hhi : t < 74000) : checkBlock15 t = true := by
  if h : t < 73640 then exact checkRange15_sound 73600 40 chunk_090 t hlo h
  else if h : t < 73680 then exact checkRange15_sound 73640 40 chunk_091 t (by omega) h
  else if h : t < 73720 then exact checkRange15_sound 73680 40 chunk_092 t (by omega) h
  else if h : t < 73760 then exact checkRange15_sound 73720 40 chunk_093 t (by omega) h
  else if h : t < 73800 then exact checkRange15_sound 73760 40 chunk_094 t (by omega) h
  else if h : t < 73840 then exact checkRange15_sound 73800 40 chunk_095 t (by omega) h
  else if h : t < 73880 then exact checkRange15_sound 73840 40 chunk_096 t (by omega) h
  else if h : t < 73920 then exact checkRange15_sound 73880 40 chunk_097 t (by omega) h
  else if h : t < 73960 then exact checkRange15_sound 73920 40 chunk_098 t (by omega) h
  else exact checkRange15_sound 73960 40 chunk_099 t (by omega) hhi
private theorem group_10 (t : ℕ) (hlo : 74000 ≤ t) (hhi : t < 74400) : checkBlock15 t = true := by
  if h : t < 74040 then exact checkRange15_sound 74000 40 chunk_100 t hlo h
  else if h : t < 74080 then exact checkRange15_sound 74040 40 chunk_101 t (by omega) h
  else if h : t < 74120 then exact checkRange15_sound 74080 40 chunk_102 t (by omega) h
  else if h : t < 74160 then exact checkRange15_sound 74120 40 chunk_103 t (by omega) h
  else if h : t < 74200 then exact checkRange15_sound 74160 40 chunk_104 t (by omega) h
  else if h : t < 74240 then exact checkRange15_sound 74200 40 chunk_105 t (by omega) h
  else if h : t < 74280 then exact checkRange15_sound 74240 40 chunk_106 t (by omega) h
  else if h : t < 74320 then exact checkRange15_sound 74280 40 chunk_107 t (by omega) h
  else if h : t < 74360 then exact checkRange15_sound 74320 40 chunk_108 t (by omega) h
  else exact checkRange15_sound 74360 40 chunk_109 t (by omega) hhi
private theorem group_11 (t : ℕ) (hlo : 74400 ≤ t) (hhi : t < 74800) : checkBlock15 t = true := by
  if h : t < 74440 then exact checkRange15_sound 74400 40 chunk_110 t hlo h
  else if h : t < 74480 then exact checkRange15_sound 74440 40 chunk_111 t (by omega) h
  else if h : t < 74520 then exact checkRange15_sound 74480 40 chunk_112 t (by omega) h
  else if h : t < 74560 then exact checkRange15_sound 74520 40 chunk_113 t (by omega) h
  else if h : t < 74600 then exact checkRange15_sound 74560 40 chunk_114 t (by omega) h
  else if h : t < 74640 then exact checkRange15_sound 74600 40 chunk_115 t (by omega) h
  else if h : t < 74680 then exact checkRange15_sound 74640 40 chunk_116 t (by omega) h
  else if h : t < 74720 then exact checkRange15_sound 74680 40 chunk_117 t (by omega) h
  else if h : t < 74760 then exact checkRange15_sound 74720 40 chunk_118 t (by omega) h
  else exact checkRange15_sound 74760 40 chunk_119 t (by omega) hhi
private theorem group_12 (t : ℕ) (hlo : 74800 ≤ t) (hhi : t < 75200) : checkBlock15 t = true := by
  if h : t < 74840 then exact checkRange15_sound 74800 40 chunk_120 t hlo h
  else if h : t < 74880 then exact checkRange15_sound 74840 40 chunk_121 t (by omega) h
  else if h : t < 74920 then exact checkRange15_sound 74880 40 chunk_122 t (by omega) h
  else if h : t < 74960 then exact checkRange15_sound 74920 40 chunk_123 t (by omega) h
  else if h : t < 75000 then exact checkRange15_sound 74960 40 chunk_124 t (by omega) h
  else if h : t < 75040 then exact checkRange15_sound 75000 40 chunk_125 t (by omega) h
  else if h : t < 75080 then exact checkRange15_sound 75040 40 chunk_126 t (by omega) h
  else if h : t < 75120 then exact checkRange15_sound 75080 40 chunk_127 t (by omega) h
  else if h : t < 75160 then exact checkRange15_sound 75120 40 chunk_128 t (by omega) h
  else exact checkRange15_sound 75160 40 chunk_129 t (by omega) hhi
private theorem group_13 (t : ℕ) (hlo : 75200 ≤ t) (hhi : t < 75600) : checkBlock15 t = true := by
  if h : t < 75240 then exact checkRange15_sound 75200 40 chunk_130 t hlo h
  else if h : t < 75280 then exact checkRange15_sound 75240 40 chunk_131 t (by omega) h
  else if h : t < 75320 then exact checkRange15_sound 75280 40 chunk_132 t (by omega) h
  else if h : t < 75360 then exact checkRange15_sound 75320 40 chunk_133 t (by omega) h
  else if h : t < 75400 then exact checkRange15_sound 75360 40 chunk_134 t (by omega) h
  else if h : t < 75440 then exact checkRange15_sound 75400 40 chunk_135 t (by omega) h
  else if h : t < 75480 then exact checkRange15_sound 75440 40 chunk_136 t (by omega) h
  else if h : t < 75520 then exact checkRange15_sound 75480 40 chunk_137 t (by omega) h
  else if h : t < 75560 then exact checkRange15_sound 75520 40 chunk_138 t (by omega) h
  else exact checkRange15_sound 75560 40 chunk_139 t (by omega) hhi
private theorem group_14 (t : ℕ) (hlo : 75600 ≤ t) (hhi : t < 76000) : checkBlock15 t = true := by
  if h : t < 75640 then exact checkRange15_sound 75600 40 chunk_140 t hlo h
  else if h : t < 75680 then exact checkRange15_sound 75640 40 chunk_141 t (by omega) h
  else if h : t < 75720 then exact checkRange15_sound 75680 40 chunk_142 t (by omega) h
  else if h : t < 75760 then exact checkRange15_sound 75720 40 chunk_143 t (by omega) h
  else if h : t < 75800 then exact checkRange15_sound 75760 40 chunk_144 t (by omega) h
  else if h : t < 75840 then exact checkRange15_sound 75800 40 chunk_145 t (by omega) h
  else if h : t < 75880 then exact checkRange15_sound 75840 40 chunk_146 t (by omega) h
  else if h : t < 75920 then exact checkRange15_sound 75880 40 chunk_147 t (by omega) h
  else if h : t < 75960 then exact checkRange15_sound 75920 40 chunk_148 t (by omega) h
  else exact checkRange15_sound 75960 40 chunk_149 t (by omega) hhi
private theorem group_15 (t : ℕ) (hlo : 76000 ≤ t) (hhi : t < 76400) : checkBlock15 t = true := by
  if h : t < 76040 then exact checkRange15_sound 76000 40 chunk_150 t hlo h
  else if h : t < 76080 then exact checkRange15_sound 76040 40 chunk_151 t (by omega) h
  else if h : t < 76120 then exact checkRange15_sound 76080 40 chunk_152 t (by omega) h
  else if h : t < 76160 then exact checkRange15_sound 76120 40 chunk_153 t (by omega) h
  else if h : t < 76200 then exact checkRange15_sound 76160 40 chunk_154 t (by omega) h
  else if h : t < 76240 then exact checkRange15_sound 76200 40 chunk_155 t (by omega) h
  else if h : t < 76280 then exact checkRange15_sound 76240 40 chunk_156 t (by omega) h
  else if h : t < 76320 then exact checkRange15_sound 76280 40 chunk_157 t (by omega) h
  else if h : t < 76360 then exact checkRange15_sound 76320 40 chunk_158 t (by omega) h
  else exact checkRange15_sound 76360 40 chunk_159 t (by omega) hhi
private theorem group_16 (t : ℕ) (hlo : 76400 ≤ t) (hhi : t < 76800) : checkBlock15 t = true := by
  if h : t < 76440 then exact checkRange15_sound 76400 40 chunk_160 t hlo h
  else if h : t < 76480 then exact checkRange15_sound 76440 40 chunk_161 t (by omega) h
  else if h : t < 76520 then exact checkRange15_sound 76480 40 chunk_162 t (by omega) h
  else if h : t < 76560 then exact checkRange15_sound 76520 40 chunk_163 t (by omega) h
  else if h : t < 76600 then exact checkRange15_sound 76560 40 chunk_164 t (by omega) h
  else if h : t < 76640 then exact checkRange15_sound 76600 40 chunk_165 t (by omega) h
  else if h : t < 76680 then exact checkRange15_sound 76640 40 chunk_166 t (by omega) h
  else if h : t < 76720 then exact checkRange15_sound 76680 40 chunk_167 t (by omega) h
  else if h : t < 76760 then exact checkRange15_sound 76720 40 chunk_168 t (by omega) h
  else exact checkRange15_sound 76760 40 chunk_169 t (by omega) hhi
private theorem group_17 (t : ℕ) (hlo : 76800 ≤ t) (hhi : t < 77200) : checkBlock15 t = true := by
  if h : t < 76840 then exact checkRange15_sound 76800 40 chunk_170 t hlo h
  else if h : t < 76880 then exact checkRange15_sound 76840 40 chunk_171 t (by omega) h
  else if h : t < 76920 then exact checkRange15_sound 76880 40 chunk_172 t (by omega) h
  else if h : t < 76960 then exact checkRange15_sound 76920 40 chunk_173 t (by omega) h
  else if h : t < 77000 then exact checkRange15_sound 76960 40 chunk_174 t (by omega) h
  else if h : t < 77040 then exact checkRange15_sound 77000 40 chunk_175 t (by omega) h
  else if h : t < 77080 then exact checkRange15_sound 77040 40 chunk_176 t (by omega) h
  else if h : t < 77120 then exact checkRange15_sound 77080 40 chunk_177 t (by omega) h
  else if h : t < 77160 then exact checkRange15_sound 77120 40 chunk_178 t (by omega) h
  else exact checkRange15_sound 77160 40 chunk_179 t (by omega) hhi
private theorem group_18 (t : ℕ) (hlo : 77200 ≤ t) (hhi : t < 77600) : checkBlock15 t = true := by
  if h : t < 77240 then exact checkRange15_sound 77200 40 chunk_180 t hlo h
  else if h : t < 77280 then exact checkRange15_sound 77240 40 chunk_181 t (by omega) h
  else if h : t < 77320 then exact checkRange15_sound 77280 40 chunk_182 t (by omega) h
  else if h : t < 77360 then exact checkRange15_sound 77320 40 chunk_183 t (by omega) h
  else if h : t < 77400 then exact checkRange15_sound 77360 40 chunk_184 t (by omega) h
  else if h : t < 77440 then exact checkRange15_sound 77400 40 chunk_185 t (by omega) h
  else if h : t < 77480 then exact checkRange15_sound 77440 40 chunk_186 t (by omega) h
  else if h : t < 77520 then exact checkRange15_sound 77480 40 chunk_187 t (by omega) h
  else if h : t < 77560 then exact checkRange15_sound 77520 40 chunk_188 t (by omega) h
  else exact checkRange15_sound 77560 40 chunk_189 t (by omega) hhi
private theorem group_19 (t : ℕ) (hlo : 77600 ≤ t) (hhi : t < 78000) : checkBlock15 t = true := by
  if h : t < 77640 then exact checkRange15_sound 77600 40 chunk_190 t hlo h
  else if h : t < 77680 then exact checkRange15_sound 77640 40 chunk_191 t (by omega) h
  else if h : t < 77720 then exact checkRange15_sound 77680 40 chunk_192 t (by omega) h
  else if h : t < 77760 then exact checkRange15_sound 77720 40 chunk_193 t (by omega) h
  else if h : t < 77800 then exact checkRange15_sound 77760 40 chunk_194 t (by omega) h
  else if h : t < 77840 then exact checkRange15_sound 77800 40 chunk_195 t (by omega) h
  else if h : t < 77880 then exact checkRange15_sound 77840 40 chunk_196 t (by omega) h
  else if h : t < 77920 then exact checkRange15_sound 77880 40 chunk_197 t (by omega) h
  else if h : t < 77960 then exact checkRange15_sound 77920 40 chunk_198 t (by omega) h
  else exact checkRange15_sound 77960 40 chunk_199 t (by omega) hhi
private theorem group_20 (t : ℕ) (hlo : 78000 ≤ t) (hhi : t < 78400) : checkBlock15 t = true := by
  if h : t < 78040 then exact checkRange15_sound 78000 40 chunk_200 t hlo h
  else if h : t < 78080 then exact checkRange15_sound 78040 40 chunk_201 t (by omega) h
  else if h : t < 78120 then exact checkRange15_sound 78080 40 chunk_202 t (by omega) h
  else if h : t < 78160 then exact checkRange15_sound 78120 40 chunk_203 t (by omega) h
  else if h : t < 78200 then exact checkRange15_sound 78160 40 chunk_204 t (by omega) h
  else if h : t < 78240 then exact checkRange15_sound 78200 40 chunk_205 t (by omega) h
  else if h : t < 78280 then exact checkRange15_sound 78240 40 chunk_206 t (by omega) h
  else if h : t < 78320 then exact checkRange15_sound 78280 40 chunk_207 t (by omega) h
  else if h : t < 78360 then exact checkRange15_sound 78320 40 chunk_208 t (by omega) h
  else exact checkRange15_sound 78360 40 chunk_209 t (by omega) hhi
private theorem group_21 (t : ℕ) (hlo : 78400 ≤ t) (hhi : t < 78800) : checkBlock15 t = true := by
  if h : t < 78440 then exact checkRange15_sound 78400 40 chunk_210 t hlo h
  else if h : t < 78480 then exact checkRange15_sound 78440 40 chunk_211 t (by omega) h
  else if h : t < 78520 then exact checkRange15_sound 78480 40 chunk_212 t (by omega) h
  else if h : t < 78560 then exact checkRange15_sound 78520 40 chunk_213 t (by omega) h
  else if h : t < 78600 then exact checkRange15_sound 78560 40 chunk_214 t (by omega) h
  else if h : t < 78640 then exact checkRange15_sound 78600 40 chunk_215 t (by omega) h
  else if h : t < 78680 then exact checkRange15_sound 78640 40 chunk_216 t (by omega) h
  else if h : t < 78720 then exact checkRange15_sound 78680 40 chunk_217 t (by omega) h
  else if h : t < 78760 then exact checkRange15_sound 78720 40 chunk_218 t (by omega) h
  else exact checkRange15_sound 78760 40 chunk_219 t (by omega) hhi
private theorem group_22 (t : ℕ) (hlo : 78800 ≤ t) (hhi : t < 79200) : checkBlock15 t = true := by
  if h : t < 78840 then exact checkRange15_sound 78800 40 chunk_220 t hlo h
  else if h : t < 78880 then exact checkRange15_sound 78840 40 chunk_221 t (by omega) h
  else if h : t < 78920 then exact checkRange15_sound 78880 40 chunk_222 t (by omega) h
  else if h : t < 78960 then exact checkRange15_sound 78920 40 chunk_223 t (by omega) h
  else if h : t < 79000 then exact checkRange15_sound 78960 40 chunk_224 t (by omega) h
  else if h : t < 79040 then exact checkRange15_sound 79000 40 chunk_225 t (by omega) h
  else if h : t < 79080 then exact checkRange15_sound 79040 40 chunk_226 t (by omega) h
  else if h : t < 79120 then exact checkRange15_sound 79080 40 chunk_227 t (by omega) h
  else if h : t < 79160 then exact checkRange15_sound 79120 40 chunk_228 t (by omega) h
  else exact checkRange15_sound 79160 40 chunk_229 t (by omega) hhi
private theorem group_23 (t : ℕ) (hlo : 79200 ≤ t) (hhi : t < 79600) : checkBlock15 t = true := by
  if h : t < 79240 then exact checkRange15_sound 79200 40 chunk_230 t hlo h
  else if h : t < 79280 then exact checkRange15_sound 79240 40 chunk_231 t (by omega) h
  else if h : t < 79320 then exact checkRange15_sound 79280 40 chunk_232 t (by omega) h
  else if h : t < 79360 then exact checkRange15_sound 79320 40 chunk_233 t (by omega) h
  else if h : t < 79400 then exact checkRange15_sound 79360 40 chunk_234 t (by omega) h
  else if h : t < 79440 then exact checkRange15_sound 79400 40 chunk_235 t (by omega) h
  else if h : t < 79480 then exact checkRange15_sound 79440 40 chunk_236 t (by omega) h
  else if h : t < 79520 then exact checkRange15_sound 79480 40 chunk_237 t (by omega) h
  else if h : t < 79560 then exact checkRange15_sound 79520 40 chunk_238 t (by omega) h
  else exact checkRange15_sound 79560 40 chunk_239 t (by omega) hhi
private theorem group_24 (t : ℕ) (hlo : 79600 ≤ t) (hhi : t < 80000) : checkBlock15 t = true := by
  if h : t < 79640 then exact checkRange15_sound 79600 40 chunk_240 t hlo h
  else if h : t < 79680 then exact checkRange15_sound 79640 40 chunk_241 t (by omega) h
  else if h : t < 79720 then exact checkRange15_sound 79680 40 chunk_242 t (by omega) h
  else if h : t < 79760 then exact checkRange15_sound 79720 40 chunk_243 t (by omega) h
  else if h : t < 79800 then exact checkRange15_sound 79760 40 chunk_244 t (by omega) h
  else if h : t < 79840 then exact checkRange15_sound 79800 40 chunk_245 t (by omega) h
  else if h : t < 79880 then exact checkRange15_sound 79840 40 chunk_246 t (by omega) h
  else if h : t < 79920 then exact checkRange15_sound 79880 40 chunk_247 t (by omega) h
  else if h : t < 79960 then exact checkRange15_sound 79920 40 chunk_248 t (by omega) h
  else exact checkRange15_sound 79960 40 chunk_249 t (by omega) hhi

private theorem super_0 (t : ℕ) (hlo : 70000 ≤ t) (hhi : t < 73600) : checkBlock15 t = true := by
  if h : t < 70400 then exact group_00 t hlo h
  else if h : t < 70800 then exact group_01 t (by omega) h
  else if h : t < 71200 then exact group_02 t (by omega) h
  else if h : t < 71600 then exact group_03 t (by omega) h
  else if h : t < 72000 then exact group_04 t (by omega) h
  else if h : t < 72400 then exact group_05 t (by omega) h
  else if h : t < 72800 then exact group_06 t (by omega) h
  else if h : t < 73200 then exact group_07 t (by omega) h
  else exact group_08 t (by omega) hhi
private theorem super_1 (t : ℕ) (hlo : 73600 ≤ t) (hhi : t < 76800) : checkBlock15 t = true := by
  if h : t < 74000 then exact group_09 t hlo h
  else if h : t < 74400 then exact group_10 t (by omega) h
  else if h : t < 74800 then exact group_11 t (by omega) h
  else if h : t < 75200 then exact group_12 t (by omega) h
  else if h : t < 75600 then exact group_13 t (by omega) h
  else if h : t < 76000 then exact group_14 t (by omega) h
  else if h : t < 76400 then exact group_15 t (by omega) h
  else exact group_16 t (by omega) hhi
private theorem super_2 (t : ℕ) (hlo : 76800 ≤ t) (hhi : t < 80000) : checkBlock15 t = true := by
  if h : t < 77200 then exact group_17 t hlo h
  else if h : t < 77600 then exact group_18 t (by omega) h
  else if h : t < 78000 then exact group_19 t (by omega) h
  else if h : t < 78400 then exact group_20 t (by omega) h
  else if h : t < 78800 then exact group_21 t (by omega) h
  else if h : t < 79200 then exact group_22 t (by omega) h
  else if h : t < 79600 then exact group_23 t (by omega) h
  else exact group_24 t (by omega) hhi

private theorem checkBlock15_all (t : ℕ) (hlo : 70000 ≤ t) (hhi : t < 80000) : checkBlock15 t = true := by
  if h : t < 73600 then exact super_0 t hlo h
  else if h : t < 76800 then exact super_1 t (by omega) h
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

end OMA.P_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

open OMA.P_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
      (dvd_pow_self p (by norm_num : 10 ≠ 0)).trans hw
    exact not_dvd_succ_of_mod_ne (by omega) hp_ne hpdvd
  · rw [pow2ModFlat_eq (4 * k + 1) (p * p), ← heq_exp] at hpp_ne
    have hppdvd : p * p ∣ 2 ^ ((p - 1) / 2) + 1 :=
      (show p * p ∣ p ^ 10 from ⟨p ^ 8, by ring⟩).trans hw
    exact not_dvd_succ_of_mod_ne (by nlinarith) hpp_ne hppdvd
