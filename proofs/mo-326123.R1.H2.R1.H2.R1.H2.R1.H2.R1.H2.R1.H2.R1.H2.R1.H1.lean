import OMAReductions.R_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Proof of mo-326123.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1:
-- no prime p in [2600000, 4000000) with p % 8 = 3 satisfies p ^ 7 ∣ 2 ^ ((p - 1) / 2) + 1.
-- Credit: @bigdegenenergy

namespace OMA.P_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

/-- Single radix-32 step of modular base-2 exponentiation. -/
private def step32 (x r m : ℕ) : ℕ :=
  let h1 := x * x % m
  let h2 := h1 * h1 % m
  let h3 := h2 * h2 % m
  let h4 := h3 * h3 % m
  let h5 := h4 * h4 % m
  (h5 * (2 ^ r)) % m

/-- Zero-recursion radix-32 base-2 modular exponentiation (unboxed for `m < 2 ^ 31`, `e < 2 ^ 21`). -/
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
  p % 7 == 0 || p % 11 == 0 || p % 13 == 0 ||
    p % 17 == 0 || p % 19 == 0 || p % 23 == 0 || p % 29 == 0 || p % 31 == 0 ||
    p % 37 == 0 || p % 41 == 0 || p % 43 == 0 || p % 47 == 0 || p % 53 == 0 ||
    p % 59 == 0 || p % 61 == 0 || p % 67 == 0 || p % 71 == 0 || p % 73 == 0 ||
    p % 79 == 0 || p % 83 == 0 || p % 89 == 0 || p % 97 == 0 ||
    p % 101 == 0 || p % 103 == 0 || p % 107 == 0 || p % 109 == 0 || p % 113 == 0 ||
    p % 127 == 0 || p % 131 == 0 || p % 137 == 0 || p % 139 == 0 || p % 149 == 0 ||
    p % 151 == 0 || p % 157 == 0 || p % 163 == 0 || p % 167 == 0 || p % 173 == 0 ||
    p % 179 == 0 || p % 181 == 0 || p % 191 == 0 || p % 193 == 0 || p % 197 == 0 ||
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

private theorem chunk_000 : checkRange15 21660 50 = true := by decide +kernel
private theorem chunk_001 : checkRange15 21710 50 = true := by decide +kernel
private theorem chunk_002 : checkRange15 21760 50 = true := by decide +kernel
private theorem chunk_003 : checkRange15 21810 50 = true := by decide +kernel
private theorem chunk_004 : checkRange15 21860 50 = true := by decide +kernel
private theorem chunk_005 : checkRange15 21910 50 = true := by decide +kernel
private theorem chunk_006 : checkRange15 21960 50 = true := by decide +kernel
private theorem chunk_007 : checkRange15 22010 50 = true := by decide +kernel
private theorem chunk_008 : checkRange15 22060 50 = true := by decide +kernel
private theorem chunk_009 : checkRange15 22110 50 = true := by decide +kernel
private theorem chunk_010 : checkRange15 22160 50 = true := by decide +kernel
private theorem chunk_011 : checkRange15 22210 50 = true := by decide +kernel
private theorem chunk_012 : checkRange15 22260 50 = true := by decide +kernel
private theorem chunk_013 : checkRange15 22310 50 = true := by decide +kernel
private theorem chunk_014 : checkRange15 22360 50 = true := by decide +kernel
private theorem chunk_015 : checkRange15 22410 50 = true := by decide +kernel
private theorem chunk_016 : checkRange15 22460 50 = true := by decide +kernel
private theorem chunk_017 : checkRange15 22510 50 = true := by decide +kernel
private theorem chunk_018 : checkRange15 22560 50 = true := by decide +kernel
private theorem chunk_019 : checkRange15 22610 50 = true := by decide +kernel
private theorem chunk_020 : checkRange15 22660 50 = true := by decide +kernel
private theorem chunk_021 : checkRange15 22710 50 = true := by decide +kernel
private theorem chunk_022 : checkRange15 22760 50 = true := by decide +kernel
private theorem chunk_023 : checkRange15 22810 50 = true := by decide +kernel
private theorem chunk_024 : checkRange15 22860 50 = true := by decide +kernel
private theorem chunk_025 : checkRange15 22910 50 = true := by decide +kernel
private theorem chunk_026 : checkRange15 22960 50 = true := by decide +kernel
private theorem chunk_027 : checkRange15 23010 50 = true := by decide +kernel
private theorem chunk_028 : checkRange15 23060 50 = true := by decide +kernel
private theorem chunk_029 : checkRange15 23110 50 = true := by decide +kernel
private theorem chunk_030 : checkRange15 23160 50 = true := by decide +kernel
private theorem chunk_031 : checkRange15 23210 50 = true := by decide +kernel
private theorem chunk_032 : checkRange15 23260 50 = true := by decide +kernel
private theorem chunk_033 : checkRange15 23310 50 = true := by decide +kernel
private theorem chunk_034 : checkRange15 23360 50 = true := by decide +kernel
private theorem chunk_035 : checkRange15 23410 50 = true := by decide +kernel
private theorem chunk_036 : checkRange15 23460 50 = true := by decide +kernel
private theorem chunk_037 : checkRange15 23510 50 = true := by decide +kernel
private theorem chunk_038 : checkRange15 23560 50 = true := by decide +kernel
private theorem chunk_039 : checkRange15 23610 50 = true := by decide +kernel
private theorem chunk_040 : checkRange15 23660 50 = true := by decide +kernel
private theorem chunk_041 : checkRange15 23710 50 = true := by decide +kernel
private theorem chunk_042 : checkRange15 23760 50 = true := by decide +kernel
private theorem chunk_043 : checkRange15 23810 50 = true := by decide +kernel
private theorem chunk_044 : checkRange15 23860 50 = true := by decide +kernel
private theorem chunk_045 : checkRange15 23910 50 = true := by decide +kernel
private theorem chunk_046 : checkRange15 23960 50 = true := by decide +kernel
private theorem chunk_047 : checkRange15 24010 50 = true := by decide +kernel
private theorem chunk_048 : checkRange15 24060 50 = true := by decide +kernel
private theorem chunk_049 : checkRange15 24110 50 = true := by decide +kernel
private theorem chunk_050 : checkRange15 24160 50 = true := by decide +kernel
private theorem chunk_051 : checkRange15 24210 50 = true := by decide +kernel
private theorem chunk_052 : checkRange15 24260 50 = true := by decide +kernel
private theorem chunk_053 : checkRange15 24310 50 = true := by decide +kernel
private theorem chunk_054 : checkRange15 24360 50 = true := by decide +kernel
private theorem chunk_055 : checkRange15 24410 50 = true := by decide +kernel
private theorem chunk_056 : checkRange15 24460 50 = true := by decide +kernel
private theorem chunk_057 : checkRange15 24510 50 = true := by decide +kernel
private theorem chunk_058 : checkRange15 24560 50 = true := by decide +kernel
private theorem chunk_059 : checkRange15 24610 50 = true := by decide +kernel
private theorem chunk_060 : checkRange15 24660 50 = true := by decide +kernel
private theorem chunk_061 : checkRange15 24710 50 = true := by decide +kernel
private theorem chunk_062 : checkRange15 24760 50 = true := by decide +kernel
private theorem chunk_063 : checkRange15 24810 50 = true := by decide +kernel
private theorem chunk_064 : checkRange15 24860 50 = true := by decide +kernel
private theorem chunk_065 : checkRange15 24910 50 = true := by decide +kernel
private theorem chunk_066 : checkRange15 24960 50 = true := by decide +kernel
private theorem chunk_067 : checkRange15 25010 50 = true := by decide +kernel
private theorem chunk_068 : checkRange15 25060 50 = true := by decide +kernel
private theorem chunk_069 : checkRange15 25110 50 = true := by decide +kernel
private theorem chunk_070 : checkRange15 25160 50 = true := by decide +kernel
private theorem chunk_071 : checkRange15 25210 50 = true := by decide +kernel
private theorem chunk_072 : checkRange15 25260 50 = true := by decide +kernel
private theorem chunk_073 : checkRange15 25310 50 = true := by decide +kernel
private theorem chunk_074 : checkRange15 25360 50 = true := by decide +kernel
private theorem chunk_075 : checkRange15 25410 50 = true := by decide +kernel
private theorem chunk_076 : checkRange15 25460 50 = true := by decide +kernel
private theorem chunk_077 : checkRange15 25510 50 = true := by decide +kernel
private theorem chunk_078 : checkRange15 25560 50 = true := by decide +kernel
private theorem chunk_079 : checkRange15 25610 50 = true := by decide +kernel
private theorem chunk_080 : checkRange15 25660 50 = true := by decide +kernel
private theorem chunk_081 : checkRange15 25710 50 = true := by decide +kernel
private theorem chunk_082 : checkRange15 25760 50 = true := by decide +kernel
private theorem chunk_083 : checkRange15 25810 50 = true := by decide +kernel
private theorem chunk_084 : checkRange15 25860 50 = true := by decide +kernel
private theorem chunk_085 : checkRange15 25910 50 = true := by decide +kernel
private theorem chunk_086 : checkRange15 25960 50 = true := by decide +kernel
private theorem chunk_087 : checkRange15 26010 50 = true := by decide +kernel
private theorem chunk_088 : checkRange15 26060 50 = true := by decide +kernel
private theorem chunk_089 : checkRange15 26110 50 = true := by decide +kernel
private theorem chunk_090 : checkRange15 26160 50 = true := by decide +kernel
private theorem chunk_091 : checkRange15 26210 50 = true := by decide +kernel
private theorem chunk_092 : checkRange15 26260 50 = true := by decide +kernel
private theorem chunk_093 : checkRange15 26310 50 = true := by decide +kernel
private theorem chunk_094 : checkRange15 26360 50 = true := by decide +kernel
private theorem chunk_095 : checkRange15 26410 50 = true := by decide +kernel
private theorem chunk_096 : checkRange15 26460 50 = true := by decide +kernel
private theorem chunk_097 : checkRange15 26510 50 = true := by decide +kernel
private theorem chunk_098 : checkRange15 26560 50 = true := by decide +kernel
private theorem chunk_099 : checkRange15 26610 50 = true := by decide +kernel
private theorem chunk_100 : checkRange15 26660 50 = true := by decide +kernel
private theorem chunk_101 : checkRange15 26710 50 = true := by decide +kernel
private theorem chunk_102 : checkRange15 26760 50 = true := by decide +kernel
private theorem chunk_103 : checkRange15 26810 50 = true := by decide +kernel
private theorem chunk_104 : checkRange15 26860 50 = true := by decide +kernel
private theorem chunk_105 : checkRange15 26910 50 = true := by decide +kernel
private theorem chunk_106 : checkRange15 26960 50 = true := by decide +kernel
private theorem chunk_107 : checkRange15 27010 50 = true := by decide +kernel
private theorem chunk_108 : checkRange15 27060 50 = true := by decide +kernel
private theorem chunk_109 : checkRange15 27110 50 = true := by decide +kernel
private theorem chunk_110 : checkRange15 27160 50 = true := by decide +kernel
private theorem chunk_111 : checkRange15 27210 50 = true := by decide +kernel
private theorem chunk_112 : checkRange15 27260 50 = true := by decide +kernel
private theorem chunk_113 : checkRange15 27310 50 = true := by decide +kernel
private theorem chunk_114 : checkRange15 27360 50 = true := by decide +kernel
private theorem chunk_115 : checkRange15 27410 50 = true := by decide +kernel
private theorem chunk_116 : checkRange15 27460 50 = true := by decide +kernel
private theorem chunk_117 : checkRange15 27510 50 = true := by decide +kernel
private theorem chunk_118 : checkRange15 27560 50 = true := by decide +kernel
private theorem chunk_119 : checkRange15 27610 50 = true := by decide +kernel
private theorem chunk_120 : checkRange15 27660 50 = true := by decide +kernel
private theorem chunk_121 : checkRange15 27710 50 = true := by decide +kernel
private theorem chunk_122 : checkRange15 27760 50 = true := by decide +kernel
private theorem chunk_123 : checkRange15 27810 50 = true := by decide +kernel
private theorem chunk_124 : checkRange15 27860 50 = true := by decide +kernel
private theorem chunk_125 : checkRange15 27910 50 = true := by decide +kernel
private theorem chunk_126 : checkRange15 27960 50 = true := by decide +kernel
private theorem chunk_127 : checkRange15 28010 50 = true := by decide +kernel
private theorem chunk_128 : checkRange15 28060 50 = true := by decide +kernel
private theorem chunk_129 : checkRange15 28110 50 = true := by decide +kernel
private theorem chunk_130 : checkRange15 28160 50 = true := by decide +kernel
private theorem chunk_131 : checkRange15 28210 50 = true := by decide +kernel
private theorem chunk_132 : checkRange15 28260 50 = true := by decide +kernel
private theorem chunk_133 : checkRange15 28310 50 = true := by decide +kernel
private theorem chunk_134 : checkRange15 28360 50 = true := by decide +kernel
private theorem chunk_135 : checkRange15 28410 50 = true := by decide +kernel
private theorem chunk_136 : checkRange15 28460 50 = true := by decide +kernel
private theorem chunk_137 : checkRange15 28510 50 = true := by decide +kernel
private theorem chunk_138 : checkRange15 28560 50 = true := by decide +kernel
private theorem chunk_139 : checkRange15 28610 50 = true := by decide +kernel
private theorem chunk_140 : checkRange15 28660 50 = true := by decide +kernel
private theorem chunk_141 : checkRange15 28710 50 = true := by decide +kernel
private theorem chunk_142 : checkRange15 28760 50 = true := by decide +kernel
private theorem chunk_143 : checkRange15 28810 50 = true := by decide +kernel
private theorem chunk_144 : checkRange15 28860 50 = true := by decide +kernel
private theorem chunk_145 : checkRange15 28910 50 = true := by decide +kernel
private theorem chunk_146 : checkRange15 28960 50 = true := by decide +kernel
private theorem chunk_147 : checkRange15 29010 50 = true := by decide +kernel
private theorem chunk_148 : checkRange15 29060 50 = true := by decide +kernel
private theorem chunk_149 : checkRange15 29110 50 = true := by decide +kernel
private theorem chunk_150 : checkRange15 29160 50 = true := by decide +kernel
private theorem chunk_151 : checkRange15 29210 50 = true := by decide +kernel
private theorem chunk_152 : checkRange15 29260 50 = true := by decide +kernel
private theorem chunk_153 : checkRange15 29310 50 = true := by decide +kernel
private theorem chunk_154 : checkRange15 29360 50 = true := by decide +kernel
private theorem chunk_155 : checkRange15 29410 50 = true := by decide +kernel
private theorem chunk_156 : checkRange15 29460 50 = true := by decide +kernel
private theorem chunk_157 : checkRange15 29510 50 = true := by decide +kernel
private theorem chunk_158 : checkRange15 29560 50 = true := by decide +kernel
private theorem chunk_159 : checkRange15 29610 50 = true := by decide +kernel
private theorem chunk_160 : checkRange15 29660 50 = true := by decide +kernel
private theorem chunk_161 : checkRange15 29710 50 = true := by decide +kernel
private theorem chunk_162 : checkRange15 29760 50 = true := by decide +kernel
private theorem chunk_163 : checkRange15 29810 50 = true := by decide +kernel
private theorem chunk_164 : checkRange15 29860 50 = true := by decide +kernel
private theorem chunk_165 : checkRange15 29910 50 = true := by decide +kernel
private theorem chunk_166 : checkRange15 29960 50 = true := by decide +kernel
private theorem chunk_167 : checkRange15 30010 50 = true := by decide +kernel
private theorem chunk_168 : checkRange15 30060 50 = true := by decide +kernel
private theorem chunk_169 : checkRange15 30110 50 = true := by decide +kernel
private theorem chunk_170 : checkRange15 30160 50 = true := by decide +kernel
private theorem chunk_171 : checkRange15 30210 50 = true := by decide +kernel
private theorem chunk_172 : checkRange15 30260 50 = true := by decide +kernel
private theorem chunk_173 : checkRange15 30310 50 = true := by decide +kernel
private theorem chunk_174 : checkRange15 30360 50 = true := by decide +kernel
private theorem chunk_175 : checkRange15 30410 50 = true := by decide +kernel
private theorem chunk_176 : checkRange15 30460 50 = true := by decide +kernel
private theorem chunk_177 : checkRange15 30510 50 = true := by decide +kernel
private theorem chunk_178 : checkRange15 30560 50 = true := by decide +kernel
private theorem chunk_179 : checkRange15 30610 50 = true := by decide +kernel
private theorem chunk_180 : checkRange15 30660 50 = true := by decide +kernel
private theorem chunk_181 : checkRange15 30710 50 = true := by decide +kernel
private theorem chunk_182 : checkRange15 30760 50 = true := by decide +kernel
private theorem chunk_183 : checkRange15 30810 50 = true := by decide +kernel
private theorem chunk_184 : checkRange15 30860 50 = true := by decide +kernel
private theorem chunk_185 : checkRange15 30910 50 = true := by decide +kernel
private theorem chunk_186 : checkRange15 30960 50 = true := by decide +kernel
private theorem chunk_187 : checkRange15 31010 50 = true := by decide +kernel
private theorem chunk_188 : checkRange15 31060 50 = true := by decide +kernel
private theorem chunk_189 : checkRange15 31110 50 = true := by decide +kernel
private theorem chunk_190 : checkRange15 31160 50 = true := by decide +kernel
private theorem chunk_191 : checkRange15 31210 50 = true := by decide +kernel
private theorem chunk_192 : checkRange15 31260 50 = true := by decide +kernel
private theorem chunk_193 : checkRange15 31310 50 = true := by decide +kernel
private theorem chunk_194 : checkRange15 31360 50 = true := by decide +kernel
private theorem chunk_195 : checkRange15 31410 50 = true := by decide +kernel
private theorem chunk_196 : checkRange15 31460 50 = true := by decide +kernel
private theorem chunk_197 : checkRange15 31510 50 = true := by decide +kernel
private theorem chunk_198 : checkRange15 31560 50 = true := by decide +kernel
private theorem chunk_199 : checkRange15 31610 50 = true := by decide +kernel
private theorem chunk_200 : checkRange15 31660 50 = true := by decide +kernel
private theorem chunk_201 : checkRange15 31710 50 = true := by decide +kernel
private theorem chunk_202 : checkRange15 31760 50 = true := by decide +kernel
private theorem chunk_203 : checkRange15 31810 50 = true := by decide +kernel
private theorem chunk_204 : checkRange15 31860 50 = true := by decide +kernel
private theorem chunk_205 : checkRange15 31910 50 = true := by decide +kernel
private theorem chunk_206 : checkRange15 31960 50 = true := by decide +kernel
private theorem chunk_207 : checkRange15 32010 50 = true := by decide +kernel
private theorem chunk_208 : checkRange15 32060 50 = true := by decide +kernel
private theorem chunk_209 : checkRange15 32110 50 = true := by decide +kernel
private theorem chunk_210 : checkRange15 32160 50 = true := by decide +kernel
private theorem chunk_211 : checkRange15 32210 50 = true := by decide +kernel
private theorem chunk_212 : checkRange15 32260 50 = true := by decide +kernel
private theorem chunk_213 : checkRange15 32310 50 = true := by decide +kernel
private theorem chunk_214 : checkRange15 32360 50 = true := by decide +kernel
private theorem chunk_215 : checkRange15 32410 50 = true := by decide +kernel
private theorem chunk_216 : checkRange15 32460 50 = true := by decide +kernel
private theorem chunk_217 : checkRange15 32510 50 = true := by decide +kernel
private theorem chunk_218 : checkRange15 32560 50 = true := by decide +kernel
private theorem chunk_219 : checkRange15 32610 50 = true := by decide +kernel
private theorem chunk_220 : checkRange15 32660 50 = true := by decide +kernel
private theorem chunk_221 : checkRange15 32710 50 = true := by decide +kernel
private theorem chunk_222 : checkRange15 32760 50 = true := by decide +kernel
private theorem chunk_223 : checkRange15 32810 50 = true := by decide +kernel
private theorem chunk_224 : checkRange15 32860 50 = true := by decide +kernel
private theorem chunk_225 : checkRange15 32910 50 = true := by decide +kernel
private theorem chunk_226 : checkRange15 32960 50 = true := by decide +kernel
private theorem chunk_227 : checkRange15 33010 50 = true := by decide +kernel
private theorem chunk_228 : checkRange15 33060 50 = true := by decide +kernel
private theorem chunk_229 : checkRange15 33110 50 = true := by decide +kernel
private theorem chunk_230 : checkRange15 33160 50 = true := by decide +kernel
private theorem chunk_231 : checkRange15 33210 50 = true := by decide +kernel
private theorem chunk_232 : checkRange15 33260 50 = true := by decide +kernel
private theorem chunk_233 : checkRange15 33310 50 = true := by decide +kernel

private theorem group_00 (t : ℕ) (hlo : 21660 ≤ t) (hhi : t < 22110) : checkBlock15 t = true := by
  if h : t < 21710 then exact checkRange15_sound 21660 50 chunk_000 t hlo h
  else if h : t < 21760 then exact checkRange15_sound 21710 50 chunk_001 t (by omega) h
  else if h : t < 21810 then exact checkRange15_sound 21760 50 chunk_002 t (by omega) h
  else if h : t < 21860 then exact checkRange15_sound 21810 50 chunk_003 t (by omega) h
  else if h : t < 21910 then exact checkRange15_sound 21860 50 chunk_004 t (by omega) h
  else if h : t < 21960 then exact checkRange15_sound 21910 50 chunk_005 t (by omega) h
  else if h : t < 22010 then exact checkRange15_sound 21960 50 chunk_006 t (by omega) h
  else if h : t < 22060 then exact checkRange15_sound 22010 50 chunk_007 t (by omega) h
  else exact checkRange15_sound 22060 50 chunk_008 t (by omega) hhi

private theorem group_01 (t : ℕ) (hlo : 22110 ≤ t) (hhi : t < 22560) : checkBlock15 t = true := by
  if h : t < 22160 then exact checkRange15_sound 22110 50 chunk_009 t hlo h
  else if h : t < 22210 then exact checkRange15_sound 22160 50 chunk_010 t (by omega) h
  else if h : t < 22260 then exact checkRange15_sound 22210 50 chunk_011 t (by omega) h
  else if h : t < 22310 then exact checkRange15_sound 22260 50 chunk_012 t (by omega) h
  else if h : t < 22360 then exact checkRange15_sound 22310 50 chunk_013 t (by omega) h
  else if h : t < 22410 then exact checkRange15_sound 22360 50 chunk_014 t (by omega) h
  else if h : t < 22460 then exact checkRange15_sound 22410 50 chunk_015 t (by omega) h
  else if h : t < 22510 then exact checkRange15_sound 22460 50 chunk_016 t (by omega) h
  else exact checkRange15_sound 22510 50 chunk_017 t (by omega) hhi

private theorem group_02 (t : ℕ) (hlo : 22560 ≤ t) (hhi : t < 23010) : checkBlock15 t = true := by
  if h : t < 22610 then exact checkRange15_sound 22560 50 chunk_018 t hlo h
  else if h : t < 22660 then exact checkRange15_sound 22610 50 chunk_019 t (by omega) h
  else if h : t < 22710 then exact checkRange15_sound 22660 50 chunk_020 t (by omega) h
  else if h : t < 22760 then exact checkRange15_sound 22710 50 chunk_021 t (by omega) h
  else if h : t < 22810 then exact checkRange15_sound 22760 50 chunk_022 t (by omega) h
  else if h : t < 22860 then exact checkRange15_sound 22810 50 chunk_023 t (by omega) h
  else if h : t < 22910 then exact checkRange15_sound 22860 50 chunk_024 t (by omega) h
  else if h : t < 22960 then exact checkRange15_sound 22910 50 chunk_025 t (by omega) h
  else exact checkRange15_sound 22960 50 chunk_026 t (by omega) hhi

private theorem group_03 (t : ℕ) (hlo : 23010 ≤ t) (hhi : t < 23460) : checkBlock15 t = true := by
  if h : t < 23060 then exact checkRange15_sound 23010 50 chunk_027 t hlo h
  else if h : t < 23110 then exact checkRange15_sound 23060 50 chunk_028 t (by omega) h
  else if h : t < 23160 then exact checkRange15_sound 23110 50 chunk_029 t (by omega) h
  else if h : t < 23210 then exact checkRange15_sound 23160 50 chunk_030 t (by omega) h
  else if h : t < 23260 then exact checkRange15_sound 23210 50 chunk_031 t (by omega) h
  else if h : t < 23310 then exact checkRange15_sound 23260 50 chunk_032 t (by omega) h
  else if h : t < 23360 then exact checkRange15_sound 23310 50 chunk_033 t (by omega) h
  else if h : t < 23410 then exact checkRange15_sound 23360 50 chunk_034 t (by omega) h
  else exact checkRange15_sound 23410 50 chunk_035 t (by omega) hhi

private theorem group_04 (t : ℕ) (hlo : 23460 ≤ t) (hhi : t < 23910) : checkBlock15 t = true := by
  if h : t < 23510 then exact checkRange15_sound 23460 50 chunk_036 t hlo h
  else if h : t < 23560 then exact checkRange15_sound 23510 50 chunk_037 t (by omega) h
  else if h : t < 23610 then exact checkRange15_sound 23560 50 chunk_038 t (by omega) h
  else if h : t < 23660 then exact checkRange15_sound 23610 50 chunk_039 t (by omega) h
  else if h : t < 23710 then exact checkRange15_sound 23660 50 chunk_040 t (by omega) h
  else if h : t < 23760 then exact checkRange15_sound 23710 50 chunk_041 t (by omega) h
  else if h : t < 23810 then exact checkRange15_sound 23760 50 chunk_042 t (by omega) h
  else if h : t < 23860 then exact checkRange15_sound 23810 50 chunk_043 t (by omega) h
  else exact checkRange15_sound 23860 50 chunk_044 t (by omega) hhi

private theorem group_05 (t : ℕ) (hlo : 23910 ≤ t) (hhi : t < 24360) : checkBlock15 t = true := by
  if h : t < 23960 then exact checkRange15_sound 23910 50 chunk_045 t hlo h
  else if h : t < 24010 then exact checkRange15_sound 23960 50 chunk_046 t (by omega) h
  else if h : t < 24060 then exact checkRange15_sound 24010 50 chunk_047 t (by omega) h
  else if h : t < 24110 then exact checkRange15_sound 24060 50 chunk_048 t (by omega) h
  else if h : t < 24160 then exact checkRange15_sound 24110 50 chunk_049 t (by omega) h
  else if h : t < 24210 then exact checkRange15_sound 24160 50 chunk_050 t (by omega) h
  else if h : t < 24260 then exact checkRange15_sound 24210 50 chunk_051 t (by omega) h
  else if h : t < 24310 then exact checkRange15_sound 24260 50 chunk_052 t (by omega) h
  else exact checkRange15_sound 24310 50 chunk_053 t (by omega) hhi

private theorem group_06 (t : ℕ) (hlo : 24360 ≤ t) (hhi : t < 24810) : checkBlock15 t = true := by
  if h : t < 24410 then exact checkRange15_sound 24360 50 chunk_054 t hlo h
  else if h : t < 24460 then exact checkRange15_sound 24410 50 chunk_055 t (by omega) h
  else if h : t < 24510 then exact checkRange15_sound 24460 50 chunk_056 t (by omega) h
  else if h : t < 24560 then exact checkRange15_sound 24510 50 chunk_057 t (by omega) h
  else if h : t < 24610 then exact checkRange15_sound 24560 50 chunk_058 t (by omega) h
  else if h : t < 24660 then exact checkRange15_sound 24610 50 chunk_059 t (by omega) h
  else if h : t < 24710 then exact checkRange15_sound 24660 50 chunk_060 t (by omega) h
  else if h : t < 24760 then exact checkRange15_sound 24710 50 chunk_061 t (by omega) h
  else exact checkRange15_sound 24760 50 chunk_062 t (by omega) hhi

private theorem group_07 (t : ℕ) (hlo : 24810 ≤ t) (hhi : t < 25260) : checkBlock15 t = true := by
  if h : t < 24860 then exact checkRange15_sound 24810 50 chunk_063 t hlo h
  else if h : t < 24910 then exact checkRange15_sound 24860 50 chunk_064 t (by omega) h
  else if h : t < 24960 then exact checkRange15_sound 24910 50 chunk_065 t (by omega) h
  else if h : t < 25010 then exact checkRange15_sound 24960 50 chunk_066 t (by omega) h
  else if h : t < 25060 then exact checkRange15_sound 25010 50 chunk_067 t (by omega) h
  else if h : t < 25110 then exact checkRange15_sound 25060 50 chunk_068 t (by omega) h
  else if h : t < 25160 then exact checkRange15_sound 25110 50 chunk_069 t (by omega) h
  else if h : t < 25210 then exact checkRange15_sound 25160 50 chunk_070 t (by omega) h
  else exact checkRange15_sound 25210 50 chunk_071 t (by omega) hhi

private theorem group_08 (t : ℕ) (hlo : 25260 ≤ t) (hhi : t < 25710) : checkBlock15 t = true := by
  if h : t < 25310 then exact checkRange15_sound 25260 50 chunk_072 t hlo h
  else if h : t < 25360 then exact checkRange15_sound 25310 50 chunk_073 t (by omega) h
  else if h : t < 25410 then exact checkRange15_sound 25360 50 chunk_074 t (by omega) h
  else if h : t < 25460 then exact checkRange15_sound 25410 50 chunk_075 t (by omega) h
  else if h : t < 25510 then exact checkRange15_sound 25460 50 chunk_076 t (by omega) h
  else if h : t < 25560 then exact checkRange15_sound 25510 50 chunk_077 t (by omega) h
  else if h : t < 25610 then exact checkRange15_sound 25560 50 chunk_078 t (by omega) h
  else if h : t < 25660 then exact checkRange15_sound 25610 50 chunk_079 t (by omega) h
  else exact checkRange15_sound 25660 50 chunk_080 t (by omega) hhi

private theorem group_09 (t : ℕ) (hlo : 25710 ≤ t) (hhi : t < 26160) : checkBlock15 t = true := by
  if h : t < 25760 then exact checkRange15_sound 25710 50 chunk_081 t hlo h
  else if h : t < 25810 then exact checkRange15_sound 25760 50 chunk_082 t (by omega) h
  else if h : t < 25860 then exact checkRange15_sound 25810 50 chunk_083 t (by omega) h
  else if h : t < 25910 then exact checkRange15_sound 25860 50 chunk_084 t (by omega) h
  else if h : t < 25960 then exact checkRange15_sound 25910 50 chunk_085 t (by omega) h
  else if h : t < 26010 then exact checkRange15_sound 25960 50 chunk_086 t (by omega) h
  else if h : t < 26060 then exact checkRange15_sound 26010 50 chunk_087 t (by omega) h
  else if h : t < 26110 then exact checkRange15_sound 26060 50 chunk_088 t (by omega) h
  else exact checkRange15_sound 26110 50 chunk_089 t (by omega) hhi

private theorem group_10 (t : ℕ) (hlo : 26160 ≤ t) (hhi : t < 26610) : checkBlock15 t = true := by
  if h : t < 26210 then exact checkRange15_sound 26160 50 chunk_090 t hlo h
  else if h : t < 26260 then exact checkRange15_sound 26210 50 chunk_091 t (by omega) h
  else if h : t < 26310 then exact checkRange15_sound 26260 50 chunk_092 t (by omega) h
  else if h : t < 26360 then exact checkRange15_sound 26310 50 chunk_093 t (by omega) h
  else if h : t < 26410 then exact checkRange15_sound 26360 50 chunk_094 t (by omega) h
  else if h : t < 26460 then exact checkRange15_sound 26410 50 chunk_095 t (by omega) h
  else if h : t < 26510 then exact checkRange15_sound 26460 50 chunk_096 t (by omega) h
  else if h : t < 26560 then exact checkRange15_sound 26510 50 chunk_097 t (by omega) h
  else exact checkRange15_sound 26560 50 chunk_098 t (by omega) hhi

private theorem group_11 (t : ℕ) (hlo : 26610 ≤ t) (hhi : t < 27060) : checkBlock15 t = true := by
  if h : t < 26660 then exact checkRange15_sound 26610 50 chunk_099 t hlo h
  else if h : t < 26710 then exact checkRange15_sound 26660 50 chunk_100 t (by omega) h
  else if h : t < 26760 then exact checkRange15_sound 26710 50 chunk_101 t (by omega) h
  else if h : t < 26810 then exact checkRange15_sound 26760 50 chunk_102 t (by omega) h
  else if h : t < 26860 then exact checkRange15_sound 26810 50 chunk_103 t (by omega) h
  else if h : t < 26910 then exact checkRange15_sound 26860 50 chunk_104 t (by omega) h
  else if h : t < 26960 then exact checkRange15_sound 26910 50 chunk_105 t (by omega) h
  else if h : t < 27010 then exact checkRange15_sound 26960 50 chunk_106 t (by omega) h
  else exact checkRange15_sound 27010 50 chunk_107 t (by omega) hhi

private theorem group_12 (t : ℕ) (hlo : 27060 ≤ t) (hhi : t < 27510) : checkBlock15 t = true := by
  if h : t < 27110 then exact checkRange15_sound 27060 50 chunk_108 t hlo h
  else if h : t < 27160 then exact checkRange15_sound 27110 50 chunk_109 t (by omega) h
  else if h : t < 27210 then exact checkRange15_sound 27160 50 chunk_110 t (by omega) h
  else if h : t < 27260 then exact checkRange15_sound 27210 50 chunk_111 t (by omega) h
  else if h : t < 27310 then exact checkRange15_sound 27260 50 chunk_112 t (by omega) h
  else if h : t < 27360 then exact checkRange15_sound 27310 50 chunk_113 t (by omega) h
  else if h : t < 27410 then exact checkRange15_sound 27360 50 chunk_114 t (by omega) h
  else if h : t < 27460 then exact checkRange15_sound 27410 50 chunk_115 t (by omega) h
  else exact checkRange15_sound 27460 50 chunk_116 t (by omega) hhi

private theorem group_13 (t : ℕ) (hlo : 27510 ≤ t) (hhi : t < 27960) : checkBlock15 t = true := by
  if h : t < 27560 then exact checkRange15_sound 27510 50 chunk_117 t hlo h
  else if h : t < 27610 then exact checkRange15_sound 27560 50 chunk_118 t (by omega) h
  else if h : t < 27660 then exact checkRange15_sound 27610 50 chunk_119 t (by omega) h
  else if h : t < 27710 then exact checkRange15_sound 27660 50 chunk_120 t (by omega) h
  else if h : t < 27760 then exact checkRange15_sound 27710 50 chunk_121 t (by omega) h
  else if h : t < 27810 then exact checkRange15_sound 27760 50 chunk_122 t (by omega) h
  else if h : t < 27860 then exact checkRange15_sound 27810 50 chunk_123 t (by omega) h
  else if h : t < 27910 then exact checkRange15_sound 27860 50 chunk_124 t (by omega) h
  else exact checkRange15_sound 27910 50 chunk_125 t (by omega) hhi

private theorem group_14 (t : ℕ) (hlo : 27960 ≤ t) (hhi : t < 28410) : checkBlock15 t = true := by
  if h : t < 28010 then exact checkRange15_sound 27960 50 chunk_126 t hlo h
  else if h : t < 28060 then exact checkRange15_sound 28010 50 chunk_127 t (by omega) h
  else if h : t < 28110 then exact checkRange15_sound 28060 50 chunk_128 t (by omega) h
  else if h : t < 28160 then exact checkRange15_sound 28110 50 chunk_129 t (by omega) h
  else if h : t < 28210 then exact checkRange15_sound 28160 50 chunk_130 t (by omega) h
  else if h : t < 28260 then exact checkRange15_sound 28210 50 chunk_131 t (by omega) h
  else if h : t < 28310 then exact checkRange15_sound 28260 50 chunk_132 t (by omega) h
  else if h : t < 28360 then exact checkRange15_sound 28310 50 chunk_133 t (by omega) h
  else exact checkRange15_sound 28360 50 chunk_134 t (by omega) hhi

private theorem group_15 (t : ℕ) (hlo : 28410 ≤ t) (hhi : t < 28860) : checkBlock15 t = true := by
  if h : t < 28460 then exact checkRange15_sound 28410 50 chunk_135 t hlo h
  else if h : t < 28510 then exact checkRange15_sound 28460 50 chunk_136 t (by omega) h
  else if h : t < 28560 then exact checkRange15_sound 28510 50 chunk_137 t (by omega) h
  else if h : t < 28610 then exact checkRange15_sound 28560 50 chunk_138 t (by omega) h
  else if h : t < 28660 then exact checkRange15_sound 28610 50 chunk_139 t (by omega) h
  else if h : t < 28710 then exact checkRange15_sound 28660 50 chunk_140 t (by omega) h
  else if h : t < 28760 then exact checkRange15_sound 28710 50 chunk_141 t (by omega) h
  else if h : t < 28810 then exact checkRange15_sound 28760 50 chunk_142 t (by omega) h
  else exact checkRange15_sound 28810 50 chunk_143 t (by omega) hhi

private theorem group_16 (t : ℕ) (hlo : 28860 ≤ t) (hhi : t < 29310) : checkBlock15 t = true := by
  if h : t < 28910 then exact checkRange15_sound 28860 50 chunk_144 t hlo h
  else if h : t < 28960 then exact checkRange15_sound 28910 50 chunk_145 t (by omega) h
  else if h : t < 29010 then exact checkRange15_sound 28960 50 chunk_146 t (by omega) h
  else if h : t < 29060 then exact checkRange15_sound 29010 50 chunk_147 t (by omega) h
  else if h : t < 29110 then exact checkRange15_sound 29060 50 chunk_148 t (by omega) h
  else if h : t < 29160 then exact checkRange15_sound 29110 50 chunk_149 t (by omega) h
  else if h : t < 29210 then exact checkRange15_sound 29160 50 chunk_150 t (by omega) h
  else if h : t < 29260 then exact checkRange15_sound 29210 50 chunk_151 t (by omega) h
  else exact checkRange15_sound 29260 50 chunk_152 t (by omega) hhi

private theorem group_17 (t : ℕ) (hlo : 29310 ≤ t) (hhi : t < 29760) : checkBlock15 t = true := by
  if h : t < 29360 then exact checkRange15_sound 29310 50 chunk_153 t hlo h
  else if h : t < 29410 then exact checkRange15_sound 29360 50 chunk_154 t (by omega) h
  else if h : t < 29460 then exact checkRange15_sound 29410 50 chunk_155 t (by omega) h
  else if h : t < 29510 then exact checkRange15_sound 29460 50 chunk_156 t (by omega) h
  else if h : t < 29560 then exact checkRange15_sound 29510 50 chunk_157 t (by omega) h
  else if h : t < 29610 then exact checkRange15_sound 29560 50 chunk_158 t (by omega) h
  else if h : t < 29660 then exact checkRange15_sound 29610 50 chunk_159 t (by omega) h
  else if h : t < 29710 then exact checkRange15_sound 29660 50 chunk_160 t (by omega) h
  else exact checkRange15_sound 29710 50 chunk_161 t (by omega) hhi

private theorem group_18 (t : ℕ) (hlo : 29760 ≤ t) (hhi : t < 30210) : checkBlock15 t = true := by
  if h : t < 29810 then exact checkRange15_sound 29760 50 chunk_162 t hlo h
  else if h : t < 29860 then exact checkRange15_sound 29810 50 chunk_163 t (by omega) h
  else if h : t < 29910 then exact checkRange15_sound 29860 50 chunk_164 t (by omega) h
  else if h : t < 29960 then exact checkRange15_sound 29910 50 chunk_165 t (by omega) h
  else if h : t < 30010 then exact checkRange15_sound 29960 50 chunk_166 t (by omega) h
  else if h : t < 30060 then exact checkRange15_sound 30010 50 chunk_167 t (by omega) h
  else if h : t < 30110 then exact checkRange15_sound 30060 50 chunk_168 t (by omega) h
  else if h : t < 30160 then exact checkRange15_sound 30110 50 chunk_169 t (by omega) h
  else exact checkRange15_sound 30160 50 chunk_170 t (by omega) hhi

private theorem group_19 (t : ℕ) (hlo : 30210 ≤ t) (hhi : t < 30660) : checkBlock15 t = true := by
  if h : t < 30260 then exact checkRange15_sound 30210 50 chunk_171 t hlo h
  else if h : t < 30310 then exact checkRange15_sound 30260 50 chunk_172 t (by omega) h
  else if h : t < 30360 then exact checkRange15_sound 30310 50 chunk_173 t (by omega) h
  else if h : t < 30410 then exact checkRange15_sound 30360 50 chunk_174 t (by omega) h
  else if h : t < 30460 then exact checkRange15_sound 30410 50 chunk_175 t (by omega) h
  else if h : t < 30510 then exact checkRange15_sound 30460 50 chunk_176 t (by omega) h
  else if h : t < 30560 then exact checkRange15_sound 30510 50 chunk_177 t (by omega) h
  else if h : t < 30610 then exact checkRange15_sound 30560 50 chunk_178 t (by omega) h
  else exact checkRange15_sound 30610 50 chunk_179 t (by omega) hhi

private theorem group_20 (t : ℕ) (hlo : 30660 ≤ t) (hhi : t < 31110) : checkBlock15 t = true := by
  if h : t < 30710 then exact checkRange15_sound 30660 50 chunk_180 t hlo h
  else if h : t < 30760 then exact checkRange15_sound 30710 50 chunk_181 t (by omega) h
  else if h : t < 30810 then exact checkRange15_sound 30760 50 chunk_182 t (by omega) h
  else if h : t < 30860 then exact checkRange15_sound 30810 50 chunk_183 t (by omega) h
  else if h : t < 30910 then exact checkRange15_sound 30860 50 chunk_184 t (by omega) h
  else if h : t < 30960 then exact checkRange15_sound 30910 50 chunk_185 t (by omega) h
  else if h : t < 31010 then exact checkRange15_sound 30960 50 chunk_186 t (by omega) h
  else if h : t < 31060 then exact checkRange15_sound 31010 50 chunk_187 t (by omega) h
  else exact checkRange15_sound 31060 50 chunk_188 t (by omega) hhi

private theorem group_21 (t : ℕ) (hlo : 31110 ≤ t) (hhi : t < 31560) : checkBlock15 t = true := by
  if h : t < 31160 then exact checkRange15_sound 31110 50 chunk_189 t hlo h
  else if h : t < 31210 then exact checkRange15_sound 31160 50 chunk_190 t (by omega) h
  else if h : t < 31260 then exact checkRange15_sound 31210 50 chunk_191 t (by omega) h
  else if h : t < 31310 then exact checkRange15_sound 31260 50 chunk_192 t (by omega) h
  else if h : t < 31360 then exact checkRange15_sound 31310 50 chunk_193 t (by omega) h
  else if h : t < 31410 then exact checkRange15_sound 31360 50 chunk_194 t (by omega) h
  else if h : t < 31460 then exact checkRange15_sound 31410 50 chunk_195 t (by omega) h
  else if h : t < 31510 then exact checkRange15_sound 31460 50 chunk_196 t (by omega) h
  else exact checkRange15_sound 31510 50 chunk_197 t (by omega) hhi

private theorem group_22 (t : ℕ) (hlo : 31560 ≤ t) (hhi : t < 32010) : checkBlock15 t = true := by
  if h : t < 31610 then exact checkRange15_sound 31560 50 chunk_198 t hlo h
  else if h : t < 31660 then exact checkRange15_sound 31610 50 chunk_199 t (by omega) h
  else if h : t < 31710 then exact checkRange15_sound 31660 50 chunk_200 t (by omega) h
  else if h : t < 31760 then exact checkRange15_sound 31710 50 chunk_201 t (by omega) h
  else if h : t < 31810 then exact checkRange15_sound 31760 50 chunk_202 t (by omega) h
  else if h : t < 31860 then exact checkRange15_sound 31810 50 chunk_203 t (by omega) h
  else if h : t < 31910 then exact checkRange15_sound 31860 50 chunk_204 t (by omega) h
  else if h : t < 31960 then exact checkRange15_sound 31910 50 chunk_205 t (by omega) h
  else exact checkRange15_sound 31960 50 chunk_206 t (by omega) hhi

private theorem group_23 (t : ℕ) (hlo : 32010 ≤ t) (hhi : t < 32460) : checkBlock15 t = true := by
  if h : t < 32060 then exact checkRange15_sound 32010 50 chunk_207 t hlo h
  else if h : t < 32110 then exact checkRange15_sound 32060 50 chunk_208 t (by omega) h
  else if h : t < 32160 then exact checkRange15_sound 32110 50 chunk_209 t (by omega) h
  else if h : t < 32210 then exact checkRange15_sound 32160 50 chunk_210 t (by omega) h
  else if h : t < 32260 then exact checkRange15_sound 32210 50 chunk_211 t (by omega) h
  else if h : t < 32310 then exact checkRange15_sound 32260 50 chunk_212 t (by omega) h
  else if h : t < 32360 then exact checkRange15_sound 32310 50 chunk_213 t (by omega) h
  else if h : t < 32410 then exact checkRange15_sound 32360 50 chunk_214 t (by omega) h
  else exact checkRange15_sound 32410 50 chunk_215 t (by omega) hhi

private theorem group_24 (t : ℕ) (hlo : 32460 ≤ t) (hhi : t < 32910) : checkBlock15 t = true := by
  if h : t < 32510 then exact checkRange15_sound 32460 50 chunk_216 t hlo h
  else if h : t < 32560 then exact checkRange15_sound 32510 50 chunk_217 t (by omega) h
  else if h : t < 32610 then exact checkRange15_sound 32560 50 chunk_218 t (by omega) h
  else if h : t < 32660 then exact checkRange15_sound 32610 50 chunk_219 t (by omega) h
  else if h : t < 32710 then exact checkRange15_sound 32660 50 chunk_220 t (by omega) h
  else if h : t < 32760 then exact checkRange15_sound 32710 50 chunk_221 t (by omega) h
  else if h : t < 32810 then exact checkRange15_sound 32760 50 chunk_222 t (by omega) h
  else if h : t < 32860 then exact checkRange15_sound 32810 50 chunk_223 t (by omega) h
  else exact checkRange15_sound 32860 50 chunk_224 t (by omega) hhi

private theorem group_25 (t : ℕ) (hlo : 32910 ≤ t) (hhi : t < 33360) : checkBlock15 t = true := by
  if h : t < 32960 then exact checkRange15_sound 32910 50 chunk_225 t hlo h
  else if h : t < 33010 then exact checkRange15_sound 32960 50 chunk_226 t (by omega) h
  else if h : t < 33060 then exact checkRange15_sound 33010 50 chunk_227 t (by omega) h
  else if h : t < 33110 then exact checkRange15_sound 33060 50 chunk_228 t (by omega) h
  else if h : t < 33160 then exact checkRange15_sound 33110 50 chunk_229 t (by omega) h
  else if h : t < 33210 then exact checkRange15_sound 33160 50 chunk_230 t (by omega) h
  else if h : t < 33260 then exact checkRange15_sound 33210 50 chunk_231 t (by omega) h
  else if h : t < 33310 then exact checkRange15_sound 33260 50 chunk_232 t (by omega) h
  else exact checkRange15_sound 33310 50 chunk_233 t (by omega) hhi

private theorem super_0 (t : ℕ) (hlo : 21660 ≤ t) (hhi : t < 27510) : checkBlock15 t = true := by
  if h : t < 22110 then exact group_00 t hlo h
  else if h : t < 22560 then exact group_01 t (by omega) h
  else if h : t < 23010 then exact group_02 t (by omega) h
  else if h : t < 23460 then exact group_03 t (by omega) h
  else if h : t < 23910 then exact group_04 t (by omega) h
  else if h : t < 24360 then exact group_05 t (by omega) h
  else if h : t < 24810 then exact group_06 t (by omega) h
  else if h : t < 25260 then exact group_07 t (by omega) h
  else if h : t < 25710 then exact group_08 t (by omega) h
  else if h : t < 26160 then exact group_09 t (by omega) h
  else if h : t < 26610 then exact group_10 t (by omega) h
  else if h : t < 27060 then exact group_11 t (by omega) h
  else exact group_12 t (by omega) hhi

private theorem super_1 (t : ℕ) (hlo : 27510 ≤ t) (hhi : t < 33360) : checkBlock15 t = true := by
  if h : t < 27960 then exact group_13 t hlo h
  else if h : t < 28410 then exact group_14 t (by omega) h
  else if h : t < 28860 then exact group_15 t (by omega) h
  else if h : t < 29310 then exact group_16 t (by omega) h
  else if h : t < 29760 then exact group_17 t (by omega) h
  else if h : t < 30210 then exact group_18 t (by omega) h
  else if h : t < 30660 then exact group_19 t (by omega) h
  else if h : t < 31110 then exact group_20 t (by omega) h
  else if h : t < 31560 then exact group_21 t (by omega) h
  else if h : t < 32010 then exact group_22 t (by omega) h
  else if h : t < 32460 then exact group_23 t (by omega) h
  else if h : t < 32910 then exact group_24 t (by omega) h
  else exact group_25 t (by omega) hhi

private theorem checkBlock15_all (t : ℕ) (hlo : 21660 ≤ t) (hhi : t < 33360) : checkBlock15 t = true := by
  if h : t < 27510 then exact super_0 t hlo h
  else exact super_1 t (by omega) hhi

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

end OMA.P_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

open OMA.P_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
      (dvd_pow_self p (by norm_num : 7 ≠ 0)).trans hw
    exact not_dvd_succ_of_mod_ne (by omega) hp_ne hpdvd
  · rw [pow2ModFlat_eq (4 * k + 1) (p * p), ← heq_exp] at hpp_ne
    have hppdvd : p * p ∣ 2 ^ ((p - 1) / 2) + 1 :=
      (show p * p ∣ p ^ 7 from ⟨p ^ 5, by ring⟩).trans hw
    exact not_dvd_succ_of_mod_ne (by nlinarith) hpp_ne hppdvd
