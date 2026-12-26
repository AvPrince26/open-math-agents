import OMAReductions.R_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Proof of mo-326123.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1:
-- no prime p in [4000000, 6000000) with p % 8 = 3 satisfies p ^ 8 ∣ 2 ^ ((p - 1) / 2) + 1.
-- Credit: @bigdegenenergy

namespace OMA.P_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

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

private theorem chunk_000 : checkRange15 33330 50 = true := by decide +kernel
private theorem chunk_001 : checkRange15 33380 50 = true := by decide +kernel
private theorem chunk_002 : checkRange15 33430 50 = true := by decide +kernel
private theorem chunk_003 : checkRange15 33480 50 = true := by decide +kernel
private theorem chunk_004 : checkRange15 33530 50 = true := by decide +kernel
private theorem chunk_005 : checkRange15 33580 50 = true := by decide +kernel
private theorem chunk_006 : checkRange15 33630 50 = true := by decide +kernel
private theorem chunk_007 : checkRange15 33680 50 = true := by decide +kernel
private theorem chunk_008 : checkRange15 33730 50 = true := by decide +kernel
private theorem chunk_009 : checkRange15 33780 50 = true := by decide +kernel
private theorem chunk_010 : checkRange15 33830 50 = true := by decide +kernel
private theorem chunk_011 : checkRange15 33880 50 = true := by decide +kernel
private theorem chunk_012 : checkRange15 33930 50 = true := by decide +kernel
private theorem chunk_013 : checkRange15 33980 50 = true := by decide +kernel
private theorem chunk_014 : checkRange15 34030 50 = true := by decide +kernel
private theorem chunk_015 : checkRange15 34080 50 = true := by decide +kernel
private theorem chunk_016 : checkRange15 34130 50 = true := by decide +kernel
private theorem chunk_017 : checkRange15 34180 50 = true := by decide +kernel
private theorem chunk_018 : checkRange15 34230 50 = true := by decide +kernel
private theorem chunk_019 : checkRange15 34280 50 = true := by decide +kernel
private theorem chunk_020 : checkRange15 34330 50 = true := by decide +kernel
private theorem chunk_021 : checkRange15 34380 50 = true := by decide +kernel
private theorem chunk_022 : checkRange15 34430 50 = true := by decide +kernel
private theorem chunk_023 : checkRange15 34480 50 = true := by decide +kernel
private theorem chunk_024 : checkRange15 34530 50 = true := by decide +kernel
private theorem chunk_025 : checkRange15 34580 50 = true := by decide +kernel
private theorem chunk_026 : checkRange15 34630 50 = true := by decide +kernel
private theorem chunk_027 : checkRange15 34680 50 = true := by decide +kernel
private theorem chunk_028 : checkRange15 34730 50 = true := by decide +kernel
private theorem chunk_029 : checkRange15 34780 50 = true := by decide +kernel
private theorem chunk_030 : checkRange15 34830 50 = true := by decide +kernel
private theorem chunk_031 : checkRange15 34880 50 = true := by decide +kernel
private theorem chunk_032 : checkRange15 34930 50 = true := by decide +kernel
private theorem chunk_033 : checkRange15 34980 50 = true := by decide +kernel
private theorem chunk_034 : checkRange15 35030 50 = true := by decide +kernel
private theorem chunk_035 : checkRange15 35080 50 = true := by decide +kernel
private theorem chunk_036 : checkRange15 35130 50 = true := by decide +kernel
private theorem chunk_037 : checkRange15 35180 50 = true := by decide +kernel
private theorem chunk_038 : checkRange15 35230 50 = true := by decide +kernel
private theorem chunk_039 : checkRange15 35280 50 = true := by decide +kernel
private theorem chunk_040 : checkRange15 35330 50 = true := by decide +kernel
private theorem chunk_041 : checkRange15 35380 50 = true := by decide +kernel
private theorem chunk_042 : checkRange15 35430 50 = true := by decide +kernel
private theorem chunk_043 : checkRange15 35480 50 = true := by decide +kernel
private theorem chunk_044 : checkRange15 35530 50 = true := by decide +kernel
private theorem chunk_045 : checkRange15 35580 50 = true := by decide +kernel
private theorem chunk_046 : checkRange15 35630 50 = true := by decide +kernel
private theorem chunk_047 : checkRange15 35680 50 = true := by decide +kernel
private theorem chunk_048 : checkRange15 35730 50 = true := by decide +kernel
private theorem chunk_049 : checkRange15 35780 50 = true := by decide +kernel
private theorem chunk_050 : checkRange15 35830 50 = true := by decide +kernel
private theorem chunk_051 : checkRange15 35880 50 = true := by decide +kernel
private theorem chunk_052 : checkRange15 35930 50 = true := by decide +kernel
private theorem chunk_053 : checkRange15 35980 50 = true := by decide +kernel
private theorem chunk_054 : checkRange15 36030 50 = true := by decide +kernel
private theorem chunk_055 : checkRange15 36080 50 = true := by decide +kernel
private theorem chunk_056 : checkRange15 36130 50 = true := by decide +kernel
private theorem chunk_057 : checkRange15 36180 50 = true := by decide +kernel
private theorem chunk_058 : checkRange15 36230 50 = true := by decide +kernel
private theorem chunk_059 : checkRange15 36280 50 = true := by decide +kernel
private theorem chunk_060 : checkRange15 36330 50 = true := by decide +kernel
private theorem chunk_061 : checkRange15 36380 50 = true := by decide +kernel
private theorem chunk_062 : checkRange15 36430 50 = true := by decide +kernel
private theorem chunk_063 : checkRange15 36480 50 = true := by decide +kernel
private theorem chunk_064 : checkRange15 36530 50 = true := by decide +kernel
private theorem chunk_065 : checkRange15 36580 50 = true := by decide +kernel
private theorem chunk_066 : checkRange15 36630 50 = true := by decide +kernel
private theorem chunk_067 : checkRange15 36680 50 = true := by decide +kernel
private theorem chunk_068 : checkRange15 36730 50 = true := by decide +kernel
private theorem chunk_069 : checkRange15 36780 50 = true := by decide +kernel
private theorem chunk_070 : checkRange15 36830 50 = true := by decide +kernel
private theorem chunk_071 : checkRange15 36880 50 = true := by decide +kernel
private theorem chunk_072 : checkRange15 36930 50 = true := by decide +kernel
private theorem chunk_073 : checkRange15 36980 50 = true := by decide +kernel
private theorem chunk_074 : checkRange15 37030 50 = true := by decide +kernel
private theorem chunk_075 : checkRange15 37080 50 = true := by decide +kernel
private theorem chunk_076 : checkRange15 37130 50 = true := by decide +kernel
private theorem chunk_077 : checkRange15 37180 50 = true := by decide +kernel
private theorem chunk_078 : checkRange15 37230 50 = true := by decide +kernel
private theorem chunk_079 : checkRange15 37280 50 = true := by decide +kernel
private theorem chunk_080 : checkRange15 37330 50 = true := by decide +kernel
private theorem chunk_081 : checkRange15 37380 50 = true := by decide +kernel
private theorem chunk_082 : checkRange15 37430 50 = true := by decide +kernel
private theorem chunk_083 : checkRange15 37480 50 = true := by decide +kernel
private theorem chunk_084 : checkRange15 37530 50 = true := by decide +kernel
private theorem chunk_085 : checkRange15 37580 50 = true := by decide +kernel
private theorem chunk_086 : checkRange15 37630 50 = true := by decide +kernel
private theorem chunk_087 : checkRange15 37680 50 = true := by decide +kernel
private theorem chunk_088 : checkRange15 37730 50 = true := by decide +kernel
private theorem chunk_089 : checkRange15 37780 50 = true := by decide +kernel
private theorem chunk_090 : checkRange15 37830 50 = true := by decide +kernel
private theorem chunk_091 : checkRange15 37880 50 = true := by decide +kernel
private theorem chunk_092 : checkRange15 37930 50 = true := by decide +kernel
private theorem chunk_093 : checkRange15 37980 50 = true := by decide +kernel
private theorem chunk_094 : checkRange15 38030 50 = true := by decide +kernel
private theorem chunk_095 : checkRange15 38080 50 = true := by decide +kernel
private theorem chunk_096 : checkRange15 38130 50 = true := by decide +kernel
private theorem chunk_097 : checkRange15 38180 50 = true := by decide +kernel
private theorem chunk_098 : checkRange15 38230 50 = true := by decide +kernel
private theorem chunk_099 : checkRange15 38280 50 = true := by decide +kernel
private theorem chunk_100 : checkRange15 38330 50 = true := by decide +kernel
private theorem chunk_101 : checkRange15 38380 50 = true := by decide +kernel
private theorem chunk_102 : checkRange15 38430 50 = true := by decide +kernel
private theorem chunk_103 : checkRange15 38480 50 = true := by decide +kernel
private theorem chunk_104 : checkRange15 38530 50 = true := by decide +kernel
private theorem chunk_105 : checkRange15 38580 50 = true := by decide +kernel
private theorem chunk_106 : checkRange15 38630 50 = true := by decide +kernel
private theorem chunk_107 : checkRange15 38680 50 = true := by decide +kernel
private theorem chunk_108 : checkRange15 38730 50 = true := by decide +kernel
private theorem chunk_109 : checkRange15 38780 50 = true := by decide +kernel
private theorem chunk_110 : checkRange15 38830 50 = true := by decide +kernel
private theorem chunk_111 : checkRange15 38880 50 = true := by decide +kernel
private theorem chunk_112 : checkRange15 38930 50 = true := by decide +kernel
private theorem chunk_113 : checkRange15 38980 50 = true := by decide +kernel
private theorem chunk_114 : checkRange15 39030 50 = true := by decide +kernel
private theorem chunk_115 : checkRange15 39080 50 = true := by decide +kernel
private theorem chunk_116 : checkRange15 39130 50 = true := by decide +kernel
private theorem chunk_117 : checkRange15 39180 50 = true := by decide +kernel
private theorem chunk_118 : checkRange15 39230 50 = true := by decide +kernel
private theorem chunk_119 : checkRange15 39280 50 = true := by decide +kernel
private theorem chunk_120 : checkRange15 39330 50 = true := by decide +kernel
private theorem chunk_121 : checkRange15 39380 50 = true := by decide +kernel
private theorem chunk_122 : checkRange15 39430 50 = true := by decide +kernel
private theorem chunk_123 : checkRange15 39480 50 = true := by decide +kernel
private theorem chunk_124 : checkRange15 39530 50 = true := by decide +kernel
private theorem chunk_125 : checkRange15 39580 50 = true := by decide +kernel
private theorem chunk_126 : checkRange15 39630 50 = true := by decide +kernel
private theorem chunk_127 : checkRange15 39680 50 = true := by decide +kernel
private theorem chunk_128 : checkRange15 39730 50 = true := by decide +kernel
private theorem chunk_129 : checkRange15 39780 50 = true := by decide +kernel
private theorem chunk_130 : checkRange15 39830 50 = true := by decide +kernel
private theorem chunk_131 : checkRange15 39880 50 = true := by decide +kernel
private theorem chunk_132 : checkRange15 39930 50 = true := by decide +kernel
private theorem chunk_133 : checkRange15 39980 50 = true := by decide +kernel
private theorem chunk_134 : checkRange15 40030 50 = true := by decide +kernel
private theorem chunk_135 : checkRange15 40080 50 = true := by decide +kernel
private theorem chunk_136 : checkRange15 40130 50 = true := by decide +kernel
private theorem chunk_137 : checkRange15 40180 50 = true := by decide +kernel
private theorem chunk_138 : checkRange15 40230 50 = true := by decide +kernel
private theorem chunk_139 : checkRange15 40280 50 = true := by decide +kernel
private theorem chunk_140 : checkRange15 40330 50 = true := by decide +kernel
private theorem chunk_141 : checkRange15 40380 50 = true := by decide +kernel
private theorem chunk_142 : checkRange15 40430 50 = true := by decide +kernel
private theorem chunk_143 : checkRange15 40480 50 = true := by decide +kernel
private theorem chunk_144 : checkRange15 40530 50 = true := by decide +kernel
private theorem chunk_145 : checkRange15 40580 50 = true := by decide +kernel
private theorem chunk_146 : checkRange15 40630 50 = true := by decide +kernel
private theorem chunk_147 : checkRange15 40680 50 = true := by decide +kernel
private theorem chunk_148 : checkRange15 40730 50 = true := by decide +kernel
private theorem chunk_149 : checkRange15 40780 50 = true := by decide +kernel
private theorem chunk_150 : checkRange15 40830 50 = true := by decide +kernel
private theorem chunk_151 : checkRange15 40880 50 = true := by decide +kernel
private theorem chunk_152 : checkRange15 40930 50 = true := by decide +kernel
private theorem chunk_153 : checkRange15 40980 50 = true := by decide +kernel
private theorem chunk_154 : checkRange15 41030 50 = true := by decide +kernel
private theorem chunk_155 : checkRange15 41080 50 = true := by decide +kernel
private theorem chunk_156 : checkRange15 41130 50 = true := by decide +kernel
private theorem chunk_157 : checkRange15 41180 50 = true := by decide +kernel
private theorem chunk_158 : checkRange15 41230 50 = true := by decide +kernel
private theorem chunk_159 : checkRange15 41280 50 = true := by decide +kernel
private theorem chunk_160 : checkRange15 41330 50 = true := by decide +kernel
private theorem chunk_161 : checkRange15 41380 50 = true := by decide +kernel
private theorem chunk_162 : checkRange15 41430 50 = true := by decide +kernel
private theorem chunk_163 : checkRange15 41480 50 = true := by decide +kernel
private theorem chunk_164 : checkRange15 41530 50 = true := by decide +kernel
private theorem chunk_165 : checkRange15 41580 50 = true := by decide +kernel
private theorem chunk_166 : checkRange15 41630 50 = true := by decide +kernel
private theorem chunk_167 : checkRange15 41680 50 = true := by decide +kernel
private theorem chunk_168 : checkRange15 41730 50 = true := by decide +kernel
private theorem chunk_169 : checkRange15 41780 50 = true := by decide +kernel
private theorem chunk_170 : checkRange15 41830 50 = true := by decide +kernel
private theorem chunk_171 : checkRange15 41880 50 = true := by decide +kernel
private theorem chunk_172 : checkRange15 41930 50 = true := by decide +kernel
private theorem chunk_173 : checkRange15 41980 50 = true := by decide +kernel
private theorem chunk_174 : checkRange15 42030 50 = true := by decide +kernel
private theorem chunk_175 : checkRange15 42080 50 = true := by decide +kernel
private theorem chunk_176 : checkRange15 42130 50 = true := by decide +kernel
private theorem chunk_177 : checkRange15 42180 50 = true := by decide +kernel
private theorem chunk_178 : checkRange15 42230 50 = true := by decide +kernel
private theorem chunk_179 : checkRange15 42280 50 = true := by decide +kernel
private theorem chunk_180 : checkRange15 42330 50 = true := by decide +kernel
private theorem chunk_181 : checkRange15 42380 50 = true := by decide +kernel
private theorem chunk_182 : checkRange15 42430 50 = true := by decide +kernel
private theorem chunk_183 : checkRange15 42480 50 = true := by decide +kernel
private theorem chunk_184 : checkRange15 42530 50 = true := by decide +kernel
private theorem chunk_185 : checkRange15 42580 50 = true := by decide +kernel
private theorem chunk_186 : checkRange15 42630 50 = true := by decide +kernel
private theorem chunk_187 : checkRange15 42680 50 = true := by decide +kernel
private theorem chunk_188 : checkRange15 42730 50 = true := by decide +kernel
private theorem chunk_189 : checkRange15 42780 50 = true := by decide +kernel
private theorem chunk_190 : checkRange15 42830 50 = true := by decide +kernel
private theorem chunk_191 : checkRange15 42880 50 = true := by decide +kernel
private theorem chunk_192 : checkRange15 42930 50 = true := by decide +kernel
private theorem chunk_193 : checkRange15 42980 50 = true := by decide +kernel
private theorem chunk_194 : checkRange15 43030 50 = true := by decide +kernel
private theorem chunk_195 : checkRange15 43080 50 = true := by decide +kernel
private theorem chunk_196 : checkRange15 43130 50 = true := by decide +kernel
private theorem chunk_197 : checkRange15 43180 50 = true := by decide +kernel
private theorem chunk_198 : checkRange15 43230 50 = true := by decide +kernel
private theorem chunk_199 : checkRange15 43280 50 = true := by decide +kernel
private theorem chunk_200 : checkRange15 43330 50 = true := by decide +kernel
private theorem chunk_201 : checkRange15 43380 50 = true := by decide +kernel
private theorem chunk_202 : checkRange15 43430 50 = true := by decide +kernel
private theorem chunk_203 : checkRange15 43480 50 = true := by decide +kernel
private theorem chunk_204 : checkRange15 43530 50 = true := by decide +kernel
private theorem chunk_205 : checkRange15 43580 50 = true := by decide +kernel
private theorem chunk_206 : checkRange15 43630 50 = true := by decide +kernel
private theorem chunk_207 : checkRange15 43680 50 = true := by decide +kernel
private theorem chunk_208 : checkRange15 43730 50 = true := by decide +kernel
private theorem chunk_209 : checkRange15 43780 50 = true := by decide +kernel
private theorem chunk_210 : checkRange15 43830 50 = true := by decide +kernel
private theorem chunk_211 : checkRange15 43880 50 = true := by decide +kernel
private theorem chunk_212 : checkRange15 43930 50 = true := by decide +kernel
private theorem chunk_213 : checkRange15 43980 50 = true := by decide +kernel
private theorem chunk_214 : checkRange15 44030 50 = true := by decide +kernel
private theorem chunk_215 : checkRange15 44080 50 = true := by decide +kernel
private theorem chunk_216 : checkRange15 44130 50 = true := by decide +kernel
private theorem chunk_217 : checkRange15 44180 50 = true := by decide +kernel
private theorem chunk_218 : checkRange15 44230 50 = true := by decide +kernel
private theorem chunk_219 : checkRange15 44280 50 = true := by decide +kernel
private theorem chunk_220 : checkRange15 44330 50 = true := by decide +kernel
private theorem chunk_221 : checkRange15 44380 50 = true := by decide +kernel
private theorem chunk_222 : checkRange15 44430 50 = true := by decide +kernel
private theorem chunk_223 : checkRange15 44480 50 = true := by decide +kernel
private theorem chunk_224 : checkRange15 44530 50 = true := by decide +kernel
private theorem chunk_225 : checkRange15 44580 50 = true := by decide +kernel
private theorem chunk_226 : checkRange15 44630 50 = true := by decide +kernel
private theorem chunk_227 : checkRange15 44680 50 = true := by decide +kernel
private theorem chunk_228 : checkRange15 44730 50 = true := by decide +kernel
private theorem chunk_229 : checkRange15 44780 50 = true := by decide +kernel
private theorem chunk_230 : checkRange15 44830 50 = true := by decide +kernel
private theorem chunk_231 : checkRange15 44880 50 = true := by decide +kernel
private theorem chunk_232 : checkRange15 44930 50 = true := by decide +kernel
private theorem chunk_233 : checkRange15 44980 50 = true := by decide +kernel
private theorem chunk_234 : checkRange15 45030 50 = true := by decide +kernel
private theorem chunk_235 : checkRange15 45080 50 = true := by decide +kernel
private theorem chunk_236 : checkRange15 45130 50 = true := by decide +kernel
private theorem chunk_237 : checkRange15 45180 50 = true := by decide +kernel
private theorem chunk_238 : checkRange15 45230 50 = true := by decide +kernel
private theorem chunk_239 : checkRange15 45280 50 = true := by decide +kernel
private theorem chunk_240 : checkRange15 45330 50 = true := by decide +kernel
private theorem chunk_241 : checkRange15 45380 50 = true := by decide +kernel
private theorem chunk_242 : checkRange15 45430 50 = true := by decide +kernel
private theorem chunk_243 : checkRange15 45480 50 = true := by decide +kernel
private theorem chunk_244 : checkRange15 45530 50 = true := by decide +kernel
private theorem chunk_245 : checkRange15 45580 50 = true := by decide +kernel
private theorem chunk_246 : checkRange15 45630 50 = true := by decide +kernel
private theorem chunk_247 : checkRange15 45680 50 = true := by decide +kernel
private theorem chunk_248 : checkRange15 45730 50 = true := by decide +kernel
private theorem chunk_249 : checkRange15 45780 50 = true := by decide +kernel
private theorem chunk_250 : checkRange15 45830 50 = true := by decide +kernel
private theorem chunk_251 : checkRange15 45880 50 = true := by decide +kernel
private theorem chunk_252 : checkRange15 45930 50 = true := by decide +kernel
private theorem chunk_253 : checkRange15 45980 50 = true := by decide +kernel
private theorem chunk_254 : checkRange15 46030 50 = true := by decide +kernel
private theorem chunk_255 : checkRange15 46080 50 = true := by decide +kernel
private theorem chunk_256 : checkRange15 46130 50 = true := by decide +kernel
private theorem chunk_257 : checkRange15 46180 50 = true := by decide +kernel
private theorem chunk_258 : checkRange15 46230 50 = true := by decide +kernel
private theorem chunk_259 : checkRange15 46280 50 = true := by decide +kernel
private theorem chunk_260 : checkRange15 46330 50 = true := by decide +kernel
private theorem chunk_261 : checkRange15 46380 50 = true := by decide +kernel
private theorem chunk_262 : checkRange15 46430 50 = true := by decide +kernel
private theorem chunk_263 : checkRange15 46480 50 = true := by decide +kernel
private theorem chunk_264 : checkRange15 46530 50 = true := by decide +kernel
private theorem chunk_265 : checkRange15 46580 50 = true := by decide +kernel
private theorem chunk_266 : checkRange15 46630 50 = true := by decide +kernel
private theorem chunk_267 : checkRange15 46680 50 = true := by decide +kernel
private theorem chunk_268 : checkRange15 46730 50 = true := by decide +kernel
private theorem chunk_269 : checkRange15 46780 50 = true := by decide +kernel
private theorem chunk_270 : checkRange15 46830 50 = true := by decide +kernel
private theorem chunk_271 : checkRange15 46880 50 = true := by decide +kernel
private theorem chunk_272 : checkRange15 46930 50 = true := by decide +kernel
private theorem chunk_273 : checkRange15 46980 50 = true := by decide +kernel
private theorem chunk_274 : checkRange15 47030 50 = true := by decide +kernel
private theorem chunk_275 : checkRange15 47080 50 = true := by decide +kernel
private theorem chunk_276 : checkRange15 47130 50 = true := by decide +kernel
private theorem chunk_277 : checkRange15 47180 50 = true := by decide +kernel
private theorem chunk_278 : checkRange15 47230 50 = true := by decide +kernel
private theorem chunk_279 : checkRange15 47280 50 = true := by decide +kernel
private theorem chunk_280 : checkRange15 47330 50 = true := by decide +kernel
private theorem chunk_281 : checkRange15 47380 50 = true := by decide +kernel
private theorem chunk_282 : checkRange15 47430 50 = true := by decide +kernel
private theorem chunk_283 : checkRange15 47480 50 = true := by decide +kernel
private theorem chunk_284 : checkRange15 47530 50 = true := by decide +kernel
private theorem chunk_285 : checkRange15 47580 50 = true := by decide +kernel
private theorem chunk_286 : checkRange15 47630 50 = true := by decide +kernel
private theorem chunk_287 : checkRange15 47680 50 = true := by decide +kernel
private theorem chunk_288 : checkRange15 47730 50 = true := by decide +kernel
private theorem chunk_289 : checkRange15 47780 50 = true := by decide +kernel
private theorem chunk_290 : checkRange15 47830 50 = true := by decide +kernel
private theorem chunk_291 : checkRange15 47880 50 = true := by decide +kernel
private theorem chunk_292 : checkRange15 47930 50 = true := by decide +kernel
private theorem chunk_293 : checkRange15 47980 50 = true := by decide +kernel
private theorem chunk_294 : checkRange15 48030 50 = true := by decide +kernel
private theorem chunk_295 : checkRange15 48080 50 = true := by decide +kernel
private theorem chunk_296 : checkRange15 48130 50 = true := by decide +kernel
private theorem chunk_297 : checkRange15 48180 50 = true := by decide +kernel
private theorem chunk_298 : checkRange15 48230 50 = true := by decide +kernel
private theorem chunk_299 : checkRange15 48280 50 = true := by decide +kernel
private theorem chunk_300 : checkRange15 48330 50 = true := by decide +kernel
private theorem chunk_301 : checkRange15 48380 50 = true := by decide +kernel
private theorem chunk_302 : checkRange15 48430 50 = true := by decide +kernel
private theorem chunk_303 : checkRange15 48480 50 = true := by decide +kernel
private theorem chunk_304 : checkRange15 48530 50 = true := by decide +kernel
private theorem chunk_305 : checkRange15 48580 50 = true := by decide +kernel
private theorem chunk_306 : checkRange15 48630 50 = true := by decide +kernel
private theorem chunk_307 : checkRange15 48680 50 = true := by decide +kernel
private theorem chunk_308 : checkRange15 48730 50 = true := by decide +kernel
private theorem chunk_309 : checkRange15 48780 50 = true := by decide +kernel
private theorem chunk_310 : checkRange15 48830 50 = true := by decide +kernel
private theorem chunk_311 : checkRange15 48880 50 = true := by decide +kernel
private theorem chunk_312 : checkRange15 48930 50 = true := by decide +kernel
private theorem chunk_313 : checkRange15 48980 50 = true := by decide +kernel
private theorem chunk_314 : checkRange15 49030 50 = true := by decide +kernel
private theorem chunk_315 : checkRange15 49080 50 = true := by decide +kernel
private theorem chunk_316 : checkRange15 49130 50 = true := by decide +kernel
private theorem chunk_317 : checkRange15 49180 50 = true := by decide +kernel
private theorem chunk_318 : checkRange15 49230 50 = true := by decide +kernel
private theorem chunk_319 : checkRange15 49280 50 = true := by decide +kernel
private theorem chunk_320 : checkRange15 49330 50 = true := by decide +kernel
private theorem chunk_321 : checkRange15 49380 50 = true := by decide +kernel
private theorem chunk_322 : checkRange15 49430 50 = true := by decide +kernel
private theorem chunk_323 : checkRange15 49480 50 = true := by decide +kernel
private theorem chunk_324 : checkRange15 49530 50 = true := by decide +kernel
private theorem chunk_325 : checkRange15 49580 50 = true := by decide +kernel
private theorem chunk_326 : checkRange15 49630 50 = true := by decide +kernel
private theorem chunk_327 : checkRange15 49680 50 = true := by decide +kernel
private theorem chunk_328 : checkRange15 49730 50 = true := by decide +kernel
private theorem chunk_329 : checkRange15 49780 50 = true := by decide +kernel
private theorem chunk_330 : checkRange15 49830 50 = true := by decide +kernel
private theorem chunk_331 : checkRange15 49880 50 = true := by decide +kernel
private theorem chunk_332 : checkRange15 49930 50 = true := by decide +kernel
private theorem chunk_333 : checkRange15 49980 50 = true := by decide +kernel

private theorem group_00 (t : ℕ) (hlo : 33330 ≤ t) (hhi : t < 33830) : checkBlock15 t = true := by
  if h : t < 33380 then exact checkRange15_sound 33330 50 chunk_000 t hlo h
  else if h : t < 33430 then exact checkRange15_sound 33380 50 chunk_001 t (by omega) h
  else if h : t < 33480 then exact checkRange15_sound 33430 50 chunk_002 t (by omega) h
  else if h : t < 33530 then exact checkRange15_sound 33480 50 chunk_003 t (by omega) h
  else if h : t < 33580 then exact checkRange15_sound 33530 50 chunk_004 t (by omega) h
  else if h : t < 33630 then exact checkRange15_sound 33580 50 chunk_005 t (by omega) h
  else if h : t < 33680 then exact checkRange15_sound 33630 50 chunk_006 t (by omega) h
  else if h : t < 33730 then exact checkRange15_sound 33680 50 chunk_007 t (by omega) h
  else if h : t < 33780 then exact checkRange15_sound 33730 50 chunk_008 t (by omega) h
  else exact checkRange15_sound 33780 50 chunk_009 t (by omega) hhi
private theorem group_01 (t : ℕ) (hlo : 33830 ≤ t) (hhi : t < 34330) : checkBlock15 t = true := by
  if h : t < 33880 then exact checkRange15_sound 33830 50 chunk_010 t hlo h
  else if h : t < 33930 then exact checkRange15_sound 33880 50 chunk_011 t (by omega) h
  else if h : t < 33980 then exact checkRange15_sound 33930 50 chunk_012 t (by omega) h
  else if h : t < 34030 then exact checkRange15_sound 33980 50 chunk_013 t (by omega) h
  else if h : t < 34080 then exact checkRange15_sound 34030 50 chunk_014 t (by omega) h
  else if h : t < 34130 then exact checkRange15_sound 34080 50 chunk_015 t (by omega) h
  else if h : t < 34180 then exact checkRange15_sound 34130 50 chunk_016 t (by omega) h
  else if h : t < 34230 then exact checkRange15_sound 34180 50 chunk_017 t (by omega) h
  else if h : t < 34280 then exact checkRange15_sound 34230 50 chunk_018 t (by omega) h
  else exact checkRange15_sound 34280 50 chunk_019 t (by omega) hhi
private theorem group_02 (t : ℕ) (hlo : 34330 ≤ t) (hhi : t < 34830) : checkBlock15 t = true := by
  if h : t < 34380 then exact checkRange15_sound 34330 50 chunk_020 t hlo h
  else if h : t < 34430 then exact checkRange15_sound 34380 50 chunk_021 t (by omega) h
  else if h : t < 34480 then exact checkRange15_sound 34430 50 chunk_022 t (by omega) h
  else if h : t < 34530 then exact checkRange15_sound 34480 50 chunk_023 t (by omega) h
  else if h : t < 34580 then exact checkRange15_sound 34530 50 chunk_024 t (by omega) h
  else if h : t < 34630 then exact checkRange15_sound 34580 50 chunk_025 t (by omega) h
  else if h : t < 34680 then exact checkRange15_sound 34630 50 chunk_026 t (by omega) h
  else if h : t < 34730 then exact checkRange15_sound 34680 50 chunk_027 t (by omega) h
  else if h : t < 34780 then exact checkRange15_sound 34730 50 chunk_028 t (by omega) h
  else exact checkRange15_sound 34780 50 chunk_029 t (by omega) hhi
private theorem group_03 (t : ℕ) (hlo : 34830 ≤ t) (hhi : t < 35330) : checkBlock15 t = true := by
  if h : t < 34880 then exact checkRange15_sound 34830 50 chunk_030 t hlo h
  else if h : t < 34930 then exact checkRange15_sound 34880 50 chunk_031 t (by omega) h
  else if h : t < 34980 then exact checkRange15_sound 34930 50 chunk_032 t (by omega) h
  else if h : t < 35030 then exact checkRange15_sound 34980 50 chunk_033 t (by omega) h
  else if h : t < 35080 then exact checkRange15_sound 35030 50 chunk_034 t (by omega) h
  else if h : t < 35130 then exact checkRange15_sound 35080 50 chunk_035 t (by omega) h
  else if h : t < 35180 then exact checkRange15_sound 35130 50 chunk_036 t (by omega) h
  else if h : t < 35230 then exact checkRange15_sound 35180 50 chunk_037 t (by omega) h
  else if h : t < 35280 then exact checkRange15_sound 35230 50 chunk_038 t (by omega) h
  else exact checkRange15_sound 35280 50 chunk_039 t (by omega) hhi
private theorem group_04 (t : ℕ) (hlo : 35330 ≤ t) (hhi : t < 35830) : checkBlock15 t = true := by
  if h : t < 35380 then exact checkRange15_sound 35330 50 chunk_040 t hlo h
  else if h : t < 35430 then exact checkRange15_sound 35380 50 chunk_041 t (by omega) h
  else if h : t < 35480 then exact checkRange15_sound 35430 50 chunk_042 t (by omega) h
  else if h : t < 35530 then exact checkRange15_sound 35480 50 chunk_043 t (by omega) h
  else if h : t < 35580 then exact checkRange15_sound 35530 50 chunk_044 t (by omega) h
  else if h : t < 35630 then exact checkRange15_sound 35580 50 chunk_045 t (by omega) h
  else if h : t < 35680 then exact checkRange15_sound 35630 50 chunk_046 t (by omega) h
  else if h : t < 35730 then exact checkRange15_sound 35680 50 chunk_047 t (by omega) h
  else if h : t < 35780 then exact checkRange15_sound 35730 50 chunk_048 t (by omega) h
  else exact checkRange15_sound 35780 50 chunk_049 t (by omega) hhi
private theorem group_05 (t : ℕ) (hlo : 35830 ≤ t) (hhi : t < 36330) : checkBlock15 t = true := by
  if h : t < 35880 then exact checkRange15_sound 35830 50 chunk_050 t hlo h
  else if h : t < 35930 then exact checkRange15_sound 35880 50 chunk_051 t (by omega) h
  else if h : t < 35980 then exact checkRange15_sound 35930 50 chunk_052 t (by omega) h
  else if h : t < 36030 then exact checkRange15_sound 35980 50 chunk_053 t (by omega) h
  else if h : t < 36080 then exact checkRange15_sound 36030 50 chunk_054 t (by omega) h
  else if h : t < 36130 then exact checkRange15_sound 36080 50 chunk_055 t (by omega) h
  else if h : t < 36180 then exact checkRange15_sound 36130 50 chunk_056 t (by omega) h
  else if h : t < 36230 then exact checkRange15_sound 36180 50 chunk_057 t (by omega) h
  else if h : t < 36280 then exact checkRange15_sound 36230 50 chunk_058 t (by omega) h
  else exact checkRange15_sound 36280 50 chunk_059 t (by omega) hhi
private theorem group_06 (t : ℕ) (hlo : 36330 ≤ t) (hhi : t < 36830) : checkBlock15 t = true := by
  if h : t < 36380 then exact checkRange15_sound 36330 50 chunk_060 t hlo h
  else if h : t < 36430 then exact checkRange15_sound 36380 50 chunk_061 t (by omega) h
  else if h : t < 36480 then exact checkRange15_sound 36430 50 chunk_062 t (by omega) h
  else if h : t < 36530 then exact checkRange15_sound 36480 50 chunk_063 t (by omega) h
  else if h : t < 36580 then exact checkRange15_sound 36530 50 chunk_064 t (by omega) h
  else if h : t < 36630 then exact checkRange15_sound 36580 50 chunk_065 t (by omega) h
  else if h : t < 36680 then exact checkRange15_sound 36630 50 chunk_066 t (by omega) h
  else if h : t < 36730 then exact checkRange15_sound 36680 50 chunk_067 t (by omega) h
  else if h : t < 36780 then exact checkRange15_sound 36730 50 chunk_068 t (by omega) h
  else exact checkRange15_sound 36780 50 chunk_069 t (by omega) hhi
private theorem group_07 (t : ℕ) (hlo : 36830 ≤ t) (hhi : t < 37330) : checkBlock15 t = true := by
  if h : t < 36880 then exact checkRange15_sound 36830 50 chunk_070 t hlo h
  else if h : t < 36930 then exact checkRange15_sound 36880 50 chunk_071 t (by omega) h
  else if h : t < 36980 then exact checkRange15_sound 36930 50 chunk_072 t (by omega) h
  else if h : t < 37030 then exact checkRange15_sound 36980 50 chunk_073 t (by omega) h
  else if h : t < 37080 then exact checkRange15_sound 37030 50 chunk_074 t (by omega) h
  else if h : t < 37130 then exact checkRange15_sound 37080 50 chunk_075 t (by omega) h
  else if h : t < 37180 then exact checkRange15_sound 37130 50 chunk_076 t (by omega) h
  else if h : t < 37230 then exact checkRange15_sound 37180 50 chunk_077 t (by omega) h
  else if h : t < 37280 then exact checkRange15_sound 37230 50 chunk_078 t (by omega) h
  else exact checkRange15_sound 37280 50 chunk_079 t (by omega) hhi
private theorem group_08 (t : ℕ) (hlo : 37330 ≤ t) (hhi : t < 37830) : checkBlock15 t = true := by
  if h : t < 37380 then exact checkRange15_sound 37330 50 chunk_080 t hlo h
  else if h : t < 37430 then exact checkRange15_sound 37380 50 chunk_081 t (by omega) h
  else if h : t < 37480 then exact checkRange15_sound 37430 50 chunk_082 t (by omega) h
  else if h : t < 37530 then exact checkRange15_sound 37480 50 chunk_083 t (by omega) h
  else if h : t < 37580 then exact checkRange15_sound 37530 50 chunk_084 t (by omega) h
  else if h : t < 37630 then exact checkRange15_sound 37580 50 chunk_085 t (by omega) h
  else if h : t < 37680 then exact checkRange15_sound 37630 50 chunk_086 t (by omega) h
  else if h : t < 37730 then exact checkRange15_sound 37680 50 chunk_087 t (by omega) h
  else if h : t < 37780 then exact checkRange15_sound 37730 50 chunk_088 t (by omega) h
  else exact checkRange15_sound 37780 50 chunk_089 t (by omega) hhi
private theorem group_09 (t : ℕ) (hlo : 37830 ≤ t) (hhi : t < 38330) : checkBlock15 t = true := by
  if h : t < 37880 then exact checkRange15_sound 37830 50 chunk_090 t hlo h
  else if h : t < 37930 then exact checkRange15_sound 37880 50 chunk_091 t (by omega) h
  else if h : t < 37980 then exact checkRange15_sound 37930 50 chunk_092 t (by omega) h
  else if h : t < 38030 then exact checkRange15_sound 37980 50 chunk_093 t (by omega) h
  else if h : t < 38080 then exact checkRange15_sound 38030 50 chunk_094 t (by omega) h
  else if h : t < 38130 then exact checkRange15_sound 38080 50 chunk_095 t (by omega) h
  else if h : t < 38180 then exact checkRange15_sound 38130 50 chunk_096 t (by omega) h
  else if h : t < 38230 then exact checkRange15_sound 38180 50 chunk_097 t (by omega) h
  else if h : t < 38280 then exact checkRange15_sound 38230 50 chunk_098 t (by omega) h
  else exact checkRange15_sound 38280 50 chunk_099 t (by omega) hhi
private theorem group_10 (t : ℕ) (hlo : 38330 ≤ t) (hhi : t < 38830) : checkBlock15 t = true := by
  if h : t < 38380 then exact checkRange15_sound 38330 50 chunk_100 t hlo h
  else if h : t < 38430 then exact checkRange15_sound 38380 50 chunk_101 t (by omega) h
  else if h : t < 38480 then exact checkRange15_sound 38430 50 chunk_102 t (by omega) h
  else if h : t < 38530 then exact checkRange15_sound 38480 50 chunk_103 t (by omega) h
  else if h : t < 38580 then exact checkRange15_sound 38530 50 chunk_104 t (by omega) h
  else if h : t < 38630 then exact checkRange15_sound 38580 50 chunk_105 t (by omega) h
  else if h : t < 38680 then exact checkRange15_sound 38630 50 chunk_106 t (by omega) h
  else if h : t < 38730 then exact checkRange15_sound 38680 50 chunk_107 t (by omega) h
  else if h : t < 38780 then exact checkRange15_sound 38730 50 chunk_108 t (by omega) h
  else exact checkRange15_sound 38780 50 chunk_109 t (by omega) hhi
private theorem group_11 (t : ℕ) (hlo : 38830 ≤ t) (hhi : t < 39330) : checkBlock15 t = true := by
  if h : t < 38880 then exact checkRange15_sound 38830 50 chunk_110 t hlo h
  else if h : t < 38930 then exact checkRange15_sound 38880 50 chunk_111 t (by omega) h
  else if h : t < 38980 then exact checkRange15_sound 38930 50 chunk_112 t (by omega) h
  else if h : t < 39030 then exact checkRange15_sound 38980 50 chunk_113 t (by omega) h
  else if h : t < 39080 then exact checkRange15_sound 39030 50 chunk_114 t (by omega) h
  else if h : t < 39130 then exact checkRange15_sound 39080 50 chunk_115 t (by omega) h
  else if h : t < 39180 then exact checkRange15_sound 39130 50 chunk_116 t (by omega) h
  else if h : t < 39230 then exact checkRange15_sound 39180 50 chunk_117 t (by omega) h
  else if h : t < 39280 then exact checkRange15_sound 39230 50 chunk_118 t (by omega) h
  else exact checkRange15_sound 39280 50 chunk_119 t (by omega) hhi
private theorem group_12 (t : ℕ) (hlo : 39330 ≤ t) (hhi : t < 39830) : checkBlock15 t = true := by
  if h : t < 39380 then exact checkRange15_sound 39330 50 chunk_120 t hlo h
  else if h : t < 39430 then exact checkRange15_sound 39380 50 chunk_121 t (by omega) h
  else if h : t < 39480 then exact checkRange15_sound 39430 50 chunk_122 t (by omega) h
  else if h : t < 39530 then exact checkRange15_sound 39480 50 chunk_123 t (by omega) h
  else if h : t < 39580 then exact checkRange15_sound 39530 50 chunk_124 t (by omega) h
  else if h : t < 39630 then exact checkRange15_sound 39580 50 chunk_125 t (by omega) h
  else if h : t < 39680 then exact checkRange15_sound 39630 50 chunk_126 t (by omega) h
  else if h : t < 39730 then exact checkRange15_sound 39680 50 chunk_127 t (by omega) h
  else if h : t < 39780 then exact checkRange15_sound 39730 50 chunk_128 t (by omega) h
  else exact checkRange15_sound 39780 50 chunk_129 t (by omega) hhi
private theorem group_13 (t : ℕ) (hlo : 39830 ≤ t) (hhi : t < 40330) : checkBlock15 t = true := by
  if h : t < 39880 then exact checkRange15_sound 39830 50 chunk_130 t hlo h
  else if h : t < 39930 then exact checkRange15_sound 39880 50 chunk_131 t (by omega) h
  else if h : t < 39980 then exact checkRange15_sound 39930 50 chunk_132 t (by omega) h
  else if h : t < 40030 then exact checkRange15_sound 39980 50 chunk_133 t (by omega) h
  else if h : t < 40080 then exact checkRange15_sound 40030 50 chunk_134 t (by omega) h
  else if h : t < 40130 then exact checkRange15_sound 40080 50 chunk_135 t (by omega) h
  else if h : t < 40180 then exact checkRange15_sound 40130 50 chunk_136 t (by omega) h
  else if h : t < 40230 then exact checkRange15_sound 40180 50 chunk_137 t (by omega) h
  else if h : t < 40280 then exact checkRange15_sound 40230 50 chunk_138 t (by omega) h
  else exact checkRange15_sound 40280 50 chunk_139 t (by omega) hhi
private theorem group_14 (t : ℕ) (hlo : 40330 ≤ t) (hhi : t < 40830) : checkBlock15 t = true := by
  if h : t < 40380 then exact checkRange15_sound 40330 50 chunk_140 t hlo h
  else if h : t < 40430 then exact checkRange15_sound 40380 50 chunk_141 t (by omega) h
  else if h : t < 40480 then exact checkRange15_sound 40430 50 chunk_142 t (by omega) h
  else if h : t < 40530 then exact checkRange15_sound 40480 50 chunk_143 t (by omega) h
  else if h : t < 40580 then exact checkRange15_sound 40530 50 chunk_144 t (by omega) h
  else if h : t < 40630 then exact checkRange15_sound 40580 50 chunk_145 t (by omega) h
  else if h : t < 40680 then exact checkRange15_sound 40630 50 chunk_146 t (by omega) h
  else if h : t < 40730 then exact checkRange15_sound 40680 50 chunk_147 t (by omega) h
  else if h : t < 40780 then exact checkRange15_sound 40730 50 chunk_148 t (by omega) h
  else exact checkRange15_sound 40780 50 chunk_149 t (by omega) hhi
private theorem group_15 (t : ℕ) (hlo : 40830 ≤ t) (hhi : t < 41330) : checkBlock15 t = true := by
  if h : t < 40880 then exact checkRange15_sound 40830 50 chunk_150 t hlo h
  else if h : t < 40930 then exact checkRange15_sound 40880 50 chunk_151 t (by omega) h
  else if h : t < 40980 then exact checkRange15_sound 40930 50 chunk_152 t (by omega) h
  else if h : t < 41030 then exact checkRange15_sound 40980 50 chunk_153 t (by omega) h
  else if h : t < 41080 then exact checkRange15_sound 41030 50 chunk_154 t (by omega) h
  else if h : t < 41130 then exact checkRange15_sound 41080 50 chunk_155 t (by omega) h
  else if h : t < 41180 then exact checkRange15_sound 41130 50 chunk_156 t (by omega) h
  else if h : t < 41230 then exact checkRange15_sound 41180 50 chunk_157 t (by omega) h
  else if h : t < 41280 then exact checkRange15_sound 41230 50 chunk_158 t (by omega) h
  else exact checkRange15_sound 41280 50 chunk_159 t (by omega) hhi
private theorem group_16 (t : ℕ) (hlo : 41330 ≤ t) (hhi : t < 41830) : checkBlock15 t = true := by
  if h : t < 41380 then exact checkRange15_sound 41330 50 chunk_160 t hlo h
  else if h : t < 41430 then exact checkRange15_sound 41380 50 chunk_161 t (by omega) h
  else if h : t < 41480 then exact checkRange15_sound 41430 50 chunk_162 t (by omega) h
  else if h : t < 41530 then exact checkRange15_sound 41480 50 chunk_163 t (by omega) h
  else if h : t < 41580 then exact checkRange15_sound 41530 50 chunk_164 t (by omega) h
  else if h : t < 41630 then exact checkRange15_sound 41580 50 chunk_165 t (by omega) h
  else if h : t < 41680 then exact checkRange15_sound 41630 50 chunk_166 t (by omega) h
  else if h : t < 41730 then exact checkRange15_sound 41680 50 chunk_167 t (by omega) h
  else if h : t < 41780 then exact checkRange15_sound 41730 50 chunk_168 t (by omega) h
  else exact checkRange15_sound 41780 50 chunk_169 t (by omega) hhi
private theorem group_17 (t : ℕ) (hlo : 41830 ≤ t) (hhi : t < 42330) : checkBlock15 t = true := by
  if h : t < 41880 then exact checkRange15_sound 41830 50 chunk_170 t hlo h
  else if h : t < 41930 then exact checkRange15_sound 41880 50 chunk_171 t (by omega) h
  else if h : t < 41980 then exact checkRange15_sound 41930 50 chunk_172 t (by omega) h
  else if h : t < 42030 then exact checkRange15_sound 41980 50 chunk_173 t (by omega) h
  else if h : t < 42080 then exact checkRange15_sound 42030 50 chunk_174 t (by omega) h
  else if h : t < 42130 then exact checkRange15_sound 42080 50 chunk_175 t (by omega) h
  else if h : t < 42180 then exact checkRange15_sound 42130 50 chunk_176 t (by omega) h
  else if h : t < 42230 then exact checkRange15_sound 42180 50 chunk_177 t (by omega) h
  else if h : t < 42280 then exact checkRange15_sound 42230 50 chunk_178 t (by omega) h
  else exact checkRange15_sound 42280 50 chunk_179 t (by omega) hhi
private theorem group_18 (t : ℕ) (hlo : 42330 ≤ t) (hhi : t < 42830) : checkBlock15 t = true := by
  if h : t < 42380 then exact checkRange15_sound 42330 50 chunk_180 t hlo h
  else if h : t < 42430 then exact checkRange15_sound 42380 50 chunk_181 t (by omega) h
  else if h : t < 42480 then exact checkRange15_sound 42430 50 chunk_182 t (by omega) h
  else if h : t < 42530 then exact checkRange15_sound 42480 50 chunk_183 t (by omega) h
  else if h : t < 42580 then exact checkRange15_sound 42530 50 chunk_184 t (by omega) h
  else if h : t < 42630 then exact checkRange15_sound 42580 50 chunk_185 t (by omega) h
  else if h : t < 42680 then exact checkRange15_sound 42630 50 chunk_186 t (by omega) h
  else if h : t < 42730 then exact checkRange15_sound 42680 50 chunk_187 t (by omega) h
  else if h : t < 42780 then exact checkRange15_sound 42730 50 chunk_188 t (by omega) h
  else exact checkRange15_sound 42780 50 chunk_189 t (by omega) hhi
private theorem group_19 (t : ℕ) (hlo : 42830 ≤ t) (hhi : t < 43330) : checkBlock15 t = true := by
  if h : t < 42880 then exact checkRange15_sound 42830 50 chunk_190 t hlo h
  else if h : t < 42930 then exact checkRange15_sound 42880 50 chunk_191 t (by omega) h
  else if h : t < 42980 then exact checkRange15_sound 42930 50 chunk_192 t (by omega) h
  else if h : t < 43030 then exact checkRange15_sound 42980 50 chunk_193 t (by omega) h
  else if h : t < 43080 then exact checkRange15_sound 43030 50 chunk_194 t (by omega) h
  else if h : t < 43130 then exact checkRange15_sound 43080 50 chunk_195 t (by omega) h
  else if h : t < 43180 then exact checkRange15_sound 43130 50 chunk_196 t (by omega) h
  else if h : t < 43230 then exact checkRange15_sound 43180 50 chunk_197 t (by omega) h
  else if h : t < 43280 then exact checkRange15_sound 43230 50 chunk_198 t (by omega) h
  else exact checkRange15_sound 43280 50 chunk_199 t (by omega) hhi
private theorem group_20 (t : ℕ) (hlo : 43330 ≤ t) (hhi : t < 43830) : checkBlock15 t = true := by
  if h : t < 43380 then exact checkRange15_sound 43330 50 chunk_200 t hlo h
  else if h : t < 43430 then exact checkRange15_sound 43380 50 chunk_201 t (by omega) h
  else if h : t < 43480 then exact checkRange15_sound 43430 50 chunk_202 t (by omega) h
  else if h : t < 43530 then exact checkRange15_sound 43480 50 chunk_203 t (by omega) h
  else if h : t < 43580 then exact checkRange15_sound 43530 50 chunk_204 t (by omega) h
  else if h : t < 43630 then exact checkRange15_sound 43580 50 chunk_205 t (by omega) h
  else if h : t < 43680 then exact checkRange15_sound 43630 50 chunk_206 t (by omega) h
  else if h : t < 43730 then exact checkRange15_sound 43680 50 chunk_207 t (by omega) h
  else if h : t < 43780 then exact checkRange15_sound 43730 50 chunk_208 t (by omega) h
  else exact checkRange15_sound 43780 50 chunk_209 t (by omega) hhi
private theorem group_21 (t : ℕ) (hlo : 43830 ≤ t) (hhi : t < 44330) : checkBlock15 t = true := by
  if h : t < 43880 then exact checkRange15_sound 43830 50 chunk_210 t hlo h
  else if h : t < 43930 then exact checkRange15_sound 43880 50 chunk_211 t (by omega) h
  else if h : t < 43980 then exact checkRange15_sound 43930 50 chunk_212 t (by omega) h
  else if h : t < 44030 then exact checkRange15_sound 43980 50 chunk_213 t (by omega) h
  else if h : t < 44080 then exact checkRange15_sound 44030 50 chunk_214 t (by omega) h
  else if h : t < 44130 then exact checkRange15_sound 44080 50 chunk_215 t (by omega) h
  else if h : t < 44180 then exact checkRange15_sound 44130 50 chunk_216 t (by omega) h
  else if h : t < 44230 then exact checkRange15_sound 44180 50 chunk_217 t (by omega) h
  else if h : t < 44280 then exact checkRange15_sound 44230 50 chunk_218 t (by omega) h
  else exact checkRange15_sound 44280 50 chunk_219 t (by omega) hhi
private theorem group_22 (t : ℕ) (hlo : 44330 ≤ t) (hhi : t < 44830) : checkBlock15 t = true := by
  if h : t < 44380 then exact checkRange15_sound 44330 50 chunk_220 t hlo h
  else if h : t < 44430 then exact checkRange15_sound 44380 50 chunk_221 t (by omega) h
  else if h : t < 44480 then exact checkRange15_sound 44430 50 chunk_222 t (by omega) h
  else if h : t < 44530 then exact checkRange15_sound 44480 50 chunk_223 t (by omega) h
  else if h : t < 44580 then exact checkRange15_sound 44530 50 chunk_224 t (by omega) h
  else if h : t < 44630 then exact checkRange15_sound 44580 50 chunk_225 t (by omega) h
  else if h : t < 44680 then exact checkRange15_sound 44630 50 chunk_226 t (by omega) h
  else if h : t < 44730 then exact checkRange15_sound 44680 50 chunk_227 t (by omega) h
  else if h : t < 44780 then exact checkRange15_sound 44730 50 chunk_228 t (by omega) h
  else exact checkRange15_sound 44780 50 chunk_229 t (by omega) hhi
private theorem group_23 (t : ℕ) (hlo : 44830 ≤ t) (hhi : t < 45330) : checkBlock15 t = true := by
  if h : t < 44880 then exact checkRange15_sound 44830 50 chunk_230 t hlo h
  else if h : t < 44930 then exact checkRange15_sound 44880 50 chunk_231 t (by omega) h
  else if h : t < 44980 then exact checkRange15_sound 44930 50 chunk_232 t (by omega) h
  else if h : t < 45030 then exact checkRange15_sound 44980 50 chunk_233 t (by omega) h
  else if h : t < 45080 then exact checkRange15_sound 45030 50 chunk_234 t (by omega) h
  else if h : t < 45130 then exact checkRange15_sound 45080 50 chunk_235 t (by omega) h
  else if h : t < 45180 then exact checkRange15_sound 45130 50 chunk_236 t (by omega) h
  else if h : t < 45230 then exact checkRange15_sound 45180 50 chunk_237 t (by omega) h
  else if h : t < 45280 then exact checkRange15_sound 45230 50 chunk_238 t (by omega) h
  else exact checkRange15_sound 45280 50 chunk_239 t (by omega) hhi
private theorem group_24 (t : ℕ) (hlo : 45330 ≤ t) (hhi : t < 45830) : checkBlock15 t = true := by
  if h : t < 45380 then exact checkRange15_sound 45330 50 chunk_240 t hlo h
  else if h : t < 45430 then exact checkRange15_sound 45380 50 chunk_241 t (by omega) h
  else if h : t < 45480 then exact checkRange15_sound 45430 50 chunk_242 t (by omega) h
  else if h : t < 45530 then exact checkRange15_sound 45480 50 chunk_243 t (by omega) h
  else if h : t < 45580 then exact checkRange15_sound 45530 50 chunk_244 t (by omega) h
  else if h : t < 45630 then exact checkRange15_sound 45580 50 chunk_245 t (by omega) h
  else if h : t < 45680 then exact checkRange15_sound 45630 50 chunk_246 t (by omega) h
  else if h : t < 45730 then exact checkRange15_sound 45680 50 chunk_247 t (by omega) h
  else if h : t < 45780 then exact checkRange15_sound 45730 50 chunk_248 t (by omega) h
  else exact checkRange15_sound 45780 50 chunk_249 t (by omega) hhi
private theorem group_25 (t : ℕ) (hlo : 45830 ≤ t) (hhi : t < 46330) : checkBlock15 t = true := by
  if h : t < 45880 then exact checkRange15_sound 45830 50 chunk_250 t hlo h
  else if h : t < 45930 then exact checkRange15_sound 45880 50 chunk_251 t (by omega) h
  else if h : t < 45980 then exact checkRange15_sound 45930 50 chunk_252 t (by omega) h
  else if h : t < 46030 then exact checkRange15_sound 45980 50 chunk_253 t (by omega) h
  else if h : t < 46080 then exact checkRange15_sound 46030 50 chunk_254 t (by omega) h
  else if h : t < 46130 then exact checkRange15_sound 46080 50 chunk_255 t (by omega) h
  else if h : t < 46180 then exact checkRange15_sound 46130 50 chunk_256 t (by omega) h
  else if h : t < 46230 then exact checkRange15_sound 46180 50 chunk_257 t (by omega) h
  else if h : t < 46280 then exact checkRange15_sound 46230 50 chunk_258 t (by omega) h
  else exact checkRange15_sound 46280 50 chunk_259 t (by omega) hhi
private theorem group_26 (t : ℕ) (hlo : 46330 ≤ t) (hhi : t < 46830) : checkBlock15 t = true := by
  if h : t < 46380 then exact checkRange15_sound 46330 50 chunk_260 t hlo h
  else if h : t < 46430 then exact checkRange15_sound 46380 50 chunk_261 t (by omega) h
  else if h : t < 46480 then exact checkRange15_sound 46430 50 chunk_262 t (by omega) h
  else if h : t < 46530 then exact checkRange15_sound 46480 50 chunk_263 t (by omega) h
  else if h : t < 46580 then exact checkRange15_sound 46530 50 chunk_264 t (by omega) h
  else if h : t < 46630 then exact checkRange15_sound 46580 50 chunk_265 t (by omega) h
  else if h : t < 46680 then exact checkRange15_sound 46630 50 chunk_266 t (by omega) h
  else if h : t < 46730 then exact checkRange15_sound 46680 50 chunk_267 t (by omega) h
  else if h : t < 46780 then exact checkRange15_sound 46730 50 chunk_268 t (by omega) h
  else exact checkRange15_sound 46780 50 chunk_269 t (by omega) hhi
private theorem group_27 (t : ℕ) (hlo : 46830 ≤ t) (hhi : t < 47330) : checkBlock15 t = true := by
  if h : t < 46880 then exact checkRange15_sound 46830 50 chunk_270 t hlo h
  else if h : t < 46930 then exact checkRange15_sound 46880 50 chunk_271 t (by omega) h
  else if h : t < 46980 then exact checkRange15_sound 46930 50 chunk_272 t (by omega) h
  else if h : t < 47030 then exact checkRange15_sound 46980 50 chunk_273 t (by omega) h
  else if h : t < 47080 then exact checkRange15_sound 47030 50 chunk_274 t (by omega) h
  else if h : t < 47130 then exact checkRange15_sound 47080 50 chunk_275 t (by omega) h
  else if h : t < 47180 then exact checkRange15_sound 47130 50 chunk_276 t (by omega) h
  else if h : t < 47230 then exact checkRange15_sound 47180 50 chunk_277 t (by omega) h
  else if h : t < 47280 then exact checkRange15_sound 47230 50 chunk_278 t (by omega) h
  else exact checkRange15_sound 47280 50 chunk_279 t (by omega) hhi
private theorem group_28 (t : ℕ) (hlo : 47330 ≤ t) (hhi : t < 47830) : checkBlock15 t = true := by
  if h : t < 47380 then exact checkRange15_sound 47330 50 chunk_280 t hlo h
  else if h : t < 47430 then exact checkRange15_sound 47380 50 chunk_281 t (by omega) h
  else if h : t < 47480 then exact checkRange15_sound 47430 50 chunk_282 t (by omega) h
  else if h : t < 47530 then exact checkRange15_sound 47480 50 chunk_283 t (by omega) h
  else if h : t < 47580 then exact checkRange15_sound 47530 50 chunk_284 t (by omega) h
  else if h : t < 47630 then exact checkRange15_sound 47580 50 chunk_285 t (by omega) h
  else if h : t < 47680 then exact checkRange15_sound 47630 50 chunk_286 t (by omega) h
  else if h : t < 47730 then exact checkRange15_sound 47680 50 chunk_287 t (by omega) h
  else if h : t < 47780 then exact checkRange15_sound 47730 50 chunk_288 t (by omega) h
  else exact checkRange15_sound 47780 50 chunk_289 t (by omega) hhi
private theorem group_29 (t : ℕ) (hlo : 47830 ≤ t) (hhi : t < 48330) : checkBlock15 t = true := by
  if h : t < 47880 then exact checkRange15_sound 47830 50 chunk_290 t hlo h
  else if h : t < 47930 then exact checkRange15_sound 47880 50 chunk_291 t (by omega) h
  else if h : t < 47980 then exact checkRange15_sound 47930 50 chunk_292 t (by omega) h
  else if h : t < 48030 then exact checkRange15_sound 47980 50 chunk_293 t (by omega) h
  else if h : t < 48080 then exact checkRange15_sound 48030 50 chunk_294 t (by omega) h
  else if h : t < 48130 then exact checkRange15_sound 48080 50 chunk_295 t (by omega) h
  else if h : t < 48180 then exact checkRange15_sound 48130 50 chunk_296 t (by omega) h
  else if h : t < 48230 then exact checkRange15_sound 48180 50 chunk_297 t (by omega) h
  else if h : t < 48280 then exact checkRange15_sound 48230 50 chunk_298 t (by omega) h
  else exact checkRange15_sound 48280 50 chunk_299 t (by omega) hhi
private theorem group_30 (t : ℕ) (hlo : 48330 ≤ t) (hhi : t < 48830) : checkBlock15 t = true := by
  if h : t < 48380 then exact checkRange15_sound 48330 50 chunk_300 t hlo h
  else if h : t < 48430 then exact checkRange15_sound 48380 50 chunk_301 t (by omega) h
  else if h : t < 48480 then exact checkRange15_sound 48430 50 chunk_302 t (by omega) h
  else if h : t < 48530 then exact checkRange15_sound 48480 50 chunk_303 t (by omega) h
  else if h : t < 48580 then exact checkRange15_sound 48530 50 chunk_304 t (by omega) h
  else if h : t < 48630 then exact checkRange15_sound 48580 50 chunk_305 t (by omega) h
  else if h : t < 48680 then exact checkRange15_sound 48630 50 chunk_306 t (by omega) h
  else if h : t < 48730 then exact checkRange15_sound 48680 50 chunk_307 t (by omega) h
  else if h : t < 48780 then exact checkRange15_sound 48730 50 chunk_308 t (by omega) h
  else exact checkRange15_sound 48780 50 chunk_309 t (by omega) hhi
private theorem group_31 (t : ℕ) (hlo : 48830 ≤ t) (hhi : t < 49330) : checkBlock15 t = true := by
  if h : t < 48880 then exact checkRange15_sound 48830 50 chunk_310 t hlo h
  else if h : t < 48930 then exact checkRange15_sound 48880 50 chunk_311 t (by omega) h
  else if h : t < 48980 then exact checkRange15_sound 48930 50 chunk_312 t (by omega) h
  else if h : t < 49030 then exact checkRange15_sound 48980 50 chunk_313 t (by omega) h
  else if h : t < 49080 then exact checkRange15_sound 49030 50 chunk_314 t (by omega) h
  else if h : t < 49130 then exact checkRange15_sound 49080 50 chunk_315 t (by omega) h
  else if h : t < 49180 then exact checkRange15_sound 49130 50 chunk_316 t (by omega) h
  else if h : t < 49230 then exact checkRange15_sound 49180 50 chunk_317 t (by omega) h
  else if h : t < 49280 then exact checkRange15_sound 49230 50 chunk_318 t (by omega) h
  else exact checkRange15_sound 49280 50 chunk_319 t (by omega) hhi
private theorem group_32 (t : ℕ) (hlo : 49330 ≤ t) (hhi : t < 49830) : checkBlock15 t = true := by
  if h : t < 49380 then exact checkRange15_sound 49330 50 chunk_320 t hlo h
  else if h : t < 49430 then exact checkRange15_sound 49380 50 chunk_321 t (by omega) h
  else if h : t < 49480 then exact checkRange15_sound 49430 50 chunk_322 t (by omega) h
  else if h : t < 49530 then exact checkRange15_sound 49480 50 chunk_323 t (by omega) h
  else if h : t < 49580 then exact checkRange15_sound 49530 50 chunk_324 t (by omega) h
  else if h : t < 49630 then exact checkRange15_sound 49580 50 chunk_325 t (by omega) h
  else if h : t < 49680 then exact checkRange15_sound 49630 50 chunk_326 t (by omega) h
  else if h : t < 49730 then exact checkRange15_sound 49680 50 chunk_327 t (by omega) h
  else if h : t < 49780 then exact checkRange15_sound 49730 50 chunk_328 t (by omega) h
  else exact checkRange15_sound 49780 50 chunk_329 t (by omega) hhi
private theorem group_33 (t : ℕ) (hlo : 49830 ≤ t) (hhi : t < 50030) : checkBlock15 t = true := by
  if h : t < 49880 then exact checkRange15_sound 49830 50 chunk_330 t hlo h
  else if h : t < 49930 then exact checkRange15_sound 49880 50 chunk_331 t (by omega) h
  else if h : t < 49980 then exact checkRange15_sound 49930 50 chunk_332 t (by omega) h
  else exact checkRange15_sound 49980 50 chunk_333 t (by omega) hhi

private theorem super_0 (t : ℕ) (hlo : 33330 ≤ t) (hhi : t < 39330) : checkBlock15 t = true := by
  if h : t < 33830 then exact group_00 t hlo h
  else if h : t < 34330 then exact group_01 t (by omega) h
  else if h : t < 34830 then exact group_02 t (by omega) h
  else if h : t < 35330 then exact group_03 t (by omega) h
  else if h : t < 35830 then exact group_04 t (by omega) h
  else if h : t < 36330 then exact group_05 t (by omega) h
  else if h : t < 36830 then exact group_06 t (by omega) h
  else if h : t < 37330 then exact group_07 t (by omega) h
  else if h : t < 37830 then exact group_08 t (by omega) h
  else if h : t < 38330 then exact group_09 t (by omega) h
  else if h : t < 38830 then exact group_10 t (by omega) h
  else exact group_11 t (by omega) hhi
private theorem super_1 (t : ℕ) (hlo : 39330 ≤ t) (hhi : t < 45330) : checkBlock15 t = true := by
  if h : t < 39830 then exact group_12 t hlo h
  else if h : t < 40330 then exact group_13 t (by omega) h
  else if h : t < 40830 then exact group_14 t (by omega) h
  else if h : t < 41330 then exact group_15 t (by omega) h
  else if h : t < 41830 then exact group_16 t (by omega) h
  else if h : t < 42330 then exact group_17 t (by omega) h
  else if h : t < 42830 then exact group_18 t (by omega) h
  else if h : t < 43330 then exact group_19 t (by omega) h
  else if h : t < 43830 then exact group_20 t (by omega) h
  else if h : t < 44330 then exact group_21 t (by omega) h
  else if h : t < 44830 then exact group_22 t (by omega) h
  else exact group_23 t (by omega) hhi
private theorem super_2 (t : ℕ) (hlo : 45330 ≤ t) (hhi : t < 50030) : checkBlock15 t = true := by
  if h : t < 45830 then exact group_24 t hlo h
  else if h : t < 46330 then exact group_25 t (by omega) h
  else if h : t < 46830 then exact group_26 t (by omega) h
  else if h : t < 47330 then exact group_27 t (by omega) h
  else if h : t < 47830 then exact group_28 t (by omega) h
  else if h : t < 48330 then exact group_29 t (by omega) h
  else if h : t < 48830 then exact group_30 t (by omega) h
  else if h : t < 49330 then exact group_31 t (by omega) h
  else if h : t < 49830 then exact group_32 t (by omega) h
  else exact group_33 t (by omega) hhi

private theorem checkBlock15_all (t : ℕ) (hlo : 33330 ≤ t) (hhi : t < 50030) : checkBlock15 t = true := by
  if h : t < 39330 then exact super_0 t hlo h
  else if h : t < 45330 then exact super_1 t (by omega) h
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


end OMA.P_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

open OMA.P_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
      (dvd_pow_self p (by norm_num : 8 ≠ 0)).trans hw
    exact not_dvd_succ_of_mod_ne (by omega) hp_ne hpdvd
  · rw [pow2ModFlat_eq (4 * k + 1) (p * p), ← heq_exp] at hpp_ne
    have hppdvd : p * p ∣ 2 ^ ((p - 1) / 2) + 1 :=
      (show p * p ∣ p ^ 8 from ⟨p ^ 6, by ring⟩).trans hw
    exact not_dvd_succ_of_mod_ne (by nlinarith) hpp_ne hppdvd
