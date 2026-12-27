import OMAReductions.R_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

-- Proof of mo-326123.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1:
-- no prime p in [6000000, 7200000) with p % 8 = 3 satisfies p ^ 9 ∣ 2 ^ ((p - 1) / 2) + 1.
-- Credit: @bigdegenenergy

namespace OMA.P_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1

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

private theorem chunk_000 : checkRange15 50000 40 = true := by decide +kernel
private theorem chunk_001 : checkRange15 50040 40 = true := by decide +kernel
private theorem chunk_002 : checkRange15 50080 40 = true := by decide +kernel
private theorem chunk_003 : checkRange15 50120 40 = true := by decide +kernel
private theorem chunk_004 : checkRange15 50160 40 = true := by decide +kernel
private theorem chunk_005 : checkRange15 50200 40 = true := by decide +kernel
private theorem chunk_006 : checkRange15 50240 40 = true := by decide +kernel
private theorem chunk_007 : checkRange15 50280 40 = true := by decide +kernel
private theorem chunk_008 : checkRange15 50320 40 = true := by decide +kernel
private theorem chunk_009 : checkRange15 50360 40 = true := by decide +kernel
private theorem chunk_010 : checkRange15 50400 40 = true := by decide +kernel
private theorem chunk_011 : checkRange15 50440 40 = true := by decide +kernel
private theorem chunk_012 : checkRange15 50480 40 = true := by decide +kernel
private theorem chunk_013 : checkRange15 50520 40 = true := by decide +kernel
private theorem chunk_014 : checkRange15 50560 40 = true := by decide +kernel
private theorem chunk_015 : checkRange15 50600 40 = true := by decide +kernel
private theorem chunk_016 : checkRange15 50640 40 = true := by decide +kernel
private theorem chunk_017 : checkRange15 50680 40 = true := by decide +kernel
private theorem chunk_018 : checkRange15 50720 40 = true := by decide +kernel
private theorem chunk_019 : checkRange15 50760 40 = true := by decide +kernel
private theorem chunk_020 : checkRange15 50800 40 = true := by decide +kernel
private theorem chunk_021 : checkRange15 50840 40 = true := by decide +kernel
private theorem chunk_022 : checkRange15 50880 40 = true := by decide +kernel
private theorem chunk_023 : checkRange15 50920 40 = true := by decide +kernel
private theorem chunk_024 : checkRange15 50960 40 = true := by decide +kernel
private theorem chunk_025 : checkRange15 51000 40 = true := by decide +kernel
private theorem chunk_026 : checkRange15 51040 40 = true := by decide +kernel
private theorem chunk_027 : checkRange15 51080 40 = true := by decide +kernel
private theorem chunk_028 : checkRange15 51120 40 = true := by decide +kernel
private theorem chunk_029 : checkRange15 51160 40 = true := by decide +kernel
private theorem chunk_030 : checkRange15 51200 40 = true := by decide +kernel
private theorem chunk_031 : checkRange15 51240 40 = true := by decide +kernel
private theorem chunk_032 : checkRange15 51280 40 = true := by decide +kernel
private theorem chunk_033 : checkRange15 51320 40 = true := by decide +kernel
private theorem chunk_034 : checkRange15 51360 40 = true := by decide +kernel
private theorem chunk_035 : checkRange15 51400 40 = true := by decide +kernel
private theorem chunk_036 : checkRange15 51440 40 = true := by decide +kernel
private theorem chunk_037 : checkRange15 51480 40 = true := by decide +kernel
private theorem chunk_038 : checkRange15 51520 40 = true := by decide +kernel
private theorem chunk_039 : checkRange15 51560 40 = true := by decide +kernel
private theorem chunk_040 : checkRange15 51600 40 = true := by decide +kernel
private theorem chunk_041 : checkRange15 51640 40 = true := by decide +kernel
private theorem chunk_042 : checkRange15 51680 40 = true := by decide +kernel
private theorem chunk_043 : checkRange15 51720 40 = true := by decide +kernel
private theorem chunk_044 : checkRange15 51760 40 = true := by decide +kernel
private theorem chunk_045 : checkRange15 51800 40 = true := by decide +kernel
private theorem chunk_046 : checkRange15 51840 40 = true := by decide +kernel
private theorem chunk_047 : checkRange15 51880 40 = true := by decide +kernel
private theorem chunk_048 : checkRange15 51920 40 = true := by decide +kernel
private theorem chunk_049 : checkRange15 51960 40 = true := by decide +kernel
private theorem chunk_050 : checkRange15 52000 40 = true := by decide +kernel
private theorem chunk_051 : checkRange15 52040 40 = true := by decide +kernel
private theorem chunk_052 : checkRange15 52080 40 = true := by decide +kernel
private theorem chunk_053 : checkRange15 52120 40 = true := by decide +kernel
private theorem chunk_054 : checkRange15 52160 40 = true := by decide +kernel
private theorem chunk_055 : checkRange15 52200 40 = true := by decide +kernel
private theorem chunk_056 : checkRange15 52240 40 = true := by decide +kernel
private theorem chunk_057 : checkRange15 52280 40 = true := by decide +kernel
private theorem chunk_058 : checkRange15 52320 40 = true := by decide +kernel
private theorem chunk_059 : checkRange15 52360 40 = true := by decide +kernel
private theorem chunk_060 : checkRange15 52400 40 = true := by decide +kernel
private theorem chunk_061 : checkRange15 52440 40 = true := by decide +kernel
private theorem chunk_062 : checkRange15 52480 40 = true := by decide +kernel
private theorem chunk_063 : checkRange15 52520 40 = true := by decide +kernel
private theorem chunk_064 : checkRange15 52560 40 = true := by decide +kernel
private theorem chunk_065 : checkRange15 52600 40 = true := by decide +kernel
private theorem chunk_066 : checkRange15 52640 40 = true := by decide +kernel
private theorem chunk_067 : checkRange15 52680 40 = true := by decide +kernel
private theorem chunk_068 : checkRange15 52720 40 = true := by decide +kernel
private theorem chunk_069 : checkRange15 52760 40 = true := by decide +kernel
private theorem chunk_070 : checkRange15 52800 40 = true := by decide +kernel
private theorem chunk_071 : checkRange15 52840 40 = true := by decide +kernel
private theorem chunk_072 : checkRange15 52880 40 = true := by decide +kernel
private theorem chunk_073 : checkRange15 52920 40 = true := by decide +kernel
private theorem chunk_074 : checkRange15 52960 40 = true := by decide +kernel
private theorem chunk_075 : checkRange15 53000 40 = true := by decide +kernel
private theorem chunk_076 : checkRange15 53040 40 = true := by decide +kernel
private theorem chunk_077 : checkRange15 53080 40 = true := by decide +kernel
private theorem chunk_078 : checkRange15 53120 40 = true := by decide +kernel
private theorem chunk_079 : checkRange15 53160 40 = true := by decide +kernel
private theorem chunk_080 : checkRange15 53200 40 = true := by decide +kernel
private theorem chunk_081 : checkRange15 53240 40 = true := by decide +kernel
private theorem chunk_082 : checkRange15 53280 40 = true := by decide +kernel
private theorem chunk_083 : checkRange15 53320 40 = true := by decide +kernel
private theorem chunk_084 : checkRange15 53360 40 = true := by decide +kernel
private theorem chunk_085 : checkRange15 53400 40 = true := by decide +kernel
private theorem chunk_086 : checkRange15 53440 40 = true := by decide +kernel
private theorem chunk_087 : checkRange15 53480 40 = true := by decide +kernel
private theorem chunk_088 : checkRange15 53520 40 = true := by decide +kernel
private theorem chunk_089 : checkRange15 53560 40 = true := by decide +kernel
private theorem chunk_090 : checkRange15 53600 40 = true := by decide +kernel
private theorem chunk_091 : checkRange15 53640 40 = true := by decide +kernel
private theorem chunk_092 : checkRange15 53680 40 = true := by decide +kernel
private theorem chunk_093 : checkRange15 53720 40 = true := by decide +kernel
private theorem chunk_094 : checkRange15 53760 40 = true := by decide +kernel
private theorem chunk_095 : checkRange15 53800 40 = true := by decide +kernel
private theorem chunk_096 : checkRange15 53840 40 = true := by decide +kernel
private theorem chunk_097 : checkRange15 53880 40 = true := by decide +kernel
private theorem chunk_098 : checkRange15 53920 40 = true := by decide +kernel
private theorem chunk_099 : checkRange15 53960 40 = true := by decide +kernel
private theorem chunk_100 : checkRange15 54000 40 = true := by decide +kernel
private theorem chunk_101 : checkRange15 54040 40 = true := by decide +kernel
private theorem chunk_102 : checkRange15 54080 40 = true := by decide +kernel
private theorem chunk_103 : checkRange15 54120 40 = true := by decide +kernel
private theorem chunk_104 : checkRange15 54160 40 = true := by decide +kernel
private theorem chunk_105 : checkRange15 54200 40 = true := by decide +kernel
private theorem chunk_106 : checkRange15 54240 40 = true := by decide +kernel
private theorem chunk_107 : checkRange15 54280 40 = true := by decide +kernel
private theorem chunk_108 : checkRange15 54320 40 = true := by decide +kernel
private theorem chunk_109 : checkRange15 54360 40 = true := by decide +kernel
private theorem chunk_110 : checkRange15 54400 40 = true := by decide +kernel
private theorem chunk_111 : checkRange15 54440 40 = true := by decide +kernel
private theorem chunk_112 : checkRange15 54480 40 = true := by decide +kernel
private theorem chunk_113 : checkRange15 54520 40 = true := by decide +kernel
private theorem chunk_114 : checkRange15 54560 40 = true := by decide +kernel
private theorem chunk_115 : checkRange15 54600 40 = true := by decide +kernel
private theorem chunk_116 : checkRange15 54640 40 = true := by decide +kernel
private theorem chunk_117 : checkRange15 54680 40 = true := by decide +kernel
private theorem chunk_118 : checkRange15 54720 40 = true := by decide +kernel
private theorem chunk_119 : checkRange15 54760 40 = true := by decide +kernel
private theorem chunk_120 : checkRange15 54800 40 = true := by decide +kernel
private theorem chunk_121 : checkRange15 54840 40 = true := by decide +kernel
private theorem chunk_122 : checkRange15 54880 40 = true := by decide +kernel
private theorem chunk_123 : checkRange15 54920 40 = true := by decide +kernel
private theorem chunk_124 : checkRange15 54960 40 = true := by decide +kernel
private theorem chunk_125 : checkRange15 55000 40 = true := by decide +kernel
private theorem chunk_126 : checkRange15 55040 40 = true := by decide +kernel
private theorem chunk_127 : checkRange15 55080 40 = true := by decide +kernel
private theorem chunk_128 : checkRange15 55120 40 = true := by decide +kernel
private theorem chunk_129 : checkRange15 55160 40 = true := by decide +kernel
private theorem chunk_130 : checkRange15 55200 40 = true := by decide +kernel
private theorem chunk_131 : checkRange15 55240 40 = true := by decide +kernel
private theorem chunk_132 : checkRange15 55280 40 = true := by decide +kernel
private theorem chunk_133 : checkRange15 55320 40 = true := by decide +kernel
private theorem chunk_134 : checkRange15 55360 40 = true := by decide +kernel
private theorem chunk_135 : checkRange15 55400 40 = true := by decide +kernel
private theorem chunk_136 : checkRange15 55440 40 = true := by decide +kernel
private theorem chunk_137 : checkRange15 55480 40 = true := by decide +kernel
private theorem chunk_138 : checkRange15 55520 40 = true := by decide +kernel
private theorem chunk_139 : checkRange15 55560 40 = true := by decide +kernel
private theorem chunk_140 : checkRange15 55600 40 = true := by decide +kernel
private theorem chunk_141 : checkRange15 55640 40 = true := by decide +kernel
private theorem chunk_142 : checkRange15 55680 40 = true := by decide +kernel
private theorem chunk_143 : checkRange15 55720 40 = true := by decide +kernel
private theorem chunk_144 : checkRange15 55760 40 = true := by decide +kernel
private theorem chunk_145 : checkRange15 55800 40 = true := by decide +kernel
private theorem chunk_146 : checkRange15 55840 40 = true := by decide +kernel
private theorem chunk_147 : checkRange15 55880 40 = true := by decide +kernel
private theorem chunk_148 : checkRange15 55920 40 = true := by decide +kernel
private theorem chunk_149 : checkRange15 55960 40 = true := by decide +kernel
private theorem chunk_150 : checkRange15 56000 40 = true := by decide +kernel
private theorem chunk_151 : checkRange15 56040 40 = true := by decide +kernel
private theorem chunk_152 : checkRange15 56080 40 = true := by decide +kernel
private theorem chunk_153 : checkRange15 56120 40 = true := by decide +kernel
private theorem chunk_154 : checkRange15 56160 40 = true := by decide +kernel
private theorem chunk_155 : checkRange15 56200 40 = true := by decide +kernel
private theorem chunk_156 : checkRange15 56240 40 = true := by decide +kernel
private theorem chunk_157 : checkRange15 56280 40 = true := by decide +kernel
private theorem chunk_158 : checkRange15 56320 40 = true := by decide +kernel
private theorem chunk_159 : checkRange15 56360 40 = true := by decide +kernel
private theorem chunk_160 : checkRange15 56400 40 = true := by decide +kernel
private theorem chunk_161 : checkRange15 56440 40 = true := by decide +kernel
private theorem chunk_162 : checkRange15 56480 40 = true := by decide +kernel
private theorem chunk_163 : checkRange15 56520 40 = true := by decide +kernel
private theorem chunk_164 : checkRange15 56560 40 = true := by decide +kernel
private theorem chunk_165 : checkRange15 56600 40 = true := by decide +kernel
private theorem chunk_166 : checkRange15 56640 40 = true := by decide +kernel
private theorem chunk_167 : checkRange15 56680 40 = true := by decide +kernel
private theorem chunk_168 : checkRange15 56720 40 = true := by decide +kernel
private theorem chunk_169 : checkRange15 56760 40 = true := by decide +kernel
private theorem chunk_170 : checkRange15 56800 40 = true := by decide +kernel
private theorem chunk_171 : checkRange15 56840 40 = true := by decide +kernel
private theorem chunk_172 : checkRange15 56880 40 = true := by decide +kernel
private theorem chunk_173 : checkRange15 56920 40 = true := by decide +kernel
private theorem chunk_174 : checkRange15 56960 40 = true := by decide +kernel
private theorem chunk_175 : checkRange15 57000 40 = true := by decide +kernel
private theorem chunk_176 : checkRange15 57040 40 = true := by decide +kernel
private theorem chunk_177 : checkRange15 57080 40 = true := by decide +kernel
private theorem chunk_178 : checkRange15 57120 40 = true := by decide +kernel
private theorem chunk_179 : checkRange15 57160 40 = true := by decide +kernel
private theorem chunk_180 : checkRange15 57200 40 = true := by decide +kernel
private theorem chunk_181 : checkRange15 57240 40 = true := by decide +kernel
private theorem chunk_182 : checkRange15 57280 40 = true := by decide +kernel
private theorem chunk_183 : checkRange15 57320 40 = true := by decide +kernel
private theorem chunk_184 : checkRange15 57360 40 = true := by decide +kernel
private theorem chunk_185 : checkRange15 57400 40 = true := by decide +kernel
private theorem chunk_186 : checkRange15 57440 40 = true := by decide +kernel
private theorem chunk_187 : checkRange15 57480 40 = true := by decide +kernel
private theorem chunk_188 : checkRange15 57520 40 = true := by decide +kernel
private theorem chunk_189 : checkRange15 57560 40 = true := by decide +kernel
private theorem chunk_190 : checkRange15 57600 40 = true := by decide +kernel
private theorem chunk_191 : checkRange15 57640 40 = true := by decide +kernel
private theorem chunk_192 : checkRange15 57680 40 = true := by decide +kernel
private theorem chunk_193 : checkRange15 57720 40 = true := by decide +kernel
private theorem chunk_194 : checkRange15 57760 40 = true := by decide +kernel
private theorem chunk_195 : checkRange15 57800 40 = true := by decide +kernel
private theorem chunk_196 : checkRange15 57840 40 = true := by decide +kernel
private theorem chunk_197 : checkRange15 57880 40 = true := by decide +kernel
private theorem chunk_198 : checkRange15 57920 40 = true := by decide +kernel
private theorem chunk_199 : checkRange15 57960 40 = true := by decide +kernel
private theorem chunk_200 : checkRange15 58000 40 = true := by decide +kernel
private theorem chunk_201 : checkRange15 58040 40 = true := by decide +kernel
private theorem chunk_202 : checkRange15 58080 40 = true := by decide +kernel
private theorem chunk_203 : checkRange15 58120 40 = true := by decide +kernel
private theorem chunk_204 : checkRange15 58160 40 = true := by decide +kernel
private theorem chunk_205 : checkRange15 58200 40 = true := by decide +kernel
private theorem chunk_206 : checkRange15 58240 40 = true := by decide +kernel
private theorem chunk_207 : checkRange15 58280 40 = true := by decide +kernel
private theorem chunk_208 : checkRange15 58320 40 = true := by decide +kernel
private theorem chunk_209 : checkRange15 58360 40 = true := by decide +kernel
private theorem chunk_210 : checkRange15 58400 40 = true := by decide +kernel
private theorem chunk_211 : checkRange15 58440 40 = true := by decide +kernel
private theorem chunk_212 : checkRange15 58480 40 = true := by decide +kernel
private theorem chunk_213 : checkRange15 58520 40 = true := by decide +kernel
private theorem chunk_214 : checkRange15 58560 40 = true := by decide +kernel
private theorem chunk_215 : checkRange15 58600 40 = true := by decide +kernel
private theorem chunk_216 : checkRange15 58640 40 = true := by decide +kernel
private theorem chunk_217 : checkRange15 58680 40 = true := by decide +kernel
private theorem chunk_218 : checkRange15 58720 40 = true := by decide +kernel
private theorem chunk_219 : checkRange15 58760 40 = true := by decide +kernel
private theorem chunk_220 : checkRange15 58800 40 = true := by decide +kernel
private theorem chunk_221 : checkRange15 58840 40 = true := by decide +kernel
private theorem chunk_222 : checkRange15 58880 40 = true := by decide +kernel
private theorem chunk_223 : checkRange15 58920 40 = true := by decide +kernel
private theorem chunk_224 : checkRange15 58960 40 = true := by decide +kernel
private theorem chunk_225 : checkRange15 59000 40 = true := by decide +kernel
private theorem chunk_226 : checkRange15 59040 40 = true := by decide +kernel
private theorem chunk_227 : checkRange15 59080 40 = true := by decide +kernel
private theorem chunk_228 : checkRange15 59120 40 = true := by decide +kernel
private theorem chunk_229 : checkRange15 59160 40 = true := by decide +kernel
private theorem chunk_230 : checkRange15 59200 40 = true := by decide +kernel
private theorem chunk_231 : checkRange15 59240 40 = true := by decide +kernel
private theorem chunk_232 : checkRange15 59280 40 = true := by decide +kernel
private theorem chunk_233 : checkRange15 59320 40 = true := by decide +kernel
private theorem chunk_234 : checkRange15 59360 40 = true := by decide +kernel
private theorem chunk_235 : checkRange15 59400 40 = true := by decide +kernel
private theorem chunk_236 : checkRange15 59440 40 = true := by decide +kernel
private theorem chunk_237 : checkRange15 59480 40 = true := by decide +kernel
private theorem chunk_238 : checkRange15 59520 40 = true := by decide +kernel
private theorem chunk_239 : checkRange15 59560 40 = true := by decide +kernel
private theorem chunk_240 : checkRange15 59600 40 = true := by decide +kernel
private theorem chunk_241 : checkRange15 59640 40 = true := by decide +kernel
private theorem chunk_242 : checkRange15 59680 40 = true := by decide +kernel
private theorem chunk_243 : checkRange15 59720 40 = true := by decide +kernel
private theorem chunk_244 : checkRange15 59760 40 = true := by decide +kernel
private theorem chunk_245 : checkRange15 59800 40 = true := by decide +kernel
private theorem chunk_246 : checkRange15 59840 40 = true := by decide +kernel
private theorem chunk_247 : checkRange15 59880 40 = true := by decide +kernel
private theorem chunk_248 : checkRange15 59920 40 = true := by decide +kernel
private theorem chunk_249 : checkRange15 59960 40 = true := by decide +kernel

private theorem group_00 (t : ℕ) (hlo : 50000 ≤ t) (hhi : t < 50400) : checkBlock15 t = true := by
  if h : t < 50040 then exact checkRange15_sound 50000 40 chunk_000 t hlo h
  else if h : t < 50080 then exact checkRange15_sound 50040 40 chunk_001 t (by omega) h
  else if h : t < 50120 then exact checkRange15_sound 50080 40 chunk_002 t (by omega) h
  else if h : t < 50160 then exact checkRange15_sound 50120 40 chunk_003 t (by omega) h
  else if h : t < 50200 then exact checkRange15_sound 50160 40 chunk_004 t (by omega) h
  else if h : t < 50240 then exact checkRange15_sound 50200 40 chunk_005 t (by omega) h
  else if h : t < 50280 then exact checkRange15_sound 50240 40 chunk_006 t (by omega) h
  else if h : t < 50320 then exact checkRange15_sound 50280 40 chunk_007 t (by omega) h
  else if h : t < 50360 then exact checkRange15_sound 50320 40 chunk_008 t (by omega) h
  else exact checkRange15_sound 50360 40 chunk_009 t (by omega) hhi
private theorem group_01 (t : ℕ) (hlo : 50400 ≤ t) (hhi : t < 50800) : checkBlock15 t = true := by
  if h : t < 50440 then exact checkRange15_sound 50400 40 chunk_010 t hlo h
  else if h : t < 50480 then exact checkRange15_sound 50440 40 chunk_011 t (by omega) h
  else if h : t < 50520 then exact checkRange15_sound 50480 40 chunk_012 t (by omega) h
  else if h : t < 50560 then exact checkRange15_sound 50520 40 chunk_013 t (by omega) h
  else if h : t < 50600 then exact checkRange15_sound 50560 40 chunk_014 t (by omega) h
  else if h : t < 50640 then exact checkRange15_sound 50600 40 chunk_015 t (by omega) h
  else if h : t < 50680 then exact checkRange15_sound 50640 40 chunk_016 t (by omega) h
  else if h : t < 50720 then exact checkRange15_sound 50680 40 chunk_017 t (by omega) h
  else if h : t < 50760 then exact checkRange15_sound 50720 40 chunk_018 t (by omega) h
  else exact checkRange15_sound 50760 40 chunk_019 t (by omega) hhi
private theorem group_02 (t : ℕ) (hlo : 50800 ≤ t) (hhi : t < 51200) : checkBlock15 t = true := by
  if h : t < 50840 then exact checkRange15_sound 50800 40 chunk_020 t hlo h
  else if h : t < 50880 then exact checkRange15_sound 50840 40 chunk_021 t (by omega) h
  else if h : t < 50920 then exact checkRange15_sound 50880 40 chunk_022 t (by omega) h
  else if h : t < 50960 then exact checkRange15_sound 50920 40 chunk_023 t (by omega) h
  else if h : t < 51000 then exact checkRange15_sound 50960 40 chunk_024 t (by omega) h
  else if h : t < 51040 then exact checkRange15_sound 51000 40 chunk_025 t (by omega) h
  else if h : t < 51080 then exact checkRange15_sound 51040 40 chunk_026 t (by omega) h
  else if h : t < 51120 then exact checkRange15_sound 51080 40 chunk_027 t (by omega) h
  else if h : t < 51160 then exact checkRange15_sound 51120 40 chunk_028 t (by omega) h
  else exact checkRange15_sound 51160 40 chunk_029 t (by omega) hhi
private theorem group_03 (t : ℕ) (hlo : 51200 ≤ t) (hhi : t < 51600) : checkBlock15 t = true := by
  if h : t < 51240 then exact checkRange15_sound 51200 40 chunk_030 t hlo h
  else if h : t < 51280 then exact checkRange15_sound 51240 40 chunk_031 t (by omega) h
  else if h : t < 51320 then exact checkRange15_sound 51280 40 chunk_032 t (by omega) h
  else if h : t < 51360 then exact checkRange15_sound 51320 40 chunk_033 t (by omega) h
  else if h : t < 51400 then exact checkRange15_sound 51360 40 chunk_034 t (by omega) h
  else if h : t < 51440 then exact checkRange15_sound 51400 40 chunk_035 t (by omega) h
  else if h : t < 51480 then exact checkRange15_sound 51440 40 chunk_036 t (by omega) h
  else if h : t < 51520 then exact checkRange15_sound 51480 40 chunk_037 t (by omega) h
  else if h : t < 51560 then exact checkRange15_sound 51520 40 chunk_038 t (by omega) h
  else exact checkRange15_sound 51560 40 chunk_039 t (by omega) hhi
private theorem group_04 (t : ℕ) (hlo : 51600 ≤ t) (hhi : t < 52000) : checkBlock15 t = true := by
  if h : t < 51640 then exact checkRange15_sound 51600 40 chunk_040 t hlo h
  else if h : t < 51680 then exact checkRange15_sound 51640 40 chunk_041 t (by omega) h
  else if h : t < 51720 then exact checkRange15_sound 51680 40 chunk_042 t (by omega) h
  else if h : t < 51760 then exact checkRange15_sound 51720 40 chunk_043 t (by omega) h
  else if h : t < 51800 then exact checkRange15_sound 51760 40 chunk_044 t (by omega) h
  else if h : t < 51840 then exact checkRange15_sound 51800 40 chunk_045 t (by omega) h
  else if h : t < 51880 then exact checkRange15_sound 51840 40 chunk_046 t (by omega) h
  else if h : t < 51920 then exact checkRange15_sound 51880 40 chunk_047 t (by omega) h
  else if h : t < 51960 then exact checkRange15_sound 51920 40 chunk_048 t (by omega) h
  else exact checkRange15_sound 51960 40 chunk_049 t (by omega) hhi
private theorem group_05 (t : ℕ) (hlo : 52000 ≤ t) (hhi : t < 52400) : checkBlock15 t = true := by
  if h : t < 52040 then exact checkRange15_sound 52000 40 chunk_050 t hlo h
  else if h : t < 52080 then exact checkRange15_sound 52040 40 chunk_051 t (by omega) h
  else if h : t < 52120 then exact checkRange15_sound 52080 40 chunk_052 t (by omega) h
  else if h : t < 52160 then exact checkRange15_sound 52120 40 chunk_053 t (by omega) h
  else if h : t < 52200 then exact checkRange15_sound 52160 40 chunk_054 t (by omega) h
  else if h : t < 52240 then exact checkRange15_sound 52200 40 chunk_055 t (by omega) h
  else if h : t < 52280 then exact checkRange15_sound 52240 40 chunk_056 t (by omega) h
  else if h : t < 52320 then exact checkRange15_sound 52280 40 chunk_057 t (by omega) h
  else if h : t < 52360 then exact checkRange15_sound 52320 40 chunk_058 t (by omega) h
  else exact checkRange15_sound 52360 40 chunk_059 t (by omega) hhi
private theorem group_06 (t : ℕ) (hlo : 52400 ≤ t) (hhi : t < 52800) : checkBlock15 t = true := by
  if h : t < 52440 then exact checkRange15_sound 52400 40 chunk_060 t hlo h
  else if h : t < 52480 then exact checkRange15_sound 52440 40 chunk_061 t (by omega) h
  else if h : t < 52520 then exact checkRange15_sound 52480 40 chunk_062 t (by omega) h
  else if h : t < 52560 then exact checkRange15_sound 52520 40 chunk_063 t (by omega) h
  else if h : t < 52600 then exact checkRange15_sound 52560 40 chunk_064 t (by omega) h
  else if h : t < 52640 then exact checkRange15_sound 52600 40 chunk_065 t (by omega) h
  else if h : t < 52680 then exact checkRange15_sound 52640 40 chunk_066 t (by omega) h
  else if h : t < 52720 then exact checkRange15_sound 52680 40 chunk_067 t (by omega) h
  else if h : t < 52760 then exact checkRange15_sound 52720 40 chunk_068 t (by omega) h
  else exact checkRange15_sound 52760 40 chunk_069 t (by omega) hhi
private theorem group_07 (t : ℕ) (hlo : 52800 ≤ t) (hhi : t < 53200) : checkBlock15 t = true := by
  if h : t < 52840 then exact checkRange15_sound 52800 40 chunk_070 t hlo h
  else if h : t < 52880 then exact checkRange15_sound 52840 40 chunk_071 t (by omega) h
  else if h : t < 52920 then exact checkRange15_sound 52880 40 chunk_072 t (by omega) h
  else if h : t < 52960 then exact checkRange15_sound 52920 40 chunk_073 t (by omega) h
  else if h : t < 53000 then exact checkRange15_sound 52960 40 chunk_074 t (by omega) h
  else if h : t < 53040 then exact checkRange15_sound 53000 40 chunk_075 t (by omega) h
  else if h : t < 53080 then exact checkRange15_sound 53040 40 chunk_076 t (by omega) h
  else if h : t < 53120 then exact checkRange15_sound 53080 40 chunk_077 t (by omega) h
  else if h : t < 53160 then exact checkRange15_sound 53120 40 chunk_078 t (by omega) h
  else exact checkRange15_sound 53160 40 chunk_079 t (by omega) hhi
private theorem group_08 (t : ℕ) (hlo : 53200 ≤ t) (hhi : t < 53600) : checkBlock15 t = true := by
  if h : t < 53240 then exact checkRange15_sound 53200 40 chunk_080 t hlo h
  else if h : t < 53280 then exact checkRange15_sound 53240 40 chunk_081 t (by omega) h
  else if h : t < 53320 then exact checkRange15_sound 53280 40 chunk_082 t (by omega) h
  else if h : t < 53360 then exact checkRange15_sound 53320 40 chunk_083 t (by omega) h
  else if h : t < 53400 then exact checkRange15_sound 53360 40 chunk_084 t (by omega) h
  else if h : t < 53440 then exact checkRange15_sound 53400 40 chunk_085 t (by omega) h
  else if h : t < 53480 then exact checkRange15_sound 53440 40 chunk_086 t (by omega) h
  else if h : t < 53520 then exact checkRange15_sound 53480 40 chunk_087 t (by omega) h
  else if h : t < 53560 then exact checkRange15_sound 53520 40 chunk_088 t (by omega) h
  else exact checkRange15_sound 53560 40 chunk_089 t (by omega) hhi
private theorem group_09 (t : ℕ) (hlo : 53600 ≤ t) (hhi : t < 54000) : checkBlock15 t = true := by
  if h : t < 53640 then exact checkRange15_sound 53600 40 chunk_090 t hlo h
  else if h : t < 53680 then exact checkRange15_sound 53640 40 chunk_091 t (by omega) h
  else if h : t < 53720 then exact checkRange15_sound 53680 40 chunk_092 t (by omega) h
  else if h : t < 53760 then exact checkRange15_sound 53720 40 chunk_093 t (by omega) h
  else if h : t < 53800 then exact checkRange15_sound 53760 40 chunk_094 t (by omega) h
  else if h : t < 53840 then exact checkRange15_sound 53800 40 chunk_095 t (by omega) h
  else if h : t < 53880 then exact checkRange15_sound 53840 40 chunk_096 t (by omega) h
  else if h : t < 53920 then exact checkRange15_sound 53880 40 chunk_097 t (by omega) h
  else if h : t < 53960 then exact checkRange15_sound 53920 40 chunk_098 t (by omega) h
  else exact checkRange15_sound 53960 40 chunk_099 t (by omega) hhi
private theorem group_10 (t : ℕ) (hlo : 54000 ≤ t) (hhi : t < 54400) : checkBlock15 t = true := by
  if h : t < 54040 then exact checkRange15_sound 54000 40 chunk_100 t hlo h
  else if h : t < 54080 then exact checkRange15_sound 54040 40 chunk_101 t (by omega) h
  else if h : t < 54120 then exact checkRange15_sound 54080 40 chunk_102 t (by omega) h
  else if h : t < 54160 then exact checkRange15_sound 54120 40 chunk_103 t (by omega) h
  else if h : t < 54200 then exact checkRange15_sound 54160 40 chunk_104 t (by omega) h
  else if h : t < 54240 then exact checkRange15_sound 54200 40 chunk_105 t (by omega) h
  else if h : t < 54280 then exact checkRange15_sound 54240 40 chunk_106 t (by omega) h
  else if h : t < 54320 then exact checkRange15_sound 54280 40 chunk_107 t (by omega) h
  else if h : t < 54360 then exact checkRange15_sound 54320 40 chunk_108 t (by omega) h
  else exact checkRange15_sound 54360 40 chunk_109 t (by omega) hhi
private theorem group_11 (t : ℕ) (hlo : 54400 ≤ t) (hhi : t < 54800) : checkBlock15 t = true := by
  if h : t < 54440 then exact checkRange15_sound 54400 40 chunk_110 t hlo h
  else if h : t < 54480 then exact checkRange15_sound 54440 40 chunk_111 t (by omega) h
  else if h : t < 54520 then exact checkRange15_sound 54480 40 chunk_112 t (by omega) h
  else if h : t < 54560 then exact checkRange15_sound 54520 40 chunk_113 t (by omega) h
  else if h : t < 54600 then exact checkRange15_sound 54560 40 chunk_114 t (by omega) h
  else if h : t < 54640 then exact checkRange15_sound 54600 40 chunk_115 t (by omega) h
  else if h : t < 54680 then exact checkRange15_sound 54640 40 chunk_116 t (by omega) h
  else if h : t < 54720 then exact checkRange15_sound 54680 40 chunk_117 t (by omega) h
  else if h : t < 54760 then exact checkRange15_sound 54720 40 chunk_118 t (by omega) h
  else exact checkRange15_sound 54760 40 chunk_119 t (by omega) hhi
private theorem group_12 (t : ℕ) (hlo : 54800 ≤ t) (hhi : t < 55200) : checkBlock15 t = true := by
  if h : t < 54840 then exact checkRange15_sound 54800 40 chunk_120 t hlo h
  else if h : t < 54880 then exact checkRange15_sound 54840 40 chunk_121 t (by omega) h
  else if h : t < 54920 then exact checkRange15_sound 54880 40 chunk_122 t (by omega) h
  else if h : t < 54960 then exact checkRange15_sound 54920 40 chunk_123 t (by omega) h
  else if h : t < 55000 then exact checkRange15_sound 54960 40 chunk_124 t (by omega) h
  else if h : t < 55040 then exact checkRange15_sound 55000 40 chunk_125 t (by omega) h
  else if h : t < 55080 then exact checkRange15_sound 55040 40 chunk_126 t (by omega) h
  else if h : t < 55120 then exact checkRange15_sound 55080 40 chunk_127 t (by omega) h
  else if h : t < 55160 then exact checkRange15_sound 55120 40 chunk_128 t (by omega) h
  else exact checkRange15_sound 55160 40 chunk_129 t (by omega) hhi
private theorem group_13 (t : ℕ) (hlo : 55200 ≤ t) (hhi : t < 55600) : checkBlock15 t = true := by
  if h : t < 55240 then exact checkRange15_sound 55200 40 chunk_130 t hlo h
  else if h : t < 55280 then exact checkRange15_sound 55240 40 chunk_131 t (by omega) h
  else if h : t < 55320 then exact checkRange15_sound 55280 40 chunk_132 t (by omega) h
  else if h : t < 55360 then exact checkRange15_sound 55320 40 chunk_133 t (by omega) h
  else if h : t < 55400 then exact checkRange15_sound 55360 40 chunk_134 t (by omega) h
  else if h : t < 55440 then exact checkRange15_sound 55400 40 chunk_135 t (by omega) h
  else if h : t < 55480 then exact checkRange15_sound 55440 40 chunk_136 t (by omega) h
  else if h : t < 55520 then exact checkRange15_sound 55480 40 chunk_137 t (by omega) h
  else if h : t < 55560 then exact checkRange15_sound 55520 40 chunk_138 t (by omega) h
  else exact checkRange15_sound 55560 40 chunk_139 t (by omega) hhi
private theorem group_14 (t : ℕ) (hlo : 55600 ≤ t) (hhi : t < 56000) : checkBlock15 t = true := by
  if h : t < 55640 then exact checkRange15_sound 55600 40 chunk_140 t hlo h
  else if h : t < 55680 then exact checkRange15_sound 55640 40 chunk_141 t (by omega) h
  else if h : t < 55720 then exact checkRange15_sound 55680 40 chunk_142 t (by omega) h
  else if h : t < 55760 then exact checkRange15_sound 55720 40 chunk_143 t (by omega) h
  else if h : t < 55800 then exact checkRange15_sound 55760 40 chunk_144 t (by omega) h
  else if h : t < 55840 then exact checkRange15_sound 55800 40 chunk_145 t (by omega) h
  else if h : t < 55880 then exact checkRange15_sound 55840 40 chunk_146 t (by omega) h
  else if h : t < 55920 then exact checkRange15_sound 55880 40 chunk_147 t (by omega) h
  else if h : t < 55960 then exact checkRange15_sound 55920 40 chunk_148 t (by omega) h
  else exact checkRange15_sound 55960 40 chunk_149 t (by omega) hhi
private theorem group_15 (t : ℕ) (hlo : 56000 ≤ t) (hhi : t < 56400) : checkBlock15 t = true := by
  if h : t < 56040 then exact checkRange15_sound 56000 40 chunk_150 t hlo h
  else if h : t < 56080 then exact checkRange15_sound 56040 40 chunk_151 t (by omega) h
  else if h : t < 56120 then exact checkRange15_sound 56080 40 chunk_152 t (by omega) h
  else if h : t < 56160 then exact checkRange15_sound 56120 40 chunk_153 t (by omega) h
  else if h : t < 56200 then exact checkRange15_sound 56160 40 chunk_154 t (by omega) h
  else if h : t < 56240 then exact checkRange15_sound 56200 40 chunk_155 t (by omega) h
  else if h : t < 56280 then exact checkRange15_sound 56240 40 chunk_156 t (by omega) h
  else if h : t < 56320 then exact checkRange15_sound 56280 40 chunk_157 t (by omega) h
  else if h : t < 56360 then exact checkRange15_sound 56320 40 chunk_158 t (by omega) h
  else exact checkRange15_sound 56360 40 chunk_159 t (by omega) hhi
private theorem group_16 (t : ℕ) (hlo : 56400 ≤ t) (hhi : t < 56800) : checkBlock15 t = true := by
  if h : t < 56440 then exact checkRange15_sound 56400 40 chunk_160 t hlo h
  else if h : t < 56480 then exact checkRange15_sound 56440 40 chunk_161 t (by omega) h
  else if h : t < 56520 then exact checkRange15_sound 56480 40 chunk_162 t (by omega) h
  else if h : t < 56560 then exact checkRange15_sound 56520 40 chunk_163 t (by omega) h
  else if h : t < 56600 then exact checkRange15_sound 56560 40 chunk_164 t (by omega) h
  else if h : t < 56640 then exact checkRange15_sound 56600 40 chunk_165 t (by omega) h
  else if h : t < 56680 then exact checkRange15_sound 56640 40 chunk_166 t (by omega) h
  else if h : t < 56720 then exact checkRange15_sound 56680 40 chunk_167 t (by omega) h
  else if h : t < 56760 then exact checkRange15_sound 56720 40 chunk_168 t (by omega) h
  else exact checkRange15_sound 56760 40 chunk_169 t (by omega) hhi
private theorem group_17 (t : ℕ) (hlo : 56800 ≤ t) (hhi : t < 57200) : checkBlock15 t = true := by
  if h : t < 56840 then exact checkRange15_sound 56800 40 chunk_170 t hlo h
  else if h : t < 56880 then exact checkRange15_sound 56840 40 chunk_171 t (by omega) h
  else if h : t < 56920 then exact checkRange15_sound 56880 40 chunk_172 t (by omega) h
  else if h : t < 56960 then exact checkRange15_sound 56920 40 chunk_173 t (by omega) h
  else if h : t < 57000 then exact checkRange15_sound 56960 40 chunk_174 t (by omega) h
  else if h : t < 57040 then exact checkRange15_sound 57000 40 chunk_175 t (by omega) h
  else if h : t < 57080 then exact checkRange15_sound 57040 40 chunk_176 t (by omega) h
  else if h : t < 57120 then exact checkRange15_sound 57080 40 chunk_177 t (by omega) h
  else if h : t < 57160 then exact checkRange15_sound 57120 40 chunk_178 t (by omega) h
  else exact checkRange15_sound 57160 40 chunk_179 t (by omega) hhi
private theorem group_18 (t : ℕ) (hlo : 57200 ≤ t) (hhi : t < 57600) : checkBlock15 t = true := by
  if h : t < 57240 then exact checkRange15_sound 57200 40 chunk_180 t hlo h
  else if h : t < 57280 then exact checkRange15_sound 57240 40 chunk_181 t (by omega) h
  else if h : t < 57320 then exact checkRange15_sound 57280 40 chunk_182 t (by omega) h
  else if h : t < 57360 then exact checkRange15_sound 57320 40 chunk_183 t (by omega) h
  else if h : t < 57400 then exact checkRange15_sound 57360 40 chunk_184 t (by omega) h
  else if h : t < 57440 then exact checkRange15_sound 57400 40 chunk_185 t (by omega) h
  else if h : t < 57480 then exact checkRange15_sound 57440 40 chunk_186 t (by omega) h
  else if h : t < 57520 then exact checkRange15_sound 57480 40 chunk_187 t (by omega) h
  else if h : t < 57560 then exact checkRange15_sound 57520 40 chunk_188 t (by omega) h
  else exact checkRange15_sound 57560 40 chunk_189 t (by omega) hhi
private theorem group_19 (t : ℕ) (hlo : 57600 ≤ t) (hhi : t < 58000) : checkBlock15 t = true := by
  if h : t < 57640 then exact checkRange15_sound 57600 40 chunk_190 t hlo h
  else if h : t < 57680 then exact checkRange15_sound 57640 40 chunk_191 t (by omega) h
  else if h : t < 57720 then exact checkRange15_sound 57680 40 chunk_192 t (by omega) h
  else if h : t < 57760 then exact checkRange15_sound 57720 40 chunk_193 t (by omega) h
  else if h : t < 57800 then exact checkRange15_sound 57760 40 chunk_194 t (by omega) h
  else if h : t < 57840 then exact checkRange15_sound 57800 40 chunk_195 t (by omega) h
  else if h : t < 57880 then exact checkRange15_sound 57840 40 chunk_196 t (by omega) h
  else if h : t < 57920 then exact checkRange15_sound 57880 40 chunk_197 t (by omega) h
  else if h : t < 57960 then exact checkRange15_sound 57920 40 chunk_198 t (by omega) h
  else exact checkRange15_sound 57960 40 chunk_199 t (by omega) hhi
private theorem group_20 (t : ℕ) (hlo : 58000 ≤ t) (hhi : t < 58400) : checkBlock15 t = true := by
  if h : t < 58040 then exact checkRange15_sound 58000 40 chunk_200 t hlo h
  else if h : t < 58080 then exact checkRange15_sound 58040 40 chunk_201 t (by omega) h
  else if h : t < 58120 then exact checkRange15_sound 58080 40 chunk_202 t (by omega) h
  else if h : t < 58160 then exact checkRange15_sound 58120 40 chunk_203 t (by omega) h
  else if h : t < 58200 then exact checkRange15_sound 58160 40 chunk_204 t (by omega) h
  else if h : t < 58240 then exact checkRange15_sound 58200 40 chunk_205 t (by omega) h
  else if h : t < 58280 then exact checkRange15_sound 58240 40 chunk_206 t (by omega) h
  else if h : t < 58320 then exact checkRange15_sound 58280 40 chunk_207 t (by omega) h
  else if h : t < 58360 then exact checkRange15_sound 58320 40 chunk_208 t (by omega) h
  else exact checkRange15_sound 58360 40 chunk_209 t (by omega) hhi
private theorem group_21 (t : ℕ) (hlo : 58400 ≤ t) (hhi : t < 58800) : checkBlock15 t = true := by
  if h : t < 58440 then exact checkRange15_sound 58400 40 chunk_210 t hlo h
  else if h : t < 58480 then exact checkRange15_sound 58440 40 chunk_211 t (by omega) h
  else if h : t < 58520 then exact checkRange15_sound 58480 40 chunk_212 t (by omega) h
  else if h : t < 58560 then exact checkRange15_sound 58520 40 chunk_213 t (by omega) h
  else if h : t < 58600 then exact checkRange15_sound 58560 40 chunk_214 t (by omega) h
  else if h : t < 58640 then exact checkRange15_sound 58600 40 chunk_215 t (by omega) h
  else if h : t < 58680 then exact checkRange15_sound 58640 40 chunk_216 t (by omega) h
  else if h : t < 58720 then exact checkRange15_sound 58680 40 chunk_217 t (by omega) h
  else if h : t < 58760 then exact checkRange15_sound 58720 40 chunk_218 t (by omega) h
  else exact checkRange15_sound 58760 40 chunk_219 t (by omega) hhi
private theorem group_22 (t : ℕ) (hlo : 58800 ≤ t) (hhi : t < 59200) : checkBlock15 t = true := by
  if h : t < 58840 then exact checkRange15_sound 58800 40 chunk_220 t hlo h
  else if h : t < 58880 then exact checkRange15_sound 58840 40 chunk_221 t (by omega) h
  else if h : t < 58920 then exact checkRange15_sound 58880 40 chunk_222 t (by omega) h
  else if h : t < 58960 then exact checkRange15_sound 58920 40 chunk_223 t (by omega) h
  else if h : t < 59000 then exact checkRange15_sound 58960 40 chunk_224 t (by omega) h
  else if h : t < 59040 then exact checkRange15_sound 59000 40 chunk_225 t (by omega) h
  else if h : t < 59080 then exact checkRange15_sound 59040 40 chunk_226 t (by omega) h
  else if h : t < 59120 then exact checkRange15_sound 59080 40 chunk_227 t (by omega) h
  else if h : t < 59160 then exact checkRange15_sound 59120 40 chunk_228 t (by omega) h
  else exact checkRange15_sound 59160 40 chunk_229 t (by omega) hhi
private theorem group_23 (t : ℕ) (hlo : 59200 ≤ t) (hhi : t < 59600) : checkBlock15 t = true := by
  if h : t < 59240 then exact checkRange15_sound 59200 40 chunk_230 t hlo h
  else if h : t < 59280 then exact checkRange15_sound 59240 40 chunk_231 t (by omega) h
  else if h : t < 59320 then exact checkRange15_sound 59280 40 chunk_232 t (by omega) h
  else if h : t < 59360 then exact checkRange15_sound 59320 40 chunk_233 t (by omega) h
  else if h : t < 59400 then exact checkRange15_sound 59360 40 chunk_234 t (by omega) h
  else if h : t < 59440 then exact checkRange15_sound 59400 40 chunk_235 t (by omega) h
  else if h : t < 59480 then exact checkRange15_sound 59440 40 chunk_236 t (by omega) h
  else if h : t < 59520 then exact checkRange15_sound 59480 40 chunk_237 t (by omega) h
  else if h : t < 59560 then exact checkRange15_sound 59520 40 chunk_238 t (by omega) h
  else exact checkRange15_sound 59560 40 chunk_239 t (by omega) hhi
private theorem group_24 (t : ℕ) (hlo : 59600 ≤ t) (hhi : t < 60000) : checkBlock15 t = true := by
  if h : t < 59640 then exact checkRange15_sound 59600 40 chunk_240 t hlo h
  else if h : t < 59680 then exact checkRange15_sound 59640 40 chunk_241 t (by omega) h
  else if h : t < 59720 then exact checkRange15_sound 59680 40 chunk_242 t (by omega) h
  else if h : t < 59760 then exact checkRange15_sound 59720 40 chunk_243 t (by omega) h
  else if h : t < 59800 then exact checkRange15_sound 59760 40 chunk_244 t (by omega) h
  else if h : t < 59840 then exact checkRange15_sound 59800 40 chunk_245 t (by omega) h
  else if h : t < 59880 then exact checkRange15_sound 59840 40 chunk_246 t (by omega) h
  else if h : t < 59920 then exact checkRange15_sound 59880 40 chunk_247 t (by omega) h
  else if h : t < 59960 then exact checkRange15_sound 59920 40 chunk_248 t (by omega) h
  else exact checkRange15_sound 59960 40 chunk_249 t (by omega) hhi

private theorem super_0 (t : ℕ) (hlo : 50000 ≤ t) (hhi : t < 53600) : checkBlock15 t = true := by
  if h : t < 50400 then exact group_00 t hlo h
  else if h : t < 50800 then exact group_01 t (by omega) h
  else if h : t < 51200 then exact group_02 t (by omega) h
  else if h : t < 51600 then exact group_03 t (by omega) h
  else if h : t < 52000 then exact group_04 t (by omega) h
  else if h : t < 52400 then exact group_05 t (by omega) h
  else if h : t < 52800 then exact group_06 t (by omega) h
  else if h : t < 53200 then exact group_07 t (by omega) h
  else exact group_08 t (by omega) hhi
private theorem super_1 (t : ℕ) (hlo : 53600 ≤ t) (hhi : t < 56800) : checkBlock15 t = true := by
  if h : t < 54000 then exact group_09 t hlo h
  else if h : t < 54400 then exact group_10 t (by omega) h
  else if h : t < 54800 then exact group_11 t (by omega) h
  else if h : t < 55200 then exact group_12 t (by omega) h
  else if h : t < 55600 then exact group_13 t (by omega) h
  else if h : t < 56000 then exact group_14 t (by omega) h
  else if h : t < 56400 then exact group_15 t (by omega) h
  else exact group_16 t (by omega) hhi
private theorem super_2 (t : ℕ) (hlo : 56800 ≤ t) (hhi : t < 60000) : checkBlock15 t = true := by
  if h : t < 57200 then exact group_17 t hlo h
  else if h : t < 57600 then exact group_18 t (by omega) h
  else if h : t < 58000 then exact group_19 t (by omega) h
  else if h : t < 58400 then exact group_20 t (by omega) h
  else if h : t < 58800 then exact group_21 t (by omega) h
  else if h : t < 59200 then exact group_22 t (by omega) h
  else if h : t < 59600 then exact group_23 t (by omega) h
  else exact group_24 t (by omega) hhi

private theorem checkBlock15_all (t : ℕ) (hlo : 50000 ≤ t) (hhi : t < 60000) : checkBlock15 t = true := by
  if h : t < 53600 then exact super_0 t hlo h
  else if h : t < 56800 then exact super_1 t (by omega) h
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

end OMA.P_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1

open OMA.P_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
