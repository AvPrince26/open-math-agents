import OMAReductions.R_oeis_a141406_R2_H3_R1

namespace OMA.OEIS_A141406_R2_H3_R1_H1

open Finset Real

/-! ### Part 1: Bitmask Sieve of Eratosthenes on [0, 60000) -/

private def geomMask (p k : ℕ) : ℕ :=
  (2 ^ (k * p) - 1) / (2 ^ p - 1)

private def multMask (N p : ℕ) : ℕ :=
  let k := (N - 1) / p
  if k < 2 then 0 else geomMask p (k - 1) * 2 ^ (2 * p)

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
   83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
   179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241]

private def compMask (N : ℕ) : ℕ :=
  smallPrimes.foldl (fun acc p => acc ||| multMask N p) 3

private def primeMask (N : ℕ) : ℕ :=
  (2 ^ N - 1) ^^^ (compMask N &&& (2 ^ N - 1))

private lemma geomMask_zero (p : ℕ) : geomMask p 0 = 0 := by
  simp [geomMask]

private lemma geomMask_succ {p : ℕ} (hp : 0 < p) (k : ℕ) :
    geomMask p (k + 1) = geomMask p k + 2 ^ (k * p) := by
  unfold geomMask
  have h2p : 2 ≤ 2 ^ p := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp
  have hd : 0 < 2 ^ p - 1 := by omega
  have h1 : 1 ≤ 2 ^ (k * p) := Nat.one_le_pow _ _ (by decide)
  have hpow : 2 ^ ((k + 1) * p) = 2 ^ p * 2 ^ (k * p) := by
    rw [Nat.add_mul, Nat.one_mul, pow_add, Nat.mul_comm]
  have hsplit : 2 ^ ((k + 1) * p) - 1 = (2 ^ (k * p) - 1) + (2 ^ p - 1) * 2 ^ (k * p) := by
    have hmul : (2 ^ p - 1) * 2 ^ (k * p) = 2 ^ p * 2 ^ (k * p) - 2 ^ (k * p) := by
      rw [Nat.sub_mul, Nat.one_mul]
    have hle : 2 ^ (k * p) ≤ 2 ^ p * 2 ^ (k * p) :=
      Nat.le_mul_of_pos_left _ (by omega)
    rw [hpow, hmul]
    omega
  rw [hsplit, Nat.add_mul_div_left _ _ hd]

private lemma geomMask_lt {p : ℕ} (hp : 0 < p) (k : ℕ) :
    geomMask p k < 2 ^ (k * p) := by
  induction k with
  | zero => simp [geomMask]
  | succ n ih =>
    rw [geomMask_succ hp]
    have hle : 2 ^ (n * p + 1) ≤ 2 ^ ((n + 1) * p) :=
      Nat.pow_le_pow_right (by decide) (by rw [Nat.add_mul, Nat.one_mul]; omega)
    rw [pow_succ] at hle
    omega

private lemma testBit_add_mul_two_pow {a b s m : ℕ} (ha : a < 2 ^ s) :
    (a + 2 ^ s * b).testBit m = if m < s then a.testBit m else b.testBit (m - s) := by
  split_ifs with hms
  · have hs : 2 ^ s = 2 ^ m * (2 * 2 ^ (s - m - 1)) := by
      rw [← pow_succ', ← pow_add]
      congr 1; omega
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    rw [hs, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos m)]
    have hmod : (1 &&& (a / 2 ^ m + 2 * 2 ^ (s - m - 1) * b)) = (1 &&& (a / 2 ^ m)) := by
      rw [Nat.and_comm 1, Nat.and_comm 1 (a / 2 ^ m), Nat.and_one_is_mod, Nat.and_one_is_mod,
        Nat.mul_assoc, Nat.add_mul_mod_self_left]
    rw [hmod]
  · have hm : 2 ^ m = 2 ^ s * 2 ^ (m - s) := by
      rw [← pow_add]; congr 1; omega
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    rw [hm, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos s),
      Nat.div_eq_of_lt ha, Nat.zero_add]

private lemma testBit_add_two_pow_of_lt {x r m : ℕ} (hx : x < 2 ^ r) :
    (x + 2 ^ r).testBit m = (x.testBit m || decide (m = r)) := by
  have h := testBit_add_mul_two_pow (b := 1) (m := m) hx
  rw [Nat.mul_one] at h
  rw [h]
  split_ifs with hlt
  · have hne : m ≠ r := by omega
    simp [hne]
  · have h1 : x.testBit m = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [h1, Bool.false_or]
    by_cases heq : m = r
    · subst heq; simp
    · have hgt : 0 < m - r := by omega
      have h2 : (1 : ℕ).testBit (m - r) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) hgt))
      simp [heq, h2]

private lemma geomMask_testBit {p : ℕ} (hp : 0 < p) (k m : ℕ) :
    (geomMask p k).testBit m = decide (m % p = 0 ∧ m < k * p) := by
  induction k with
  | zero => simp [geomMask]
  | succ n ih =>
    rw [geomMask_succ hp, testBit_add_two_pow_of_lt (geomMask_lt hp n), ih]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro (⟨hmod, hlt⟩ | rfl)
      · exact ⟨hmod, lt_of_lt_of_le hlt (Nat.mul_le_mul_right p (Nat.le_succ n))⟩
      · exact ⟨Nat.mul_mod_left n p, by rw [Nat.add_mul, Nat.one_mul]; omega⟩
    · rintro ⟨hmod, hlt⟩
      have hdiv : m = p * (m / p) := by
        have := Nat.div_add_mod m p
        omega
      have hq : m / p < n + 1 := by
        have : p * (m / p) < p * (n + 1) := by rw [← hdiv, Nat.mul_comm]; exact hlt
        exact Nat.lt_of_mul_lt_mul_left this
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hq) with hlt' | heq
      · left; exact ⟨hmod, by rw [hdiv, Nat.mul_comm]; exact Nat.mul_lt_mul_of_pos_right hlt' hp⟩
      · right; rw [hdiv, heq, Nat.mul_comm]

private lemma multMask_testBit {N p m : ℕ} (hp : 2 ≤ p) (hm : m < N) :
    (multMask N p).testBit m = true ↔ p ∣ m ∧ 2 * p ≤ m := by
  unfold multMask
  dsimp only
  split_ifs with hk
  · simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff, not_and]
    intro _ h2p
    have hdiv : 2 ≤ (N - 1) / p := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    omega
  · rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
    rw [geomMask_testBit (by omega)]
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨h2p, hmod, _⟩
      refine ⟨Nat.dvd_of_mod_eq_zero ?_, h2p⟩
      have heq : m = (m - 2 * p) + 2 * p := by omega
      rw [heq, Nat.add_mul_mod_self_right, hmod]
    · rintro ⟨hdvd, h2p⟩
      obtain ⟨q, rfl⟩ := hdvd
      have hq2 : 2 ≤ q := by nlinarith
      have hqle : q ≤ (N - 1) / p := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; omega)
      refine ⟨h2p, ?_, ?_⟩
      · have hsub : p * q - 2 * p = (q - 2) * p := by
          rw [Nat.sub_mul, Nat.mul_comm]
        rw [hsub, Nat.mul_mod_left]
      · have hsub : p * q - 2 * p = (q - 2) * p := by
          rw [Nat.sub_mul, Nat.mul_comm]
        rw [hsub]
        exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)

private lemma foldl_lor_testBit (L : List ℕ) (f : ℕ → ℕ) (init m : ℕ) :
    (L.foldl (fun acc p => acc ||| f p) init).testBit m =
      (init.testBit m || L.any (fun p => (f p).testBit m)) := by
  induction L generalizing init with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, List.any_cons, ih, Nat.testBit_or, Bool.or_assoc]

private lemma smallPrimes_prime : ∀ p ∈ smallPrimes, p.Prime := by
  decide +kernel

private lemma smallPrimes_of_lt {p : ℕ} (hp : p < 245) (hpr : p.Prime) : p ∈ smallPrimes := by
  have hall : ∀ q : Fin 245, q.1.Prime → q.1 ∈ smallPrimes := by decide +kernel
  exact hall ⟨p, hp⟩ hpr

private lemma primeMask_testBit_iff {m : ℕ} (hm : m < 60000) :
    (primeMask 60000).testBit m = true ↔ m.Prime := by
  unfold primeMask
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  simp only [hm, decide_true, Bool.and_true, Bool.true_xor, Bool.not_eq_true']
  have hiff : (compMask 60000).testBit m = true ↔ ¬ m.Prime := by
    unfold compMask
    rw [foldl_lor_testBit]
    simp only [Bool.or_eq_true, List.any_eq_true]
    have h3 : (3 : ℕ).testBit m = true ↔ m < 2 := by
      rcases m with _ | _ | m'
      · decide
      · decide
      · have hlt : (3 : ℕ) < 2 ^ (m' + 2) :=
          lt_of_lt_of_le (by decide : 3 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
        simp [Nat.testBit_lt_two_pow hlt]
    rw [h3]
    constructor
    · rintro (h2 | ⟨p, hp, hbit⟩)
      · intro hpr; have := hpr.two_le; omega
      · have hprp := smallPrimes_prime p hp
        obtain ⟨hdvd, h2p⟩ := (multMask_testBit hprp.two_le hm).mp hbit
        intro hprm
        rcases hprm.eq_one_or_self_of_dvd p hdvd with h1 | hself
        · have := hprp.two_le; omega
        · have := hprp.two_le; omega
    · intro hnot
      by_cases h2 : m < 2
      · exact Or.inl h2
      · right
        have hm2 : 2 ≤ m := by omega
        let p := m.minFac
        have hprp : p.Prime := Nat.minFac_prime (by omega)
        have hdvd : p ∣ m := Nat.minFac_dvd m
        have hne : p ≠ m := fun heq => hnot (heq ▸ hprp)
        have hq_pos : 0 < m / p := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hprp.pos
        have hq_ne1 : m / p ≠ 1 := by
          intro hq1
          have := Nat.mul_div_cancel' hdvd
          rw [hq1, Nat.mul_one] at this
          exact hne this
        have hpleq : p ≤ m / p := Nat.minFac_le_of_dvd (by omega) (Nat.div_dvd_of_dvd hdvd)
        have hpsq : p * p ≤ m := by
          calc p * p ≤ p * (m / p) := Nat.mul_le_mul_left p hpleq
            _ = m := Nat.mul_div_cancel' hdvd
        have hplt : p < 245 := by nlinarith
        have hpmem : p ∈ smallPrimes := smallPrimes_of_lt hplt hprp
        refine ⟨p, hpmem, (multMask_testBit hprp.two_le hm).mpr ⟨hdvd, ?_⟩⟩
        have := hprp.two_le
        nlinarith
  cases hc : (compMask 60000).testBit m
  · simp only [true_iff]
    by_contra hnot
    have := hiff.mpr hnot
    rw [hc] at this
    exact Bool.false_ne_true this
  · simp only [Bool.true_eq_false, false_iff]
    exact hiff.mp hc

/-! ### Part 2: SWAR Popcount Correctness -/

private def blockMask (w k : ℕ) : ℕ :=
  (2 ^ (2 * k * w) - 1) / (2 ^ w + 1)

private def chunk (x w i : ℕ) : ℕ :=
  (x / 2 ^ (i * w)) % 2 ^ w

private def chunkSum (x w n : ℕ) : ℕ :=
  ∑ i ∈ range n, chunk x w i

private def swarPopcountWith (m1 m2 m4 m8 x : ℕ) : ℕ :=
  let x1 := (x &&& m1) + ((x / 2) &&& m1)
  let x2 := (x1 &&& m2) + ((x1 / 4) &&& m2)
  let x4 := (x2 &&& m4) + ((x2 / 16) &&& m4)
  let x8 := (x4 &&& m8) + ((x4 / 256) &&& m8)
  x8 % 65535

private lemma blockMask_mul_eq (w k : ℕ) :
    (2 ^ w + 1) * blockMask w k = 2 ^ (2 * k * w) - 1 := by
  induction k with
  | zero => simp [blockMask]
  | succ n ih =>
    have hpow : 2 ^ (2 * (n + 1) * w) = 2 ^ (2 * w) * 2 ^ (2 * n * w) := by
      rw [← pow_add]; congr 1; ring
    have h2w : 2 ^ (2 * w) = (2 ^ w) * (2 ^ w) := by
      rw [← pow_add]; congr 1; ring
    have h1 : 1 ≤ 2 ^ w := Nat.one_le_pow _ _ (by decide)
    have h2 : 1 ≤ 2 ^ (2 * n * w) := Nat.one_le_pow _ _ (by decide)
    have h3 : 1 ≤ 2 ^ (2 * w) := Nat.one_le_pow _ _ (by decide)
    have hdiff : (2 ^ w + 1) * (2 ^ w - 1) = 2 ^ (2 * w) - 1 := by
      rw [Nat.mul_sub, Nat.mul_one, Nat.add_mul, Nat.one_mul, ← h2w]
      omega
    have hid : (2 ^ w + 1) * ((2 ^ w - 1) + 2 ^ (2 * w) * blockMask w n) =
        2 ^ (2 * (n + 1) * w) - 1 := by
      rw [Nat.mul_add, hdiff, ← Nat.mul_assoc, Nat.mul_comm (2 ^ w + 1) (2 ^ (2 * w)),
        Nat.mul_assoc, ih, Nat.mul_sub, Nat.mul_one, ← hpow]
      have hle : 2 ^ (2 * w) ≤ 2 ^ (2 * (n + 1) * w) := by
        rw [hpow]; exact Nat.le_mul_of_pos_right _ (by omega)
      omega
    unfold blockMask
    rw [← hid, Nat.mul_div_cancel_left _ (by positivity)]

private lemma blockMask_succ (w k : ℕ) :
    blockMask w (k + 1) = (2 ^ w - 1) + 2 ^ (2 * w) * blockMask w k := by
  have hd : 0 < 2 ^ w + 1 := by positivity
  apply Nat.eq_of_mul_eq_mul_left hd
  have hpow : 2 ^ (2 * (k + 1) * w) = 2 ^ (2 * w) * 2 ^ (2 * k * w) := by
    rw [← pow_add]; congr 1; ring
  have h2w : 2 ^ (2 * w) = 2 ^ w * 2 ^ w := by rw [← pow_add]; congr 1; ring
  have h1 : 1 ≤ 2 ^ w := Nat.one_le_pow _ _ (by decide)
  have h2 : 1 ≤ 2 ^ (2 * k * w) := Nat.one_le_pow _ _ (by decide)
  have h3 : 1 ≤ 2 ^ (2 * w) := Nat.one_le_pow _ _ (by decide)
  have hdiff : (2 ^ w + 1) * (2 ^ w - 1) = 2 ^ (2 * w) - 1 := by
    rw [Nat.mul_sub, Nat.mul_one, Nat.add_mul, Nat.one_mul, ← h2w]; omega
  rw [blockMask_mul_eq, Nat.mul_add (2 ^ w + 1), hdiff, ← Nat.mul_assoc,
    Nat.mul_comm (2 ^ w + 1) (2 ^ (2 * w)), Nat.mul_assoc (2 ^ (2 * w)) (2 ^ w + 1),
    blockMask_mul_eq, Nat.mul_sub, Nat.mul_one, ← hpow]
  have hle : 2 ^ (2 * w) ≤ 2 ^ (2 * (k + 1) * w) := by
    rw [hpow]; exact Nat.le_mul_of_pos_right _ (by omega)
  omega

private lemma land_split {a b c d s : ℕ} (ha : a < 2 ^ s) (hc : c < 2 ^ s) :
    (a + 2 ^ s * b) &&& (c + 2 ^ s * d) = (a &&& c) + 2 ^ s * (b &&& d) := by
  have hac : a &&& c < 2 ^ s := Nat.and_comm c a ▸ Nat.and_lt_two_pow c ha
  apply Nat.eq_of_testBit_eq
  intro m
  rw [Nat.testBit_and, testBit_add_mul_two_pow ha, testBit_add_mul_two_pow hc,
    testBit_add_mul_two_pow hac]
  split_ifs
  · rw [Nat.testBit_and]
  · rw [Nat.testBit_and]

private lemma chunk_div_two_pow (x w r i : ℕ) :
    chunk (x / 2 ^ (r * w)) w i = chunk x w (i + r) := by
  unfold chunk
  rw [Nat.div_div_eq_div_mul, ← pow_add]
  congr 2; ring

private lemma swar_step {w k B x : ℕ} (hw : 0 < w) (hx : x < 2 ^ (2 * k * w))
    (hB : ∀ i < 2 * k, chunk x w i ≤ B) (hno : 2 * B < 2 ^ (2 * w)) :
    let M := blockMask w k
    let y := (x &&& M) + ((x / 2 ^ w) &&& M)
    y < 2 ^ (2 * k * w) ∧ ∀ i < k, chunk y (2 * w) i = chunk x w (2 * i) + chunk x w (2 * i + 1) := by
  induction k generalizing x with
  | zero =>
    have hx0 : x = 0 := by simpa using hx
    subst hx0
    simp [blockMask]
  | succ n ih =>
    intro M y
    have hpow2 : 2 ^ (2 * (n + 1) * w) = 2 ^ (2 * w) * 2 ^ (2 * n * w) := by
      rw [← pow_add]; congr 1; ring
    have h2w_sq : 2 ^ (2 * w) = 2 ^ w * 2 ^ w := by rw [← pow_add]; congr 1; ring
    let xlo := x % 2 ^ (2 * w)
    let xhi := x / 2 ^ (2 * w)
    have hxlo_lt : xlo < 2 ^ (2 * w) := Nat.mod_lt x (Nat.two_pow_pos _)
    have hxhi_lt : xhi < 2 ^ (2 * n * w) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← hpow2]
      exact hx
    have hx_split : x = xlo + 2 ^ (2 * w) * xhi := (Nat.mod_add_div x (2 ^ (2 * w))).symm
    have hchunk_hi : ∀ i, chunk xhi w i = chunk x w (i + 2) := fun i => chunk_div_two_pow x w 2 i
    have hB_hi : ∀ i < 2 * n, chunk xhi w i ≤ B := by
      intro i hi; rw [hchunk_hi]; exact hB (i + 2) (by omega)
    obtain ⟨hyhi_lt, hyhi_chunk⟩ := ih hxhi_lt hB_hi
    have hmask_lt : 2 ^ w - 1 < 2 ^ (2 * w) := by
      have : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by decide) (by omega)
      have : 1 ≤ 2 ^ w := Nat.one_le_pow _ _ (by decide)
      omega
    have hM : M = (2 ^ w - 1) + 2 ^ (2 * w) * blockMask w n := blockMask_succ w n
    have hpart1 : x &&& M = xlo % 2 ^ w + 2 ^ (2 * w) * (xhi &&& blockMask w n) := by
      rw [hx_split, hM, land_split hxlo_lt hmask_lt, Nat.and_two_pow_sub_one_eq_mod]
    have hdiv_split : x / 2 ^ w =
        (xlo / 2 ^ w + 2 ^ w * (xhi % 2 ^ w)) + 2 ^ (2 * w) * (xhi / 2 ^ w) := by
      have h1 : x / 2 ^ w = xlo / 2 ^ w + 2 ^ w * xhi := by
        conv_lhs => rw [hx_split, h2w_sq, Nat.mul_assoc]
        rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos w)]
      have h2 : xhi = xhi % 2 ^ w + 2 ^ w * (xhi / 2 ^ w) := (Nat.mod_add_div xhi (2 ^ w)).symm
      rw [h1]
      conv_lhs => rw [h2]
      rw [Nat.mul_add, ← Nat.mul_assoc, ← h2w_sq, ← Nat.add_assoc]
    have hmid_lt : xlo / 2 ^ w + 2 ^ w * (xhi % 2 ^ w) < 2 ^ (2 * w) := by
      have ha : xlo / 2 ^ w < 2 ^ w := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w), ← h2w_sq]; exact hxlo_lt
      have hb : xhi % 2 ^ w + 1 ≤ 2 ^ w := Nat.mod_lt xhi (Nat.two_pow_pos w)
      calc xlo / 2 ^ w + 2 ^ w * (xhi % 2 ^ w)
        _ < 2 ^ w + 2 ^ w * (xhi % 2 ^ w) := Nat.add_lt_add_right ha _
        _ = 2 ^ w * (xhi % 2 ^ w + 1) := by ring
        _ ≤ 2 ^ w * 2 ^ w := Nat.mul_le_mul_left _ hb
        _ = 2 ^ (2 * w) := h2w_sq.symm
    have hmid_mod : (xlo / 2 ^ w + 2 ^ w * (xhi % 2 ^ w)) % 2 ^ w = xlo / 2 ^ w := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w), ← h2w_sq]; exact hxlo_lt
    have hpart2 : (x / 2 ^ w) &&& M = xlo / 2 ^ w + 2 ^ (2 * w) * ((xhi / 2 ^ w) &&& blockMask w n) := by
      rw [hdiv_split, hM, land_split hmid_lt hmask_lt, Nat.and_two_pow_sub_one_eq_mod, hmid_mod]
    let yhi := (xhi &&& blockMask w n) + ((xhi / 2 ^ w) &&& blockMask w n)
    have hy_split : y = (xlo % 2 ^ w + xlo / 2 ^ w) + 2 ^ (2 * w) * yhi := by
      change (x &&& M) + ((x / 2 ^ w) &&& M) = _
      rw [hpart1, hpart2]
      dsimp only [yhi]
      ring
    have hc0_eq : xlo % 2 ^ w = chunk x w 0 := by
      unfold chunk
      simp only [Nat.zero_mul, pow_zero, Nat.div_one]
      dsimp only [xlo]
      rw [h2w_sq, Nat.mod_mul_left_mod]
    have hc1_eq : xlo / 2 ^ w = chunk x w 1 := by
      unfold chunk
      simp only [Nat.one_mul]
      dsimp only [xlo]
      rw [h2w_sq, Nat.mod_mul_right_div_self]
    have hlow_lt : xlo % 2 ^ w + xlo / 2 ^ w < 2 ^ (2 * w) := by
      rw [hc0_eq, hc1_eq]
      have h0 := hB 0 (by omega)
      have h1 := hB 1 (by omega)
      omega
    refine ⟨?_, ?_⟩
    · have hyhi' : yhi + 1 ≤ 2 ^ (2 * n * w) := hyhi_lt
      calc y = xlo % 2 ^ w + xlo / 2 ^ w + 2 ^ (2 * w) * yhi := hy_split
        _ < 2 ^ (2 * w) + 2 ^ (2 * w) * yhi := Nat.add_lt_add_right hlow_lt _
        _ = 2 ^ (2 * w) * (yhi + 1) := by ring
        _ ≤ 2 ^ (2 * w) * 2 ^ (2 * n * w) := Nat.mul_le_mul_left _ hyhi'
        _ = 2 ^ (2 * (n + 1) * w) := hpow2.symm
    · intro i hi
      cases i with
      | zero =>
        change (y / 2 ^ (0 * (2 * w))) % 2 ^ (2 * w) = chunk x w (2 * 0) + chunk x w (2 * 0 + 1)
        simp only [Nat.zero_mul, pow_zero, Nat.div_one, Nat.mul_zero, Nat.zero_add]
        rw [hy_split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlow_lt, hc0_eq, hc1_eq]
      | succ i' =>
        have hdiv_y : y / 2 ^ (2 * w) = yhi := by
          rw [hy_split, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
            Nat.div_eq_of_lt hlow_lt, Nat.zero_add]
        have hci : chunk y (2 * w) (i' + 1) = chunk yhi (2 * w) i' := by
          rw [← hdiv_y]
          simpa only [Nat.one_mul] using (chunk_div_two_pow y (2 * w) 1 i').symm
        rw [hci, hyhi_chunk i' (by omega), hchunk_hi, hchunk_hi]
        rw [show 2 * i' + 2 = 2 * (i' + 1) by omega,
          show 2 * i' + 1 + 2 = 2 * (i' + 1) + 1 by omega]

private lemma chunkSum_swar_eq {x y w k : ℕ}
    (h : ∀ i < k, chunk y (2 * w) i = chunk x w (2 * i) + chunk x w (2 * i + 1)) :
    chunkSum y (2 * w) k = chunkSum x w (2 * k) := by
  induction k with
  | zero => simp [chunkSum]
  | succ n ih =>
    unfold chunkSum
    rw [sum_range_succ, show 2 * (n + 1) = 2 * n + 1 + 1 by omega, sum_range_succ, sum_range_succ]
    have hih := ih (fun i hi => h i (by omega))
    unfold chunkSum at hih
    rw [hih, h n (Nat.lt_succ_self n), Nat.add_assoc]

private lemma mod_two_pow_sub_one_eq_chunkSum_mod {w k y : ℕ} (hw : 2 ≤ w)
    (hy : y < 2 ^ (k * w)) :
    y % (2 ^ w - 1) = chunkSum y w k % (2 ^ w - 1) := by
  induction k generalizing y with
  | zero =>
    have hy0 : y = 0 := by simpa using hy
    subst hy0; simp [chunkSum]
  | succ n ih =>
    have hpow : 2 ^ ((n + 1) * w) = 2 ^ w * 2 ^ (n * w) := by
      rw [← pow_add]; congr 1; ring
    have hhi_lt : y / 2 ^ w < 2 ^ (n * w) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w), Nat.mul_comm, ← hpow]; exact hy
    have h2w_gt : 2 < 2 ^ w := by
      calc 2 < 4 := by decide
        _ = 2 ^ 2 := by decide
        _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
    have h2w_mod : 2 ^ w % (2 ^ w - 1) = 1 := by
      nth_rw 1 [show 2 ^ w = (2 ^ w - 1) + 1 by omega]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hsum_split : chunkSum y w (n + 1) = y % 2 ^ w + chunkSum (y / 2 ^ w) w n := by
      unfold chunkSum
      rw [sum_range_succ']
      have h0 : chunk y w 0 = y % 2 ^ w := by simp [chunk]
      have hshift : ∀ i ∈ range n, chunk y w (i + 1) = chunk (y / 2 ^ w) w i := by
        intro i _; simpa only [Nat.one_mul] using (chunk_div_two_pow y w 1 i).symm
      rw [h0, sum_congr rfl hshift, Nat.add_comm]
    conv_lhs => rw [← Nat.mod_add_div y (2 ^ w)]
    rw [Nat.add_mod, Nat.mul_mod, h2w_mod, Nat.one_mul, Nat.mod_mod, ih hhi_lt,
      ← Nat.add_mod, hsum_split]

private lemma chunkSum_one_eq_count (x n : ℕ) :
    chunkSum x 1 n = Nat.count (fun i => x.testBit i) n := by
  induction n with
  | zero => simp [chunkSum]
  | succ k ih =>
    unfold chunkSum at ih ⊢
    rw [sum_range_succ, Nat.count_succ, ih]
    have hbit : chunk x 1 k = if x.testBit k then 1 else 0 := by
      unfold chunk
      simp only [Nat.mul_one, pow_one, Nat.testBit, Nat.shiftRight_eq_div_pow]
      rw [Nat.and_comm 1, Nat.and_one_is_mod]
      have hlt : (x / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
      have hcases : (x / 2 ^ k) % 2 = 0 ∨ (x / 2 ^ k) % 2 = 1 := by omega
      rcases hcases with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hbit]

private lemma swarPopcount_eq_count {x : ℕ} (hx : x < 2 ^ 60000) :
    swarPopcountWith (blockMask 1 30000) (blockMask 2 15000)
      (blockMask 4 7500) (blockMask 8 3750) x =
      Nat.count (fun i => x.testBit i) 60000 := by
  unfold swarPopcountWith
  set x1 := (x &&& blockMask 1 30000) + ((x / 2 ^ 1) &&& blockMask 1 30000)
  set x2 := (x1 &&& blockMask 2 15000) + ((x1 / 2 ^ 2) &&& blockMask 2 15000)
  set x4 := (x2 &&& blockMask 4 7500) + ((x2 / 2 ^ 4) &&& blockMask 4 7500)
  set x8 := (x4 &&& blockMask 8 3750) + ((x4 / 2 ^ 8) &&& blockMask 8 3750)
  have hB0 : ∀ i < 2 * 30000, chunk x 1 i ≤ 1 := by
    intro i _; unfold chunk; have := Nat.mod_lt (x / 2 ^ (i * 1)) (by decide : 0 < 2 ^ 1); omega
  have hx0 : x < 2 ^ (2 * 30000 * 1) := by rwa [show 2 * 30000 * 1 = 60000 by decide]
  obtain ⟨hx1_lt, hx1_ch⟩ := swar_step (w := 1) (k := 30000) (B := 1) (by decide) hx0 hB0 (by decide)
  have hx1_ch' : ∀ i < 30000, chunk x1 2 i = chunk x 1 (2 * i) + chunk x 1 (2 * i + 1) := hx1_ch
  have hB1 : ∀ i < 2 * 15000, chunk x1 2 i ≤ 2 := by
    intro i hi; rw [hx1_ch' i hi]
    have := hB0 (2 * i) (by omega); have := hB0 (2 * i + 1) (by omega); omega
  have hx1_lt' : x1 < 2 ^ (2 * 15000 * 2) := by
    rw [show 2 * 15000 * 2 = 2 * 30000 * 1 by decide]; exact hx1_lt
  obtain ⟨hx2_lt, hx2_ch⟩ := swar_step (w := 2) (k := 15000) (B := 2) (by decide) hx1_lt' hB1 (by decide)
  have hx2_ch' : ∀ i < 15000, chunk x2 4 i = chunk x1 2 (2 * i) + chunk x1 2 (2 * i + 1) := hx2_ch
  have hB2 : ∀ i < 2 * 7500, chunk x2 4 i ≤ 4 := by
    intro i hi; rw [hx2_ch' i hi]
    have := hB1 (2 * i) (by omega); have := hB1 (2 * i + 1) (by omega); omega
  have hx2_lt' : x2 < 2 ^ (2 * 7500 * 4) := by
    rw [show 2 * 7500 * 4 = 2 * 15000 * 2 by decide]; exact hx2_lt
  obtain ⟨hx4_lt, hx4_ch⟩ := swar_step (w := 4) (k := 7500) (B := 4) (by decide) hx2_lt' hB2 (by decide)
  have hx4_ch' : ∀ i < 7500, chunk x4 8 i = chunk x2 4 (2 * i) + chunk x2 4 (2 * i + 1) := hx4_ch
  have hB4 : ∀ i < 2 * 3750, chunk x4 8 i ≤ 8 := by
    intro i hi; rw [hx4_ch' i hi]
    have := hB2 (2 * i) (by omega); have := hB2 (2 * i + 1) (by omega); omega
  have hx4_lt' : x4 < 2 ^ (2 * 3750 * 8) := by
    rw [show 2 * 3750 * 8 = 2 * 7500 * 4 by decide]; exact hx4_lt
  obtain ⟨hx8_lt, hx8_ch⟩ := swar_step (w := 8) (k := 3750) (B := 8) (by decide) hx4_lt' hB4 (by decide)
  have hx8_ch' : ∀ i < 3750, chunk x8 16 i = chunk x4 8 (2 * i) + chunk x4 8 (2 * i + 1) := hx8_ch
  have hB8 : ∀ i < 3750, chunk x8 16 i ≤ 16 := by
    intro i hi; rw [hx8_ch' i hi]
    have := hB4 (2 * i) (by omega); have := hB4 (2 * i + 1) (by omega); omega
  have hsum_le : chunkSum x8 16 3750 ≤ 60000 := by
    calc chunkSum x8 16 3750
      _ ≤ ∑ _i ∈ range 3750, 16 := sum_le_sum fun i hi => hB8 i (mem_range.mp hi)
      _ = 60000 := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hx8_lt' : x8 < 2 ^ (3750 * 16) := by
    rw [show 3750 * 16 = 2 * 3750 * 8 by decide]; exact hx8_lt
  have hmod := mod_two_pow_sub_one_eq_chunkSum_mod (w := 16) (k := 3750) (by decide) hx8_lt'
  have h65535 : (2 ^ 16 - 1 : ℕ) = 65535 := by decide
  rw [h65535] at hmod
  change x8 % 65535 = _
  rw [hmod, Nat.mod_eq_of_lt (by omega : chunkSum x8 16 3750 < 65535)]
  have hs8 : chunkSum x8 (2 * 8) 3750 = chunkSum x4 8 (2 * 3750) := chunkSum_swar_eq hx8_ch
  have hs4 : chunkSum x4 (2 * 4) 7500 = chunkSum x2 4 (2 * 7500) := chunkSum_swar_eq hx4_ch
  have hs2 : chunkSum x2 (2 * 2) 15000 = chunkSum x1 2 (2 * 15000) := chunkSum_swar_eq hx2_ch
  have hs1 : chunkSum x1 (2 * 1) 30000 = chunkSum x 1 (2 * 30000) := chunkSum_swar_eq hx1_ch
  calc chunkSum x8 16 3750
    _ = chunkSum x8 (2 * 8) 3750 := by rw [show (16 : ℕ) = 2 * 8 by decide]
    _ = chunkSum x4 8 (2 * 3750) := hs8
    _ = chunkSum x4 (2 * 4) 7500 := by rw [show (8 : ℕ) = 2 * 4 by decide, show 2 * 3750 = 7500 by decide]
    _ = chunkSum x2 4 (2 * 7500) := hs4
    _ = chunkSum x2 (2 * 2) 15000 := by rw [show (4 : ℕ) = 2 * 2 by decide, show 2 * 7500 = 15000 by decide]
    _ = chunkSum x1 2 (2 * 15000) := hs2
    _ = chunkSum x1 (2 * 1) 30000 := by rw [show (2 : ℕ) = 2 * 1 by decide, show 2 * 15000 = 30000 by decide]
    _ = chunkSum x 1 (2 * 30000) := hs1
    _ = chunkSum x 1 60000 := by rw [show 2 * 30000 = 60000 by decide]
    _ = Nat.count (fun i => x.testBit i) 60000 := chunkSum_one_eq_count x 60000

private lemma count_eq_of_false_above {p : ℕ → Prop} [DecidablePred p] {a b : ℕ}
    (hab : a ≤ b) (hfalse : ∀ i, a ≤ i → i < b → ¬ p i) :
    Nat.count p b = Nat.count p a := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ k hak ih =>
    rw [Nat.count_succ, if_neg (hfalse k hak (Nat.lt_succ_self k)), Nat.add_zero]
    exact ih (fun i hi1 hi2 => hfalse i hi1 (Nat.lt_succ_of_lt hi2))

private lemma count_congr_lt {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] (n : ℕ)
    (h : ∀ i < n, p i ↔ q i) : Nat.count p n = Nat.count q n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.count_succ, Nat.count_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]
    by_cases hp : p k
    · rw [if_pos hp, if_pos ((h k (Nat.lt_succ_self k)).mp hp)]
    · rw [if_neg hp, if_neg (mt (h k (Nat.lt_succ_self k)).mpr hp)]

private lemma swarPopcount_primeMask_mod_eq {p : ℕ} (hp : p ≤ 60000) :
    swarPopcountWith (blockMask 1 30000) (blockMask 2 15000)
      (blockMask 4 7500) (blockMask 8 3750) (primeMask 60000 % 2 ^ p) =
      Nat.count Nat.Prime p := by
  have hx : primeMask 60000 % 2 ^ p < 2 ^ 60000 :=
    lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos p)) (pow_le_pow_right₀ (by decide) hp)
  rw [swarPopcount_eq_count hx]
  rw [count_eq_of_false_above hp (fun i hi _ => by
    rw [Nat.testBit_mod_two_pow]
    simp [Nat.not_lt.mpr hi])]
  refine count_congr_lt p fun i hi => ?_
  rw [Nat.testBit_mod_two_pow]
  simp only [hi, decide_true, Bool.true_and]
  exact primeMask_testBit_iff (lt_of_lt_of_le hi hp)

private lemma nth_prime_eq_of_check {j p : ℕ} (hp : p < 60000)
    (hbit : (primeMask 60000).testBit p = true)
    (hcnt : swarPopcountWith (blockMask 1 30000) (blockMask 2 15000)
      (blockMask 4 7500) (blockMask 8 3750) (primeMask 60000 % 2 ^ p) = j) :
    Nat.nth Nat.Prime j = p := by
  have hpr : p.Prime := (primeMask_testBit_iff hp).mp hbit
  have hc : Nat.count Nat.Prime p = j := by
    rw [← swarPopcount_primeMask_mod_eq hp.le, hcnt]
  rw [← hc]
  exact Nat.nth_count hpr

/-! ### Part 3: Rational Bounds on Real.log -/

private def logLoNum (m e : ℕ) : ℕ :=
  let P := 2 ^ e
  let a := m - P
  let b := m + P
  3 * e * 693147 * b ^ 3 + 1000000 * (6 * a * b ^ 2 + 2 * a ^ 3)

private def logLoDen (m e : ℕ) : ℕ :=
  let b := m + 2 ^ e
  3000000 * b ^ 3

private def logHiNum (m e : ℕ) : ℕ :=
  let P := 2 ^ e
  let a := m - P
  let b := m + P
  e * 693148 * b ^ 3 + 1000000 * (2 * a * b ^ 2 + a ^ 3)

private def logHiDen (m e : ℕ) : ℕ :=
  let b := m + 2 ^ e
  1000000 * b ^ 3

private lemma hasDerivAt_log_one_add {t : ℝ} (ht : 1 + t ≠ 0) :
    HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + t)) t := by
  simpa using ((hasDerivAt_id t).const_add 1).log ht

private lemma hasDerivAt_log_one_sub {t : ℝ} (ht : 1 - t ≠ 0) :
    HasDerivAt (fun s => Real.log (1 - s)) (-1 / (1 - t)) t := by
  have h := ((hasDerivAt_id t).const_sub 1).log ht
  simpa [neg_div] using h

private lemma log_ratio_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 3) :
    2 * u + 2 * u ^ 3 / 3 ≤ Real.log ((1 + u) / (1 - u)) ∧
    Real.log ((1 + u) / (1 - u)) ≤ 2 * u + u ^ 3 := by
  rw [Real.log_div (by linarith) (by linarith)]
  constructor
  · let f : ℝ → ℝ := fun t => Real.log (1 + t) - Real.log (1 - t) - (2 * t + 2 * t ^ 3 / 3)
    have hf_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 3),
        HasDerivAt f (1 / (1 + t) - (-1 / (1 - t)) - (2 + 2 * t ^ 2)) t := by
      intro t ht
      have h1 : 1 + t ≠ 0 := by linarith [ht.1]
      have h2 : 1 - t ≠ 0 := by linarith [ht.2]
      have hp : HasDerivAt (fun s : ℝ => 2 * s + 2 * s ^ 3 / 3) (2 + 2 * t ^ 2) t := by
        have ha : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
          simpa using (hasDerivAt_id t).const_mul 2
        have hb : HasDerivAt (fun s : ℝ => 2 * s ^ 3 / 3) (2 * t ^ 2) t := by
          have h := ((hasDerivAt_pow 3 t).const_mul 2).div_const 3
          have hval : (2 : ℝ) * (((3 : ℕ) : ℝ) * t ^ (3 - 1)) / 3 = 2 * t ^ 2 := by
            push_cast; ring
          rwa [hval] at h
        exact ha.add hb
      exact ((hasDerivAt_log_one_add h1).sub (hasDerivAt_log_one_sub h2)).sub hp
    have hmono : MonotoneOn f (Set.Icc 0 (1 / 3)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 3))
      · exact fun t ht => (hf_deriv t ht).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        exact (hf_deriv t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hf_deriv t (Set.Ioo_subset_Icc_self ht)).deriv]
        have hpos1 : (0 : ℝ) < 1 + t := by linarith [ht.1]
        have hpos2 : (0 : ℝ) < 1 - t := by linarith [ht.2]
        have hcalc : 1 / (1 + t) - -1 / (1 - t) - (2 + 2 * t ^ 2) =
            2 * t ^ 4 / ((1 + t) * (1 - t)) := by
          field_simp; ring
        rw [hcalc]
        positivity
    have h0u := hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
    have hf0 : f 0 = 0 := by simp [f]
    dsimp only [f] at h0u
    linarith [h0u, hf0]
  · let g : ℝ → ℝ := fun t => (2 * t + t ^ 3) - (Real.log (1 + t) - Real.log (1 - t))
    have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 3),
        HasDerivAt g ((2 + 3 * t ^ 2) - (1 / (1 + t) - (-1 / (1 - t)))) t := by
      intro t ht
      have h1 : 1 + t ≠ 0 := by linarith [ht.1]
      have h2 : 1 - t ≠ 0 := by linarith [ht.2]
      have hp : HasDerivAt (fun s : ℝ => 2 * s + s ^ 3) (2 + 3 * t ^ 2) t := by
        have ha : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
          simpa using (hasDerivAt_id t).const_mul 2
        have hb : HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ 2) t := by
          simpa using hasDerivAt_pow 3 t
        exact ha.add hb
      exact hp.sub ((hasDerivAt_log_one_add h1).sub (hasDerivAt_log_one_sub h2))
    have hmono : MonotoneOn g (Set.Icc 0 (1 / 3)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 3))
      · exact fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        exact (hg_deriv t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hg_deriv t (Set.Ioo_subset_Icc_self ht)).deriv]
        have hpos1 : (0 : ℝ) < 1 + t := by linarith [ht.1]
        have hpos2 : (0 : ℝ) < 1 - t := by linarith [ht.2]
        have hcalc : 2 + 3 * t ^ 2 - (1 / (1 + t) - -1 / (1 - t)) =
            t ^ 2 * (1 - 3 * t ^ 2) / ((1 + t) * (1 - t)) := by
          field_simp; ring
        rw [hcalc]
        have hsq : 3 * t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
        exact div_nonneg (mul_nonneg (sq_nonneg t) (by linarith)) (mul_pos hpos1 hpos2).le
    have h0u := hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
    have hg0 : g 0 = 0 := by simp [g]
    dsimp only [g] at h0u
    linarith [h0u, hg0]

private lemma log_nat_bounds {m : ℕ} (hm : 1 ≤ m) :
    let e := Nat.log 2 m
    (logLoNum m e : ℝ) / (logLoDen m e : ℝ) ≤ Real.log (m : ℝ) ∧
    Real.log (m : ℝ) ≤ (logHiNum m e : ℝ) / (logHiDen m e : ℝ) := by
  intro e
  set P := 2 ^ e
  have hP_pos : 0 < P := Nat.two_pow_pos e
  have hP_le : P ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hm_lt : m < 2 * P := by
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
    rw [pow_succ'] at this
    exact this
  set a : ℝ := ((m - P : ℕ) : ℝ)
  set b : ℝ := ((m + P : ℕ) : ℝ)
  have ha_eq : a = (m : ℝ) - (P : ℝ) := by
    dsimp only [a]; rw [Nat.cast_sub hP_le]
  have hb_eq : b = (m : ℝ) + (P : ℝ) := by
    dsimp only [b]; push_cast; rfl
  have hb_pos : (0 : ℝ) < b := by
    have : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP_pos
    have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    linarith
  set u : ℝ := a / b
  have hu0 : 0 ≤ u := div_nonneg (Nat.cast_nonneg (m - P)) hb_pos.le
  have hu1 : u ≤ 1 / 3 := by
    rw [div_le_div_iff₀ hb_pos (by norm_num)]
    have : (m : ℝ) < 2 * (P : ℝ) := by exact_mod_cast hm_lt
    linarith
  have hratio : (1 + u) / (1 - u) = (m : ℝ) / (P : ℝ) := by
    dsimp only [u]
    have hP_pos_r : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP_pos
    have hP_ne : (P : ℝ) ≠ 0 := hP_pos_r.ne'
    have hb_ne : b ≠ 0 := hb_pos.ne'
    have h1mu : 1 - a / b = 2 * (P : ℝ) / b := by
      rw [one_sub_div hb_ne]; congr 1; linarith [ha_eq, hb_eq]
    have h1pu : 1 + a / b = 2 * (m : ℝ) / b := by
      rw [one_add_div hb_ne]; congr 1; linarith [ha_eq, hb_eq]
    rw [h1pu, h1mu, div_div_div_cancel_right₀ hb_ne]
    field_simp
  have hlog_split : Real.log (m : ℝ) = (e : ℝ) * Real.log 2 + Real.log ((1 + u) / (1 - u)) := by
    rw [hratio, Real.log_div (by exact_mod_cast (show m ≠ 0 by omega)) (by exact_mod_cast hP_pos.ne')]
    have hlogP : Real.log (P : ℝ) = (e : ℝ) * Real.log 2 := by
      dsimp only [P]; rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    linarith
  obtain ⟨hlo_u, hhi_u⟩ := log_ratio_bounds hu0 hu1
  have hlog2_lo : (693147 : ℝ) / 1000000 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_hi : Real.log 2 ≤ (693148 : ℝ) / 1000000 := by linarith [Real.log_two_lt_d9]
  have he_nn : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
  constructor
  · have hcast : (logLoNum m e : ℝ) / (logLoDen m e : ℝ) =
        (e : ℝ) * (693147 / 1000000) + (2 * u + 2 * u ^ 3 / 3) := by
      unfold logLoNum logLoDen
      dsimp only [u, a, b, P]
      push_cast
      have hb_ne : ((m : ℝ) + (2 : ℝ) ^ e) ≠ 0 := by positivity
      field_simp
      ring
    rw [hcast, hlog_split]
    nlinarith
  · have hcast : (logHiNum m e : ℝ) / (logHiDen m e : ℝ) =
        (e : ℝ) * (693148 / 1000000) + (2 * u + u ^ 3) := by
      unfold logHiNum logHiDen
      dsimp only [u, a, b, P]
      push_cast
      have hb_ne : ((m : ℝ) + (2 : ℝ) ^ e) ≠ 0 := by positivity
      field_simp
    rw [hcast, hlog_split]
    nlinarith

/-! ### Part 4: Block Verification and Chain Soundness -/

private def blockOk (j1 p1 j2 p2 : ℕ) : Bool :=
  let m1 := j1 + 1
  let m2 := j2 + 1
  let e1 := Nat.log 2 m1
  let e2 := Nat.log 2 m2
  decide (j1 < j2) &&
  decide (105 * m2 * logHiNum m2 e2 ≤ 100 * logHiDen m2 e2 * p1) &&
  decide (100 * logLoDen m1 e1 * p2 ≤ 125 * m1 * logLoNum m1 e1)

private def breakpoints : List (ℕ × ℕ) :=
  [(25, 101), (26, 103), (28, 109), (29, 113), (30, 127), (31, 131), (32, 137), (33, 139),
   (34, 149), (35, 151), (36, 157), (38, 167), (39, 173), (41, 181), (43, 193), (45, 199),
   (46, 211), (47, 223), (49, 229), (52, 241), (55, 263), (59, 281), (61, 293), (65, 317),
   (67, 337), (70, 353), (73, 373), (77, 397), (81, 421), (86, 449), (91, 479), (96, 509),
   (100, 547), (105, 577), (112, 617), (120, 661), (127, 719), (136, 773), (145, 839), (154, 907),
   (164, 977), (176, 1051), (188, 1129), (201, 1231), (216, 1327), (230, 1453), (247, 1571), (265, 1699),
   (282, 1847), (301, 1997), (324, 2153), (347, 2347), (371, 2543), (400, 2749), (430, 3001), (460, 3259),
   (493, 3533), (530, 3823), (572, 4159), (615, 4547), (660, 4943), (707, 5351), (761, 5807), (821, 6317),
   (884, 6871), (949, 7499), (1021, 8123), (1102, 8849), (1189, 9631), (1280, 10463), (1377, 11423), (1484, 12437),
   (1603, 13553), (1729, 14767), (1864, 16033), (2004, 17431), (2160, 19013), (2333, 20731), (2519, 22543), (2714, 24469),
   (2918, 26627), (3146, 28909), (3384, 31397), (3642, 34057), (3915, 36923), (4212, 40111), (4535, 43541), (4881, 47351),
   (5261, 51431), (5665, 55823), (6001, 59377)]

private def checkChain (pm m1 m2 m4 m8 : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | [(j, p)] =>
      decide (p < 60000) && pm.testBit p &&
      decide (swarPopcountWith m1 m2 m4 m8 (pm % 2 ^ p) = j)
  | (j1, p1) :: (j2, p2) :: rest =>
      decide (p1 < 60000) && pm.testBit p1 &&
      decide (swarPopcountWith m1 m2 m4 m8 (pm % 2 ^ p1) = j1) &&
      blockOk j1 p1 j2 p2 &&
      checkChain pm m1 m2 m4 m8 ((j2, p2) :: rest)

private def checkAll : Bool :=
  let pm := primeMask 60000
  let m1 := blockMask 1 30000
  let m2 := blockMask 2 15000
  let m4 := blockMask 4 7500
  let m8 := blockMask 8 3750
  checkChain pm m1 m2 m4 m8 breakpoints

private lemma checkAll_true : checkAll = true := by
  decide +kernel

private def sandwich (j : ℕ) : Prop :=
  1.05 * ((j + 1 : ℕ) : ℝ) * Real.log ((j + 1 : ℕ) : ℝ) ≤ (Nat.nth Nat.Prime j : ℝ) ∧
  (Nat.nth Nat.Prime j : ℝ) ≤ 1.25 * ((j + 1 : ℕ) : ℝ) * Real.log ((j + 1 : ℕ) : ℝ)

private lemma mul_log_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (a : ℝ) * Real.log (a : ℝ) ≤ (b : ℝ) * Real.log (b : ℝ) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hab_r : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have hlog_nn : 0 ≤ Real.log (a : ℝ) := Real.log_nonneg (by exact_mod_cast ha)
  have hlog_le : Real.log (a : ℝ) ≤ Real.log (b : ℝ) := Real.log_le_log ha_pos hab_r
  nlinarith

private lemma block_bounds {j1 p1 j2 p2 j : ℕ}
    (hp1 : Nat.nth Nat.Prime j1 = p1) (hp2 : Nat.nth Nat.Prime j2 = p2)
    (hok : blockOk j1 p1 j2 p2 = true) (hlo : j1 ≤ j) (hhi : j ≤ j2) :
    sandwich j := by
  unfold blockOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨_, hlow_nat⟩, hhigh_nat⟩ := hok
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hp_lo : (p1 : ℝ) ≤ (Nat.nth Nat.Prime j : ℝ) := by
    rw [← hp1]; exact_mod_cast hmono.monotone hlo
  have hp_hi : (Nat.nth Nat.Prime j : ℝ) ≤ (p2 : ℝ) := by
    rw [← hp2]; exact_mod_cast hmono.monotone hhi
  have hml1 := mul_log_mono (by omega : 1 ≤ j1 + 1) (by omega : j1 + 1 ≤ j + 1)
  have hml2 := mul_log_mono (by omega : 1 ≤ j + 1) (by omega : j + 1 ≤ j2 + 1)
  obtain ⟨_, hlog2_hi⟩ := log_nat_bounds (m := j2 + 1) (by omega)
  obtain ⟨hlog1_lo, _⟩ := log_nat_bounds (m := j1 + 1) (by omega)
  have hden2_pos : (0 : ℝ) < (logHiDen (j2 + 1) (Nat.log 2 (j2 + 1)) : ℝ) := by
    unfold logHiDen; positivity
  have hden1_pos : (0 : ℝ) < (logLoDen (j1 + 1) (Nat.log 2 (j1 + 1)) : ℝ) := by
    unfold logLoDen; positivity
  constructor
  · have hlow_r : (105 : ℝ) * ((j2 + 1 : ℕ) : ℝ) * (logHiNum (j2 + 1) (Nat.log 2 (j2 + 1)) : ℝ) ≤
        100 * (logHiDen (j2 + 1) (Nat.log 2 (j2 + 1)) : ℝ) * (p1 : ℝ) := by
      exact_mod_cast hlow_nat
    have hlow_div : 1.05 * ((j2 + 1 : ℕ) : ℝ) *
        ((logHiNum (j2 + 1) (Nat.log 2 (j2 + 1)) : ℝ) / (logHiDen (j2 + 1) (Nat.log 2 (j2 + 1)) : ℝ)) ≤
        (p1 : ℝ) := by
      rw [mul_div_assoc', div_le_iff₀ hden2_pos]
      linarith
    have hj2_nn : (0 : ℝ) ≤ 1.05 * ((j2 + 1 : ℕ) : ℝ) := by positivity
    have h1 : 1.05 * ((j2 + 1 : ℕ) : ℝ) * Real.log ((j2 + 1 : ℕ) : ℝ) ≤ (p1 : ℝ) :=
      (mul_le_mul_of_nonneg_left hlog2_hi hj2_nn).trans hlow_div
    linarith [hml2, hp_lo, h1]
  · have hhigh_r : (100 : ℝ) * (logLoDen (j1 + 1) (Nat.log 2 (j1 + 1)) : ℝ) * (p2 : ℝ) ≤
        125 * ((j1 + 1 : ℕ) : ℝ) * (logLoNum (j1 + 1) (Nat.log 2 (j1 + 1)) : ℝ) := by
      exact_mod_cast hhigh_nat
    have hhigh_div : (p2 : ℝ) ≤ 1.25 * ((j1 + 1 : ℕ) : ℝ) *
        ((logLoNum (j1 + 1) (Nat.log 2 (j1 + 1)) : ℝ) / (logLoDen (j1 + 1) (Nat.log 2 (j1 + 1)) : ℝ)) := by
      rw [mul_div_assoc', le_div_iff₀ hden1_pos]
      linarith
    have hj1_nn : (0 : ℝ) ≤ 1.25 * ((j1 + 1 : ℕ) : ℝ) := by positivity
    have h2 : (p2 : ℝ) ≤ 1.25 * ((j1 + 1 : ℕ) : ℝ) * Real.log ((j1 + 1 : ℕ) : ℝ) :=
      hhigh_div.trans (mul_le_mul_of_nonneg_left hlog1_lo hj1_nn)
    linarith [hml1, hp_hi, h2]

private lemma checkChain_head_nth {j p : ℕ} {rest : List (ℕ × ℕ)}
    (h : checkChain (primeMask 60000) (blockMask 1 30000) (blockMask 2 15000)
      (blockMask 4 7500) (blockMask 8 3750) ((j, p) :: rest) = true) :
    Nat.nth Nat.Prime j = p := by
  cases rest with
  | nil =>
    unfold checkChain at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact nth_prime_eq_of_check h.1.1 h.1.2 h.2
  | cons q tail =>
    obtain ⟨j2, p2⟩ := q
    unfold checkChain at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact nth_prime_eq_of_check h.1.1.1.1 h.1.1.1.2 h.1.1.2

private lemma checkChain_sound :
    ∀ (L : List (ℕ × ℕ)) (hL : L ≠ []) (j0 p0 j : ℕ),
      checkChain (primeMask 60000) (blockMask 1 30000) (blockMask 2 15000)
        (blockMask 4 7500) (blockMask 8 3750) ((j0, p0) :: L) = true →
      j0 ≤ j → j ≤ (L.getLast hL).1 →
      sandwich j
  | [], hL, _, _, _, _, _, _ => absurd rfl hL
  | [(j2, p2)], _, j0, p0, j, hchk, hlo, hhi => by
    have hp0 := checkChain_head_nth hchk
    unfold checkChain at hchk
    simp only [Bool.and_eq_true] at hchk
    have hp2 := checkChain_head_nth hchk.2
    simp only [List.getLast_singleton] at hhi
    exact block_bounds hp0 hp2 hchk.1.2 hlo hhi
  | (j2, p2) :: (j3, p3) :: tail, _, j0, p0, j, hchk, hlo, hhi => by
    have hp0 := checkChain_head_nth hchk
    unfold checkChain at hchk
    simp only [Bool.and_eq_true] at hchk
    have hp2 := checkChain_head_nth hchk.2
    by_cases hle : j ≤ j2
    · exact block_bounds hp0 hp2 hchk.1.2 hlo hle
    · have htail_ne : ((j3, p3) :: tail) ≠ [] := List.cons_ne_nil _ _
      have hlast : (((j2, p2) :: (j3, p3) :: tail).getLast (List.cons_ne_nil _ _)).1 =
          (((j3, p3) :: tail).getLast htail_ne).1 := by
        simp [List.getLast_cons htail_ne]
      rw [hlast] at hhi
      exact checkChain_sound ((j3, p3) :: tail) htail_ne j2 p2 j hchk.2 (by omega) hhi

theorem proved : OMA.R_oeis_a141406_R2_H3_R1.H1 := by
  intro j h25 h6001
  have htail_ne : breakpoints.tail ≠ [] := by decide
  have hlast : (breakpoints.tail.getLast (by decide : breakpoints.tail ≠ [])).1 = 6001 := by decide
  have hbp : breakpoints = (25, 101) :: breakpoints.tail := rfl
  have hchk : checkChain (primeMask 60000) (blockMask 1 30000) (blockMask 2 15000)
      (blockMask 4 7500) (blockMask 8 3750) ((25, 101) :: breakpoints.tail) = true := by
    rw [← hbp]
    exact checkAll_true
  exact checkChain_sound breakpoints.tail htail_ne 25 101 j hchk h25 (hlast ▸ h6001)

end OMA.OEIS_A141406_R2_H3_R1_H1

theorem OMA.solution : OMA.R_oeis_a141406_R2_H3_R1.H1 :=
  OMA.OEIS_A141406_R2_H3_R1_H1.proved
