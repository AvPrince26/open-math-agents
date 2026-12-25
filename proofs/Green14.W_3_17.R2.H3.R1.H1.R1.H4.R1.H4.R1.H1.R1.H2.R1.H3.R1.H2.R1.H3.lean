import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-
Green 14, W(3,17). Exclude 4 prescribed colorings on cells 0..278.
Recover the other four central colors by opposition, without a global symmetry.
New branching certificate: 36062 leaves before the three automatic splits.
A leaf consumes one zero bit. A node consumes a one, a nine-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 256 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1.lean
at f52030a916d7656d2509e415742eed565a74b1ee, based on the Green14.W_3_15
propagation checker by Michael Siebert. Use direct codes, not a prefix table.
-/

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3

def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 16) * d < N ∧
    ∀ t : Fin 17, t.val ≤ (if b then 2 else 16) → c (a + t.val * d) = b
def Bit (m i : Nat) : Prop := m.testBit i = true
@[simp] lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]
lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]
lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
lemma pow_dbl (n : Nat) : 2 ^ (560 * 2 ^ (n + 1)) = 2 ^ (560 * 2 ^ n) * 2 ^ (560 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]
lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]
lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]
lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]
lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]
def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1
@[simp] lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)
lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]
lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]
def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 560 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 560 n = 560 * 2 ^ n := by
  change 560 <<< n = 560 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 560) : tiles n m < 2 ^ (560 * 2 ^ n) := by
  induction n with
  | zero => rw [tiles, Nat.pow_zero, Nat.mul_one]; exact hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (560 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 560 * (2 ^ n * 2) = 560 * 2 ^ n + 560 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 560) (hj : j < 2 ^ n) (hx : x < 560) :
    Bit (tiles n m) (560 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 560 * j + x < 560 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 560 * 2 ^ n ≤ 560 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (560 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 560 * j + x - 560 * 2 ^ n = 560 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (560 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 560 → ¬ AtBit j m x
private lemma low_aux {N W : Nat} (h : N < W) : low N < 2 ^ W := by
  change (1 <<< N) - 1 < 2 ^ W
  rw [Nat.shiftLeft_eq, one_mul]
  exact lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by decide) h)
private lemma le_shift (a k : Nat) : a ≤ Nat.shiftLeft a k := by
  rw [shl_eq]
  exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos k)
lemma low_lt_560 {N : Nat} (hN : N ≤ 279) : low N < 2 ^ 560 := low_aux (by omega)
lemma masked_M (N g : Nat) (hN : N ≤ 279) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_560 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 279) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 279) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 279) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (560 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 560 * j + x - k = 560 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 560 * (j' + 1) + x - k = 560 * j' + (560 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (560 + x - k) (by omega) (by omega) (by omega) hb)
def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))
lemma force3_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 281)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := shR1_at hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj hx hd' hmr hb
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x, d, hd, by change x + 2 * d < N; exact hx2, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using hcx
        · simpa [ht1] using fr _ hx1 hr1
        · simpa [ht2, Nat.mul_comm] using fr _ hx2 hr2
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj (by omega) hd' hmr hb2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x - d, d, hd, by change x - d + 2 * d < N; omega, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using fr _ (by omega) hr0
        · simpa [ht1, show x - d + d = x by omega] using hcx
        · simpa [ht2] using fr _ hx2 hr2
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := shR1_at hN hj (by omega) (by omega) hmr hb1
    cases hcx : c x with
    | false => rfl
    | true =>
      exfalso; apply hn
      refine ⟨true, x - 2 * d, d, hd, by change x - 2 * d + 2 * d < N; omega, ?_⟩
      intro t ht; change t.val ≤ 2 at ht
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
      · simpa [ht0] using fr _ (by omega) hr0
      · simpa [ht1, show x - 2 * d + d = x - 2 * d + d by rfl] using fr _ hx1 hr1
      · simpa [ht2, show x - 2 * d + 2 * d = x by omega] using hcx
def Run (N : Nat) (c : Nat → Bool) (j d p r : Nat) : Prop :=
  ∀ x, x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false
lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb
lemma run_join {N c j g d p q a b} (hN : N ≤ 279) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmb : Masked N g b)
    (ha : Run N c j d p a) (hb : Run N c j d q b) :
    Run N c j d (p + q) (Nat.land a (shR1 (tiles g (low N)) (p * d) b)) := by
  intro x hx h
  obtain ⟨ha0, hb0⟩ := bit_and.mp h
  obtain ⟨hpa, hca⟩ := ha x hx ha0
  obtain ⟨hxp, hbb⟩ := shR1_at hN hj hx hpd hmb hb0
  obtain ⟨hqb, hcb⟩ := hb (x + p * d) hxp hbb
  refine ⟨?_, fun t ht => ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · exact hca t hlt
  · have := hcb (t - p) (by omega)
    rwa [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at this
def Need (N : Nat) (c : Nat → Bool) (j d p s : Nat) : Prop :=
  ∀ x, x < N → AtBit j s x → x + (p - 1) * d < N ∧ ∃ t < p, c (x + t * d) = true
lemma st15_need {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 17) :
    Need N c j d 17 (shR1 (tiles g (low N)) (16 * d) (tiles g (low N))) := by
  intro x hx h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx (by omega) (masked_M N g hN) h
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn
  refine ⟨false, x, d, hd, by simpa using hx1, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma need_left {N : Nat} (hN : N ≤ 279) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (shR1 (tiles g (low N)) (p * d) r)) := by
  intro x hx h
  obtain ⟨hst, hsr⟩ := bit_and.mp h
  obtain ⟨hx1, t, ht, hct⟩ := hs x hx hst
  obtain ⟨hxp, hrx⟩ := shR1_at hN hj hx hpd hmr hsr
  obtain ⟨_, hcr⟩ := hr (x + p * d) hxp hrx
  refine ⟨?_, ?_⟩
  · have hmul : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  by_cases hlt : t < p
  · exact ⟨t, hlt, hct⟩
  · have hf := hcr (t - p) (by omega)
    rw [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at hf
    rw [hf] at hct
    exact False.elim (Bool.noConfusion hct)
lemma need_right {N : Nat} (hN : N ≤ 279) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro x hx h
  obtain ⟨hpx, hsr⟩ := shL1_at hN hj hx hpd (masked_and_left hmst) h
  obtain ⟨hst, hrr⟩ := bit_and.mp hsr
  obtain ⟨hx1, t, ht, hct⟩ := hs (x - p * d) (by omega) hst
  obtain ⟨_, hcr⟩ := hr (x - p * d) (by omega) hrr
  refine ⟨?_, ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · have hf := hcr t hlt; rw [hf] at hct; exact False.elim (Bool.noConfusion hct)
  · refine ⟨t - p, by omega, ?_⟩
    have ht_eq : x + (t - p) * d = x - p * d + t * d := by
      have hp1 : p + (t - p) = t := by omega
      calc x + (t - p) * d
        _ = (x - p * d + p * d) + (t - p) * d := by rw [Nat.sub_add_cancel hpx]
        _ = x - p * d + (p + (t - p)) * d := by rw [Nat.add_assoc, ← Nat.add_mul]
        _ = x - p * d + t * d := by rw [hp1]
    rwa [ht_eq]
lemma need_or {N c j d p a b} (ha : Need N c j d p a) (hb : Need N c j d p b) :
    Need N c j d p (Nat.lor a b) :=
  fun x hx h => (bit_or.mp h).elim (ha x hx) (hb x hx)
lemma force2_ok {N : Nat} (hN : N ≤ 279) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 281) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (shR1 (tiles g (low N)) d b)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := shR1_at hN hj hx hd hmb br
    have hf1 := fb _ hx1 bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, hsb⟩ := shL1_at hN hj hx hd (masked_and_left hmst) h2
    obtain ⟨bst, bb⟩ := bit_and.mp hsb
    obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
    have hf0 := fb _ (by omega) bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
lemma need_one {N c j d s} (hs : Need N c j d 1 s) : Fact N c true j s := by
  intro x hx h
  obtain ⟨_, t, ht, hct⟩ := hs x hx h
  have ht0 : t = 0 := by omega
  simpa [ht0] using hct
def forceBlue17 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let d16 := 16 * d
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let b16 := Nat.land b8 (shR1 M d8 b8)
  let st17 := shR1 M d16 M
  let f1 := shL1 M d16 (Nat.land st17 b16)
  let st16 := Nat.land st17 (shR1 M d16 b)
  let st8 := Nat.lor (Nat.land st16 (shR1 M d8 b8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor f1 (Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b)))
lemma forceBlue17_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 17)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (forceBlue17 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M (2 * d) b2)
  let b8 := Nat.land b4 (shR1 M (4 * d) b4)
  let b16 := Nat.land b8 (shR1 M (8 * d) b8)
  let st17 := shR1 M (16 * d) M
  let st16 := Nat.land st17 (shR1 M (16 * d) b)
  let st8 := Nat.lor (Nat.land st16 (shR1 M (8 * d) b8)) (shL1 M (8 * d) (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M (4 * d) b4)) (shL1 M (4 * d) (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M (2 * d) b2)) (shL1 M (2 * d) (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8 : Masked N g b8 := masked_and_left hmb4
  have hr16 : Run N c j d 16 b16 :=
    run_join hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hmb8 hr8 hr8
  have h17 : Need N c j d 17 st17 := st15_need hN hj hn hd hd'
  have hm17 : Masked N g st17 := masked_shR1 hN
  have h1 : Need N c j d 1 (shL1 M (16 * d) (Nat.land st17 b16)) :=
    need_right hN (p := 16) (q := 1) hj (by decide) (by decide) (by omega) hm17 h17 hr16
  have h16 : Need N c j d 16 st16 :=
    need_left hN (p := 16) (q := 1) hj (by decide) (by decide) (by omega) hmb h17 hr1
  have hm16 : Masked N g st16 := masked_and_left hm17
  have h8 : Need N c j d 8 st8 := need_or
    (need_left hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hmb8 h16 hr8)
    (need_right hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hm16 h16 hr8)
  have hm8 : Masked N g st8 := masked_or (masked_and_left hm16) (masked_shL1 hN)
  have h4 : Need N c j d 4 st4 := need_or
    (need_left hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
    (need_right hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hm8 h8 hr4)
  have hm4 : Masked N g st4 := masked_or (masked_and_left hm8) (masked_shL1 hN)
  have h2 : Need N c j d 2 st2 := need_or
    (need_left hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact fact_or (need_one h1) (force2_ok hN hj (by omega) hm2 hmb h2 fb)
def twoBlue17At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let d16 := 16 * d
  let b2 := Nat.land b (shR1 M d b)
  let u2 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let t2 := Nat.land u (shR1 M d u)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let u4 := Nat.lor (Nat.land u2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u2))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t2))) (Nat.land u2 (shR1 M d2 u2))
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u8 := Nat.lor (Nat.land u4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u4))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t4))) (Nat.land u4 (shR1 M d4 u4))
  let u16 := Nat.lor (Nat.land u8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 u8))
  let t16 := Nat.lor (Nat.lor (Nat.land t8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 t8))) (Nat.land u8 (shR1 M d8 u8))
  let r := Nat.lor (Nat.land t16 (shR1 M d16 b)) (Nat.land u16 (shR1 M d16 u))
  let m1 := Nat.lor r (shL1 M d r)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m8 := Nat.lor m4 (shL1 M d8 m4)
  Nat.land u (Nat.lor m8 (shL1 M d16 r))
def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))
lemma gatherAcc_fact {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) → Fact N c b j acc →
      Fact N c b j (gatherAcc f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    gatherAcc_fact n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (fact_or ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))
lemma twoBlue17At_sub {M u b d i} (h : Bit (twoBlue17At M u b d) i) : Bit u i :=
  (bit_and.mp h).1
lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => twoBlue17At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc twoBlue17At_sub) h
def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 139 s.2) M
  let r := Nat.land (gatherAcc (fun d => forceBlue17 M d b) 17 s.1) M
  (r, b)
def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance M n (step M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (560 * 2 ^ g) ∧ s.2 < 2 ^ (560 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_560 hN)
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 139 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 139 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => forceBlue17 M d b) 17 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 17 s.1
    (fun d hd1 hd15 => forceBlue17_sound hN hj hn hd1 hd15 hmb' fb') fr
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step (tiles g (low N)) s) (step_sound hN hj hn hs)
def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))
lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
  | 0, m, i => by
    constructor
    · intro h; exact ⟨0, by decide, by simpa [diffuse] using h⟩
    · rintro ⟨y, hy, h⟩; have hy0 : y = 0 := by omega
      subst hy0; exact h
  | n + 1, m, i => by
    rw [diffuse]
    rw [bit_or, bit_down, shl_eq, one_mul, diffuse_bit n m i, diffuse_bit n m (i + 2 ^ n)]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · exact ⟨y, lt_of_lt_of_le hy (Nat.le_mul_of_pos_right _ (by decide)), h⟩
      · refine ⟨2 ^ n + y, ?_, ?_⟩
        · rw [Nat.pow_succ, Nat.mul_two]; omega
        · rwa [← Nat.add_assoc]
    · rintro ⟨y, hy, h⟩
      rw [Nat.pow_succ, Nat.mul_two] at hy
      by_cases hlt : y < 2 ^ n
      · exact Or.inl ⟨y, hlt, h⟩
      · refine Or.inr ⟨y - 2 ^ n, by omega, ?_⟩
        rwa [Nat.add_assoc, Nat.add_sub_of_le (by omega)]
lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
    (n + 1).testBit y = true → (n + 1).testBit z = n.testBit z
  | 0, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hodd : n + 1 = 2 * (n / 2 + 1) := by omega
        rw [hodd] at hy
        simp [Nat.testBit_zero] at hy
  | y + 1, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · by_cases heven : n % 2 = 0
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hno : n = 2 * (n / 2) + 1 := by omega
        have hsucc : n + 1 = 2 * (n / 2 + 1) := by omega
        have hdiv1 : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        have hdiv2 : (2 * (n / 2 + 1)) / 2 = n / 2 + 1 := by omega
        rw [hsucc, hno] at hy ⊢
        simp only [Nat.testBit_succ, hdiv1, hdiv2] at hy ⊢
        exact succ_testBit_uniq y (n / 2) z' (by omega) hy
lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
    (hxy : ∀ i, Bit x i → Bit xg i) (hyz : y < z)
    (hy : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) y)
    (hz : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) z) : False := by
  have hxgy : xg.testBit y = true := hxy y (bit_and.mp hy).1
  have hxorz : (xg ^^^ (xg - 1)).testBit z = true := (bit_and.mp hz).2
  rw [Nat.testBit_xor] at hxorz
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hxg
  rw [hn, show n + 1 - 1 = n by omega] at hxorz
  rw [hn] at hxgy
  have heq := succ_testBit_uniq y n z hyz hxgy
  rw [heq] at hxorz
  simp at hxorz
lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]
lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
    a + b * 2 ^ S = Nat.lor a (Nat.shiftLeft b S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_lor', testBit_shl']
  by_cases hi : i < S
  · simp only [Nat.not_le_of_gt hi, decide_false, Bool.false_and, Bool.or_false]
    have hpowS : 2 ^ S = 2 ^ (S - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (a + b * 2 ^ S) / 2 ^ i = a / 2 ^ i + b * 2 ^ (S - i) := by
      rw [hpowS, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    have hpow : 2 ^ (S - i) = 2 * 2 ^ (S - i - 1) := by
      calc 2 ^ (S - i) = 2 ^ (1 + (S - i - 1)) := by congr 1; omega
        _ = 2 * 2 ^ (S - i - 1) := by rw [Nat.pow_add, Nat.pow_one]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div a, hdiv, hpow,
        Nat.mul_left_comm b 2 _, testBit_zero_add_two_mul]
  · have hle : S ≤ i := by omega
    have hzero : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle))
    simp only [hle, decide_true, Bool.true_and, hzero, Bool.false_or]
    have hdivS : (a + b * 2 ^ S) / 2 ^ S = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div b]
    conv_lhs => rw [show i = S + (i - S) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdivS]
lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]
lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.land (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.land a1 b1 + Nat.land a2 b2 * 2 ^ S := by
  have hand_lt : Nat.land a1 b1 < 2 ^ S := lt_of_le_of_lt Nat.and_le_left ha1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hand_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_land', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.xor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.xor a1 b1 + Nat.xor a2 b2 * 2 ^ S := by
  have hxor_lt : Nat.xor a1 b1 < 2 ^ S := Nat.xor_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hxor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_xor', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring
lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
  induction b using Nat.strongRecOn generalizing x with
  | ind b ih =>
    by_cases hb0 : b = 0
    · subst hb0; exact Nat.zero_le _
    · have hdiv : (Nat.lor x b) / 2 = Nat.lor (x / 2) (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [← Nat.testBit_succ, testBit_lor', testBit_lor', Nat.testBit_succ, Nat.testBit_succ]
      have hmod_le : b % 2 ≤ (Nat.lor x b) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one b with hbm | hbm
        · omega
        · have h0 : b.testBit 0 = true := by simp [Nat.testBit_zero, hbm]
          have h0' : (Nat.lor x b).testBit 0 = true := by rw [testBit_lor', h0, Bool.or_true]
          have hm1 : (Nat.lor x b) % 2 = 1 := by
            rw [Nat.testBit_zero] at h0'
            exact of_decide_eq_true h0'
          omega
      have hrec := ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb0) (by decide)) (x / 2)
      omega
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 279) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (560 * 2 ^ n) := tiles_bound n (by decide +kernel)
    have h2 : tiles n (Nat.shiftLeft 1 279) < 2 ^ (560 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; decide +kernel)
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (560 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (560 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 279)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 279)) (560 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 279) + tiles n (Nat.shiftLeft 1 279) * 2 ^ (560 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 279)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (560 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (560 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (560 * 2 ^ n)) * 2 ^ (560 * 2 ^ n) := by
  set S := 560 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 279) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; decide +kernel)
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (by decide +kernel)
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 279) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 279)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 279)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279))) (tiles n 1)) < 2 ^ S :=
    Nat.xor_lt_two_pow hxg1 hsub_lt
  unfold firstPerLane
  dsimp only
  rw [tiles, tiles, tiles_shift_eq]
  conv_lhs =>
    rw [← eq_testBit_add_pow hgd, ← eq_testBit_add_pow ht1, hxeq]
    rw [lor_split hx1 hgd, sub_split hle1 hle2, xor_split hxg1 hsub_lt, land_split hx1 hxor_lt]
lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 560) (hx : x < 2 ^ (560 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 279) := by
      have : 1 ≤ Nat.shiftLeft 1 279 := by rw [shl_eq, one_mul]; decide +kernel
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 279)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 560 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (560 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 560 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (560 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 560 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 560 * j := Nat.mul_le_mul_left 560 (by omega)
      have hle : S ≤ 560 * j + y := by omega
      have hle2 : S ≤ 560 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 560 * j + y - S = 560 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 560 * j + z - S = 560 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
lemma tiles_one_shl279_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 279 < 2 ^ (560 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    decide +kernel
  | succ n ih =>
    set S := 560 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (by decide +kernel)
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 279), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 279, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 279 + (tiles n 1).shiftLeft 279 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 279 + (tiles n 1).shiftLeft 279 * 2 ^ S
      _ < 2 ^ S + (2 ^ S - 1) * 2 ^ S := hprod
      _ = 2 ^ S * 2 ^ S := by rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left (2 ^ S) hpos; omega
lemma le_of_sub_bits {a b : Nat} (h : ∀ i, Bit a i → Bit b i) : a ≤ b := by
  induction b using Nat.binaryRec generalizing a with
  | zero =>
    have ha0 : a = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      have : ¬ Bit a i := fun ha => by have := h i ha; simp [Bit] at this
      simp [Bit] at this; simp [this]
    simp [ha0]
  | bit odd b' ih =>
    have hdiv : ∀ i, Bit (a / 2) i → Bit b' i := fun i ha => by
      have ha1 : Bit a (i + 1) := by simp [Bit, Nat.testBit_succ]; exact ha
      have hb1 := h (i + 1) ha1
      have hdiv_bit : Nat.bit odd b' / 2 = b' := by
        cases odd
        · simp [Nat.bit]
        · simp [Nat.bit]; omega
      simp only [Bit, Nat.testBit_succ, hdiv_bit] at hb1
      exact hb1
    have hle : a / 2 ≤ b' := ih hdiv
    have h0 : a % 2 ≤ if odd then 1 else 0 := by
      by_cases ha0 : a % 2 = 0
      · simp [ha0]
      · have hbit0 : Bit a 0 := by simp [Bit, Nat.testBit_zero]; omega
        have hb0 := h 0 hbit0
        cases odd <;> simp [Bit, Nat.bit, Nat.testBit_zero] at hb0 ⊢; omega
    have hbeq : Nat.bit odd b' = 2 * b' + if odd then 1 else 0 := by
      cases odd <;> simp [Nat.bit]
    rw [hbeq]
    omega
lemma bit_shl_sub_self : ∀ (g h j x : Nat),
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 279 →
    (Bit (Nat.sub (Nat.shiftLeft h 279) h) (560 * j + x) ↔ Bit h (560 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 279) 1 = low 279 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 560 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (by decide +kernel)
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (560 * 2 ^ (n + 1)) := tiles_bound (n + 1) (by decide +kernel)
    have hhlt : h < 2 ^ (560 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
    let h1 := h % 2 ^ S
    let h2 := h / 2 ^ S
    have hheq : h = h1 + h2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
    have hh1_sub : ∀ i, Bit h1 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h % 2 ^ S).testBit i = true) at hi
      rw [Nat.testBit_mod_two_pow] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      have htile := hh i hi.2
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact hL
      · exact False.elim (Nat.not_lt_of_le (bit_up.mp hR).1 hi.1)
    have hh2_sub : ∀ i, Bit h2 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h / 2 ^ S).testBit i = true) at hi
      rw [← Nat.shiftRight_eq_div_pow] at hi
      have hbi : Bit h (i + S) := bit_down.mp hi
      have htile := hh (i + S) hbi
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact False.elim (Nat.not_lt_of_le (by omega : S ≤ i + S) (bit_lt_bound ht1lt hL))
      · obtain ⟨_, hb⟩ := bit_up.mp hR
        simpa [S, show i + 560 * 2 ^ n - 560 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 279 := le_shift _ _
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 279 := le_shift _ _
    have h1sh_lt : Nat.shiftLeft h1 279 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 279 ≤ tiles n 1 * 2 ^ 279 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl279_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 279) h =
        Nat.sub (Nat.shiftLeft h1 279) h1 + Nat.sub (Nat.shiftLeft h2 279) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 279 = Nat.shiftLeft h1 279 + Nat.shiftLeft h2 279 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 279), ← Nat.mul_assoc,
            ← shl_eq h1 279, ← shl_eq h2 279]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 279) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 560 * j + x < S := by omega
      have h0ltS : 560 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 279) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 279) h2) S)) (560 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 279) h1) (560 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (560 * j) ↔ Bit h1 (560 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 560 * j := Nat.mul_le_mul_left 560 (by omega)
      have hleS : S ≤ 560 * j + x := by omega
      have h0leS : S ≤ 560 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 279) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 279) h2) S)) (560 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 279) h2) (560 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 279) h1) (560 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 560 * j + x - S = 560 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (560 * j) ↔ Bit h2 (560 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (560 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 560 * j - S = 560 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => twoBlue17At M u s.2 d) 17 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => twoBlue17At M u s.2 d) 17 0
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) hk)
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)
lemma pickMask_props {N g : Nat} (hN : N ≤ 279) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (560 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => twoBlue17At M u s.2 d) 17 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_560 hN)
  have hu_lt : u < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (560 * j)
  · have hf_y : Bit full2 (560 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (560 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_560 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_560 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (560 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (560 * j + y) = true from hmy, show full2.testBit (560 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (560 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (560 * j + z) = true from hmz, show full2.testBit (560 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 512, ¬ Bit m2 (560 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 9 m2 (560 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (by decide +kernel) hj (by decide : 0 < 560)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz
def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 560 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 279) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (560 * 2 ^ g)) (h2lt : s.2 < 2 ^ (560 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 560 * 2 ^ g
  have hoff : Nat.shiftLeft 560 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g)) < 2 ^ (560 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 560 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g)) < 2 ^ (560 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 560 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 560 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 560 * k := Nat.mul_le_mul_left 560 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 560 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 560 * k + x - off = 560 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 560 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 560 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 560 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (560 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 560 * (j + 2 ^ g) + x - off = 560 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 560 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (560 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 560 * (j + 2 ^ g) + x - off = 560 * j + x by rw [Nat.mul_add]; omega]
    exact bit_or
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  by_cases hex : ∃ p < N, AtBit j mask p
  · obtain ⟨p, hp, hmp⟩ := hex
    cases hcp : c p with
    | true =>
      refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
        · exact fr x hx hs1x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
      · intro x hx hx2
        exact fb x hx ((h_lo_2 x hx).mp hx2)
    | false =>
      refine ⟨j + 2 ^ g, Or.inr rfl, by rw [Nat.pow_succ, Nat.mul_two]; omega, ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        exact fr x hx ((h_hi_1 x hx).mp hx1)
      · intro x hx hx2
        rcases (h_hi_2 x hx).mp hx2 with hs2x | hmx
        · exact fb x hx hs2x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
  · refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
    · intro x hx hx1
      rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
      · exact fr x hx hs1x
      · exact False.elim (hex ⟨x, hx, hmx⟩)
    · intro x hx hx2
      exact fb x hx ((h_lo_2 x hx).mp hx2)
structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat
def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩
def collect : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let p := Nat.land (Nat.shiftRight code 1) 511
      let bit := Nat.shiftLeft 1 p
      let l := collect h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 560 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} :
    ∀ h code (s : Nat × Nat), Fact N c true 0 s.1 → Fact N c false 0 s.2 →
      0 < (collect h code s).size ∧
      ∃ j < (collect h code s).size, Fact N c true j (collect h code s).red ∧ Fact N c false j (collect h code s).blue
  | 0, code, s, fr, fb => by
    simp only [collect, leaf]
    exact ⟨by decide, 0, by decide, fr, fb⟩
  | h + 1, code, s, fr, fb => by
    rw [collect]
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · dsimp only
      let p := Nat.land (Nat.shiftRight code 1) 511
      let bit := Nat.shiftLeft 1 p
      have hbit_uniq : ∀ x, Bit bit x → x = p := by
        intro x hx
        obtain ⟨hle, hb1⟩ := bit_up.mp hx
        have : x - p = 0 := by
          cases hd : x - p with
          | zero => rfl
          | succ m =>
            have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
            simp [Nat.testBit_succ] at hb1'
        omega
      let l := collect h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 560 * j + x < 560 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 560 * j + x < 560 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 560 * l.size ≤ 560 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 560 * (l.size + j) + x - 560 * l.size = 560 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 560 * l.size ≤ 560 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 560 * (l.size + j) + x - 560 * l.size = 560 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (560 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (560 * off))) (560 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 560 * (k + off) - 560 * off = 560 * k by rw [Nat.mul_add]; omega]
lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState N s := by
  intro c hn fr fb
  have hbit_uniq : ∀ x, Bit (Nat.shiftLeft 1 p) x → x = p := by
    intro x hx
    obtain ⟨hle, hb1⟩ := bit_up.mp hx
    have : x - p = 0 := by
      cases hd : x - p with
      | zero => rfl
      | succ m =>
        have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
        simp [Nat.testBit_succ] at hb1'
    omega
  cases hcp : c p with
  | true =>
    exact h1 c hn (fun x hx h => (bit_or.mp h).elim (fr x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp)) fb
  | false =>
    exact h2 c hn fr (fun x hx h => (bit_or.mp h).elim (fb x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp))


lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 279 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 279 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 279 s :=
  branch p h1 h2

lemma one_bit {p x : Nat} (h : Bit (Nat.shiftLeft 1 p) x) : x = p := by
  obtain ⟨hle, hb1⟩ := bit_up.mp h
  have : x - p = 0 := by
    cases hd : x - p with
    | zero => rfl
    | succ m =>
      have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
      simp [Nat.testBit_succ] at hb1'
  omega
lemma fact_bit {c : Nat → Bool} {v : Bool} {a p : Nat} (ha : Fact 279 c v 0 a) (hp : c p = v) :
    Fact 279 c v 0 (Nat.lor a (Nat.shiftLeft 1 p)) := by
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact ha x hx h
  · have hxp : x = p := one_bit (by simpa using h)
    rw [hxp]; exact hp
lemma fact_zero {c : Nat → Bool} {v : Bool} : Fact 279 c v 0 0 := by
  intro x _ h
  simp [AtBit, Bit] at h
lemma not_goal {c : Nat → Bool}
    (havoid : ∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) : ¬ Goal 279 c := by
  rintro ⟨b, a, d, hd, hbd, hap⟩
  refine havoid b a d hd hbd fun t ht => hap ⟨t, ?_⟩ ht
  cases b <;> simp at ht <;> omega


def prescribed (c : Nat → Bool) (l : List (Nat × Bool)) : Prop :=
  ∀ p ∈ l, c p.1 = p.2

def mask (b : Bool) : List (Nat × Bool) → Nat
  | [] => 0
  | (p, v) :: rest => if v = b then Nat.lor (mask b rest) (Nat.shiftLeft 1 p) else mask b rest

theorem mask_fact {c : Nat → Bool} {l : List (Nat × Bool)} (hl : prescribed c l) (b : Bool) :
    Fact 279 c b 0 (mask b l) := by
  induction l with
  | nil => exact fact_zero
  | cons head tail ih =>
    obtain ⟨p, v⟩ := head
    have hTail : prescribed c tail := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    by_cases he : v = b
    · have hp : c p = b := (hl (p, v) (List.mem_cons_self ..)).trans he
      simpa only [mask, if_pos he] using fact_bit (ih hTail) hp
    · simpa only [mask, if_neg he] using ih hTail

theorem close_prescribed {c : Nat → Bool} {l : List (Nat × Bool)} (hl : prescribed c l)
    (hn : ¬ Goal 279 c) (hc : ClosedState 279 (mask true l, mask false l)) : False :=
  hc c hn (mask_fact hl true) (mask_fact hl false)

theorem opposite {x y : Bool} (h : x ≠ y) : y = !x := by
  cases x <;> cases y <;> simp_all


-- After each propagation pass, repack the lanes that have not closed yet.
private structure Lanes where
  count : Nat
  red : Nat
  blue : Nat

private def compact : Nat → Nat → (Nat × Nat) → Lanes
  | 0, a, s =>
    match Nat.beq a 0 with
    | true => ⟨0, 0, 0⟩
    | false => ⟨1, s.1, s.2⟩
  | g + 1, a, s =>
    match Nat.beq a 0 with
    | true => ⟨0, 0, 0⟩
    | false =>
      let off := Nat.shiftLeft 560 g
      let keep := low off
      let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
      let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
      ⟨Nat.add l.count r.count, joinBits (Nat.mul 560 l.count) l.red r.red,
        joinBits (Nat.mul 560 l.count) l.blue r.blue⟩

private lemma nonzero_mask {a i : Nat} (h : Bit a i) : Nat.beq a 0 = false := by
  cases e : Nat.beq a 0 with
  | false => rfl
  | true =>
    have hz := Nat.beq_eq.mp e
    simp [hz, Bit] at h

private lemma compact_cover {c : Nat → Bool} :
    ∀ (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → Bit a (560 * j) →
      Fact 279 c true j s.1 → Fact 279 c false j s.2 →
      ∃ k < (compact g a s).count, Fact 279 c true k (compact g a s).red ∧
        Fact 279 c false k (compact g a s).blue := by
  intro g
  induction g with
  | zero =>
    intro a s j hj ha hr hb
    rw [compact, nonzero_mask ha]
    exact ⟨j, by simpa using hj, hr, hb⟩
  | succ g ih =>
    intro a s j hj ha hr hb
    let off := Nat.shiftLeft 560 g
    let keep := low off
    let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
    let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
    have hoff : off = 560 * 2 ^ g := tiles_shift_eq g
    rw [compact, nonzero_mask ha]
    change ∃ k < l.count + r.count, Fact 279 c true k (joinBits (560*l.count) l.red r.red) ∧
      Fact 279 c false k (joinBits (560*l.count) l.blue r.blue)
    by_cases hleft : j < 2 ^ g
    · have ha' : Bit (Nat.land a keep) (560*j) := bit_and.mpr ⟨ha, bit_low.mpr (by omega)⟩
      obtain ⟨k,hk,hfr,hfb⟩ :=
        ih _ (Nat.land s.1 keep, Nat.land s.2 keep) j hleft ha' (fact_and_left hr) (fact_and_left hb)
      change k < l.count at hk
      refine ⟨k, by omega, ?_, ?_⟩
      · intro x hx h
        exact hfr x hx ((join_lo (by omega : 560*k+x < 560*l.count)).mp h)
      · intro x hx h
        exact hfb x hx ((join_lo (by omega : 560*k+x < 560*l.count)).mp h)
    · let j' := j - 2 ^ g
      have hj' : j' < 2 ^ g := by
        rw [Nat.pow_succ] at hj
        dsimp [j']
        omega
      have hshift (x : Nat) : 560*j' + x + off = 560*j + x := by
        dsimp [j']
        omega
      have ha' : Bit (Nat.shiftRight a off) (560*j') :=
        bit_down.mpr (by simpa only [Nat.add_zero] using (hshift 0).symm ▸ ha)
      have shiftFact {v : Bool} {m : Nat} (hf : Fact 279 c v j m) :
          Fact 279 c v j' (Nat.shiftRight m off) := by
        intro x hx h
        have hx' := bit_down.mp h
        change Bit m (560*j'+x+off) at hx'
        rw [hshift] at hx'
        exact hf x hx hx'
      obtain ⟨k,hk,hfr,hfb⟩ := ih _ (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off) j' hj' ha'
        (shiftFact hr) (shiftFact hb)
      change k < r.count at hk
      refine ⟨l.count+k, by omega, ?_, ?_⟩
      · intro x hx h
        have hc := (join_hi (by omega : 560*l.count ≤ 560*(l.count+k)+x)).mp h
        exact hfr x hx (by
          change Bit r.red (560*(l.count+k)+x-560*l.count) at hc
          rwa [show 560*(l.count+k)+x-560*l.count = 560*k+x by omega] at hc)
      · intro x hx h
        have hc := (join_hi (by omega : 560*l.count ≤ 560*(l.count+k)+x)).mp h
        exact hfb x hx (by
          change Bit r.blue (560*(l.count+k)+x-560*l.count) at hc
          rwa [show 560*(l.count+k)+x-560*l.count = 560*k+x by omega] at hc)

private def width (n : Nat) : Nat :=
  match Nat.ble n 1 with
  | true => 0
  | false => Nat.succ (Nat.log2 (Nat.sub n 1))

private lemma width_ge (n : Nat) : n ≤ 2 ^ width n := by
  by_cases hn : n ≤ 1
  · simpa [width, Nat.ble_eq.mpr hn] using hn
  · have hn' : Nat.ble n 1 = false := by
      cases h : Nat.ble n 1
      · rfl
      · exact False.elim (hn (Nat.ble_eq.mp h))
    have hlt := (Nat.log2_lt (n := n-1) (by omega)).mp (Nat.lt_succ_self (n-1).log2)
    simpa [width, hn'] using (show n ≤ 2 ^ ((n-1).log2+1) by omega)

private def active (g n : Nat) : Nat := Nat.land (tiles g 1) (low (Nat.mul 560 n))

private lemma active_bit {g n j : Nat} (hj : j < 2 ^ g) (hn : j < n) :
    Bit (active g n) (560*j) := by
  refine bit_and.mpr ⟨?_, bit_low.mpr (Nat.mul_lt_mul_of_pos_left hn (by decide : 0 < 560))⟩
  exact (tile_bit g (by decide +kernel) hj (by decide : 0 < 560)).mpr
    (by simp [Bit] : Bit 1 0)

private def unresolved (a : Nat) (s : Nat × Nat) : Nat :=
  Nat.land a (Nat.xor a (diffuse 9 (Nat.land s.1 s.2)))

private lemma unresolved_bit {g j c a s} (hj : j < 2 ^ g) (hs : StateOk 279 g j c s)
    (ha : Bit a (560 * j)) : Bit (unresolved a s) (560 * j) := by
  apply bit_and.mpr
  refine ⟨ha, ?_⟩
  unfold Bit
  rw [testBit_xor', show a.testBit (560 * j) = true from ha]
  cases eq : (diffuse 9 (Nat.land s.1 s.2)).testBit (560 * j) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨x, hx, hb⟩ := (diffuse_bit 9 (Nat.land s.1 s.2) (560 * j)).mp eq
    obtain ⟨hr, hb⟩ := bit_and.mp hb
    have hlt : x < 279 := by
      by_contra! h
      exact hs.2.2.1 j x hj h (by omega) hr
    exact Bool.noConfusion ((hs.1 x hlt hr).symm.trans (hs.2.1 x hlt hb))

private def clipped (g : Nat) (r b : Nat) : Nat × Nat :=
  let M := tiles g (low 279)
  (Nat.land r M, Nat.land b M)

private lemma clip_sound {c : Nat → Bool} {g j r b : Nat}
    (hr : Fact 279 c true j r) (hb : Fact 279 c false j b) :
    StateOk 279 g j c (clipped g r b) := by
  have hM := tiles_bound g (low_lt_560 (by decide : 279 ≤ 279))
  exact ⟨fact_and_left hr, fact_and_left hb, masked_and_M (by decide),
    masked_and_M (by decide), land_lt_of_lt hM, land_lt_of_lt hM⟩

private def trail : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], _, _, _ => false
  | fuel :: tail, g, a, s =>
    let t := advance (tiles g (low 279)) fuel s
    let a' := unresolved a t
    match Nat.beq a' 0 with
    | true => true
    | false =>
      let z := compact g a' t
      let g' := width z.count
      let u := active g' z.count
      trail tail (Nat.add g' 1) (Nat.lor u (Nat.shiftLeft u (Nat.shiftLeft 560 g')))
        (splitLanes g' (tiles g' (low 279)) (clipped g' z.red z.blue))

private lemma trail_sound {c : Nat → Bool} (hn : ¬ Goal 279 c) :
    ∀ (rounds : List Nat) (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → StateOk 279 g j c s → Bit a (560 * j) →
      trail rounds g a s = true → False := by
  intro rounds
  induction rounds with
  | nil =>
    intro g a s j hj hs ha h
    simp [trail] at h
  | cons fuel rounds ih =>
    intro g a s j hj hs ha h
    let t := advance (tiles g (low 279)) fuel s
    let a' := unresolved a t
    let z := compact g a' t
    let g' := width z.count
    let u := active g' z.count
    have ht : StateOk 279 g j c t := advance_sound (by decide) hj hn fuel s hs
    have ha' : Bit a' (560 * j) := unresolved_bit hj ht ha
    obtain ⟨k, hk, hfr, hfb⟩ := compact_cover g a' t j hj ha' ht.1 ht.2.1
    change k < z.count at hk
    have hk' : k < 2 ^ g' := lt_of_lt_of_le hk (width_ge z.count)
    have hclip : StateOk 279 g' k c (clipped g' z.red z.blue) := clip_sound hfr hfb
    obtain ⟨k', hk'', hbound, hst⟩ :=
      splitLanes_sound (by decide) hk' hclip hclip.2.2.1 hclip.2.2.2.1
        hclip.2.2.2.2.1 hclip.2.2.2.2.2
    have hact := active_step hk'' (active_bit hk' hk)
    rw [← tiles_shift_eq] at hact
    change (match Nat.beq a' 0 with | true => true | false => _) = true at h
    rw [nonzero_mask ha'] at h
    exact ih _ _ _ _ hbound hst hact h

private def rejectFast (g h code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add h 1) code s
  (Nat.ble z.size (Nat.shiftLeft 1 g)) &&
    trail [3, 2, 2, 5] g (active g z.size) (clipped g z.red z.blue)

private lemma rejectFast_sound {g h code : Nat} {s : Nat × Nat}
    (hchk : rejectFast g h code s = true) : ClosedState 279 s := by
  intro c hn fr fb
  obtain ⟨hz, htrail⟩ := Bool.and_eq_true_iff.mp hchk
  let z := collect (h + 1) code s
  have hsize : z.size ≤ 2 ^ g := by
    have hshift : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hz
    simpa [Nat.shiftLeft_eq] using hshift
  obtain ⟨_, j, hj, hfr, hfb⟩ :=
    collect_cover (by decide : 279 ≤ 279) (h+1) code s fr fb
  change j < z.size at hj
  have hj' : j < 2 ^ g := lt_of_lt_of_le hj hsize
  exact trail_sound hn [3, 2, 2, 5] _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail

private theorem k (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h code s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
theorem closed0 : ClosedState 279 (0x20200d00000000000020000000000000000000, 0x2020208000005c001200000000000008000000000000000000) :=
  (br 169
(br 105
(br 71
(k 8 14 0xd9b6e28a28267b9e0c94ccab8bd0358d987cdb319206a667a9560c89ab3d53330c514a090f0e16dc6ac5e9868f89c8e51c21c273c47d595046199ebb83d57707aafa3585155b75c4ccc306b0e58aec0864c5f464bb635b7e2baeb92617a28a384932fd870e12ee17751d41070afa6183d470ada1490b5514a0a9675db32ee8fb2e1ea2f429a5c8c909c9ea5e92617a0ad514e904f4ed8efb869c86f1ac65c3390e7a9563024e437e55d791915b4a904f56d2a4ab02f4a9644872644747288e94517a428759454e46cc76cab8a294361c6b3ae54838465cf53220f876c931453845e8ce1521c266aae4381695b54927a2666fc4382eaee9c9ea04386b76cff8ce0f56fc9eb0ea29565a83e5750bd0ab1265a83e569185931692ea514a909317a9ca8207d0d910e4e9f21ea5e85c8bd14905eb823a53909d13cf96040572667c8bd3d4cd30d8f)
(br 60
(k 8 14 0x1eae194b0e924c2d452d791d22da99b6e26652d5711539a1ba038f90c11ac0d63a8728e18fa1d635b9abc94e2921c22585885a8b15e42d45898a49820472af22726287a9662f2a58ce949504870f10cb0beabab29c21e27cc4382cc4e4c50aeb82d7b525d54b3d4ab1fd7f01bc6cda7605870302588fe1f8538debf98f0e51ea38434ea2b0e0b556c2d49e8305594e5335dc3840d69c9ea3f8a72ac0fa7a82797f24c3d41bd7f29cc30634c9afa564c081d2e1afa564c0b8214e4cd6d5fc4cc289575dc1b35e5a304e57d2d2bc94124c3845d43469cad27a8a482a57918a7ab661c2b6a66c790e8781c2a0b4e0b53847f14e04086d3d4708fe1653d47099731cab00fd9731cc347c28a8f85048ba8a1596bc5654130c471792b22f2a4a722da0c33a5452b244863c6c98632e30c5f55d0be986a29d222e5745f4cd395651652ae1b2a08b2819d575c35fd5745c11f2a57d0771b2ac8438a924cc3384cf)
(br 38
(br 203
(k 7 11 0xab8b36740b6e19471264757909c9ea3ac2ac2667a90e5988e8eb1c20f924d210e123a64b3a3462dac99770933ac282f98876cd791fd7f0a29ea3845587087a9561c26198e8f83347d070a8e1466dd8f50427a71cbeaca2f438e6cce15251705e8ba5f43c49330ccf)
(k 8 14 0x67867b1e024d0f63c870d7a924f45fcc7a727a8c88e14745fc2fe379663b6ce86357f47d450879ea47c8b88798e2fe2f22f50f21c67aeed985d54511f1fc63cbb99ea189e85fc8790e366ca9eac4819e8f8bea1ebb852cc99b324c52d47199326beafe18632c2ea515413464cc850bea9266b1eb68514ab0c32fc19ea3b2623a51c32c21cf517547447cb888e83f95767579066aeaa3840915272bea8ad9989043a8251c2665e48aa8abeadabf811d2dadb9572fc2da99a1e438a28c333d8f70c33cc784e5852c22fe4cc61b3a0c943c266c38a29396457f053466a1e4382748710a5fb1ebc855828a7a8e12ad331868fb660bca8ebf82cd330cf2ae0e5534875e58f5b43d43d4b30be9c2ce8385330e130d1f62581))
(br 27
(k 8 16 0x67a8e07494524db31bf5f46cc69d4543d8702fa9c97a3650f23ebb8b68810cb1ea474c915d51c52451c64b3a2da324a3af23a5a3073d77704b6b2628263443c45ca0b6eba8a48dfacac3b66bf817a5a89d43c093385452fc6785a8c33345dc32d6d3c58f045d7733c2b50f064aba4cc3089136652cc3afe14752c2ac2f48743c5748b99e3e85f8ad0bf2643344c8bf86197e2fe2fdb32745903f98f0c32fc9d0c72b44705598f27421e558cf2b47d5e43664985588743c24cbf0bba2e2f21392558f30ccf3a4099afe3f95621e15c2f47f21c1ca5e91733cb30f50e5266708cf0ad18f0c7514f50bf384c347d8107589314b26624d5707096a1ea5e8a599229670c2d4648fa11d791b338e598febf8504619b215a186749af08bb66a59261665e99e36604f24cc714528230ccf47d97)
(k 8 14 0x5f55d0be9ea99856c62418a43b66999ea5581793d4874ccc30e10e11b2ac94733c1916cd4547c0fe0996fc8723e33d7711f19ea3b263660d61957d07d30c5fb0e28a0a29eab68e157464c1337fc7f145382abb66c887054b0999d6909491b34f4c904855d52c3e408531d45272e0b22acafe08eb224380ce1d6ab97e0c5054a9a5b5793d50f21d33047c832fc13343cf513931455ce921cc363c1471f214b72d7d14b5e47d07a8a76dc2fa3e89e9494cc5e474a8eab90e1922665987a89c9d6628708b323abc870a2e1a31eaa582cce1474384a29c371cab1fd7f028abe98663a3e28a2ae1741bcdba82c78d98378bc9816dc4f2ae1ca3847f51c384c933d97)))))
(br 196
(br 99
(br 191
(k 7 12 0x7aa969086c8e58728ba1da61ce1604575650f52aed783650993a1b2133364a13d4604ac8d92cc35a65d5d14b604c96742b2c08c086e74a7a18d11f33272a9619647d5d5042942c67292152c8a8a5b02a48598574879c23d4c51635e40721f59d1592ca629797cc0fa15d3849d1eace8b29669e8b28a51653fc3947585198d3857d1631ca1c3296eab0656d5928539)
(k 8 16 0x13e29438489926c38cf01fc69c9344d87022cf561c23c5284e4a5b52c183d43329644c52b56bb93e2262accf6bc1c3574574d7b2a6044e44d20c1422721ab2faae899a72cb9136bc831af52d7705e942142268a48e90670ae2a926177149604a10ce8a12f44f84f89c97a2682d8185331da1994a3586054904c9429ca261a3352f7889b56a58fe14a27289852b261950bd146d489a44c4905ea720a34e45b0a5226a59423e860444d7974c5e45fa6613974c19b2e32627aae85fa72e784e53332ed7916c39fe38e1ea27a3849f1391c261a663026cc3647a9d768c55ab60ed2f46c99e0e39c2999ab1af3a6226eb8645ab35e1d90fdd369c930d393307aaeead9c2558528c91813849f61d0f0296d4ab264da714d0e15245b54165d1f))
(br 103
(k 8 15 0x2fe63d4117f078a82c797e0aeafeac8898ded78181285a332ebf8658d95dd4b07694244c282ac9b23c417ec785f9ca1867891614238452cd91e2518ce9af27a6086e0f12acbb98f0bd1e2768c10504bc9b218678b1e458a68a4b5e2fc52d130d9384a301bcff65c28d771790c0a7a76878a82c783e1b258c2b29c98627223e5b5973fcd782fa368ae942524142aea7a5057f17919d12aa0b1e5f82828f9491b2bf86aca31b2bba9627b6e1fe11367444dab07f9e21fe6ca962ad770e51413b43c46c97217e2ba558d93857f1fc4f43b46c8f16bc29a7897e1d21d29e9720b11172fce5385570608d95643026c858ca93b4282c785049c9462da45b1a09a18d793c4c309c9412f46c8574c09da5049cafe27228254b1e89863d390c914a6c8e53850f)
(br 101
(k 8 16 0x2d42a47c8bbafa538a58931132ac7f0649524f82665493ec78a59870b2b0e458b48bfa9661d7d3fc1fc0b8a92759523649f6bc3c49c9210548fe1824f8528b89527f82351314a5f8ca1131fc44c3aca527c0cac39fe08d44c5297e2089087297550421d3913464c55cbf0e11ca0873944d1ea2ba3a872afa3e57f0a91774e58f0c39d630e4597d1390d9505933fc59024cb50a91c35f47c94e0e52ac7f5fc0c39d6529524f8d794b15d1aac39fe3eaf20872ac30ea59413fc22c608116a6b0e1c2a59b24f98a0eb4cc7f8605871630ff61cad8ae18f21c1e22958f564c0a661ca0660dc6d0f91ca279265f8605871814cc38424c4cc7d3aca90ed03257f4f4eb3049f0499572fc52c52c9315638661d5b0e14cd7f0518c51343158117944c4e4a59875dcff1fca10769862823b4ff0ff1412925349f0bf0bf21ce53851f)
(br 117
(k 7 10 0xc508f024d8f6ac61d3327cd918f13d2fe63daf05287694623cff07313d3045a93ec384f98f0f110e24dab43cc90315810c08b652b0e17918ac3afe2fe8794e14a2822922f53313306650b1e292284364a4822cd96548f1330e152429caea7ac0b0e0d228427a2348f3642945e9924f8302295335fc56c06edb9574cd8f21cbf)
(k 8 12 0x4ccc1b6e0eba82e785048b16d4cdb763c5e43c53313960c1e2a4b861ca4785e949294166728a494a0d93847291eca8a489e8a14e5130ba8a71326c8539cac0b0e1462722ba4546349e850afa3b415d44d0f24d392d4e10709152d42daa482eaa49424882cc892742442cc9d13c14963d33044d8763d5b22cf13544f49c9ba11314d27ac08c09fe4787897730614222c4f27c322bf813c9f63c23c1ea548f127daf09c89f63cbf8478a11167fb0e37819c56c8b3fc31e55c4f27c83159013d4173c47c99b6ec786044f1ff19d7f2ae0931928986489358c2924cc8b3fd872fc44c2fd8f2fe5dc2b222cbf18f2d231ec389ec080c918c529ea4f8a72a417a4985b58f4cc24c61d3327c5fca73c50f364c3)))))
(br 161
(k 7 12 0x1bc438c782f2668d619a171335950fed5b0e4f861d0f29c2d247cff31e2ee2eee78bb8548f1225576bc524ab1451b305d5c7514ed1755058f43ccf066a3e1b27f88b0ce1712d25495d16a19e7883382793e41b5e2ac272374870515a33565199e8786c843cd90d913c9f0d913e2b8a761cc3)
(br 182
(br 95
(k 8 11 0x126504c186293d2f2a395713d19d2f23661b8c98a91e252831afab3a89a8213364c58c999663142ca55d451990a564d495e57d5fc30c6280f54927a2d24f4c36543465646dcaba421c2c0afa10e4f490b2234671c375210d6b26605455a5331452fe73c19a5f55770c2ae346b4a922b65a42a432ccd5f5457fc157302708eb5145a4bf86784768d4943d791ef14a28a0e523c36472b5ac990a28a39e6dc8f16944ca91750b50dc3646aa26294f15058f)
(br 135
(k 8 12 0x149043b1ed580c5294875fca713d05158f22d791711712cc5fc63d572262aec0af23029e9da0ed5149eaba38a14a2f46caee0ed1e2448e15fc1b2c98b49523c58f504cf0c0b225243854109f13d2425e864d5913e6caee0a515c3b6a28e53ced38728282515db47c999c255811cb29da2827099ebf98e0499523743ae3ae789b20932a4669c24f8524cd047c49a8a7685e54d384a90388c121c519e267b1e0bd15914a6c99e1b2998548cd1b23851f5dc4f419aa2afa1c2365415fcc3)
(br 85
(k 6 11 0xb510e3f92109f0439ca3faf20871fcc509f63c3b470a3e13e1e213e66b1e618709970a95f4a58574999c22827693e0cd3b470a3e638bb8668c10cd182e786e33a5e4788769823f85257f0549413b51f31ccf)
(br 165
(k 8 15 0x7f6acc1aee1c30fecb9831970ff0f127da319373460ccb957302197524c0b9a3e851da311d791412421ba24c7f12127cc55fc1fe5385fcae941394334e121c1fcc18504e11453b57f27d1f0d9b2e17965d472ee0b3244788d917733465c8b0bbae25187285fcbb9ca3c59d1da0594b95e59722c0cb5fc8728db70dc1f4a091711f17c458bc9173e430665d7f2eec98595791496743fd1f0cb2ee2e4f10b2af23c44f4ed3040a5116c99660dabc9b2db89e0c98f9504d90ff3c47f090b32366cb8ae8ed5fd5733c0b3504126e3b06d383845308b33d97067bfe7f8d38728e10fc76cd38fe1cd2fa14a484a0b268f85e59360cd18a73fc5e4346505793b49f04f8e15044f4d19da29ccf5fcc7)
(k 7 11 0x3641cd5f57f31e17d5fc2fae6af23e8514e50ed27c3b4bf9fe8f9961e20b314e789aa3741527c9b26187885042fa7294d282bc8fa47ccb02ea7ca826c872aba2827891267815713c9f63c1fec7af204f27c1bc19cab90e2ae63c9f70d1f0bc89e17d5e4ff0cd0c11b2e188b47cc31771a70793fc4f8d38634ff0ff13d9702b44f0ae8a65c45765c4d75d1f31c83)))))
(br 203
(br 98
(k 6 9 0x37e15d385170c098d242a683c4ae996a09fec381dab192647c1daae91f31c5349c9410a0ababf83b56314144d7933d4b09c91f1fc6182ba5dd393848f98e0c11fc47cc733cab)
(br 84
(k 8 15 0x1fcc91bc3fd8714e2962ac8f844c28c836bc09e518285712f289b0e7f83e80dec38fa7f94e6583647f94e61869d4b05f4572ee69ce11da55817c44c570570a10a115c2f8aae088987f2f460c598a30b329474d130bd24c086eb9830fc5b1930ed6043245ead21663a55d0cd8706e81987a8f67085e9d21083262b9423a43569987f0cb15daf5dc833fc29258c1da69c931d730c55a8a7486057114d2fab48a2b4e70a3e638b18658d90459b2b4823e7faba0c1a9ac8ac6db89e0d90d95e47d166226508fe28a13d28ac8ac6ab8b1851aae192364a485e5636dc5143b56355c4f0d91692baa39571fdaf14505f57728a44d795a417a32d77226ae8d988f8a6b0276ac6a5852c8988b92601344ccb2923f876847ced69cc72accf)
(k 7 12 0x52cb919a0ab5fc6c8fe0ff61ceb18603331a8b86fcd3abaa58df97731a3e652da72ac1322b6528134570570cca307aa721a924d5d6358707489c9425c9067f8528c31fe0eba8a558419fe108296d99d71fea28b4a82c686057169d1f31c1463b44584285f5171da5195a116588a39413642ba2b4372ae6683249517d2843b4b90bbac65298ea581b87f18d33411f3b5a70ed634c72accf)))
(br 112
(br 224
(br 99
(k 8 12 0x1832ae06b126478a50a49575f4574575d773c5f42649995627c3665f58d24dbf2fc50433abea9214a14aeb9a71863ae69c930cd0f53b49f5150f0c093e2ba4c8b894a2660cc2945728c2ca9cb1a7fb0e1b91b229a4e4f51ab266abaf2356296c1b0a64417d30cab0c0af26bd4b33c226226eb90627a10aa2852a726342b6a286059d4f460d3916c3564cdff0cd870c1b0a35631a14a28ac0b26df9af5e54b3fc56429abc899a727a8d943d770498c93643b539052d453b430ea29493fc2fca5949272ac864852d453b4644a5ab21bb021651652ba7f8aeab29c8ae8d95051307aaba30eb28aea82165634ce97d1412e2d6856d87605451e4374374f69322822159d0675595dd392957f)
(k 8 12 0x23436e3386c823539595872d431e61c8b07f17e49819c31587066c983e89ea66264a10bcb1e14ac39164f81428b97e0a2b0ead91f0c38309063ca664f99a6584e4ed1691daa095d023cbf63cae8604ab97e0bcaaebba968b8329393b4cd1470c297e43d8f0bc90a31a9ca826c99e13e32419c930a2aca5fc5657709f17e6582724fa1e20c5f4648c0ab25f9421dccd0ad8339268981844993e3c88a83eaba1da5dc60c558bf63d3923cb5087b0e2725942fcf913943d8f0c0a7a675591926c9860ad8931830cc9f61c0c511e7f8648cd27d872cc11615b0aec391e2e2529fe0cd21456ca3a2639e086c395723c10a5a94a4f851c2140ec8b1572a443166c78898b35fc872fceb))
(br 217
(k 8 12 0x1fe4987fbae04993e638d60cd27c658bf8dc95709f5fc7fb1a638660931fc23e6693e18724c2c2c686fd790d6bb9fe3268f98e22e18e7699ea58c789c9da2fe1595fc14da70cc23e4e4ed33c61c4ccadaee4f98e0a10c393e31d49334302a485e479302a295210e10e1b2bb97f33c152439872fe49a7261a1e2f213e6682fe5dce51fccf06730c1ea12687b0e0c22746fd7913928a678605456445149c9eabf8b895909f32c2724f8ada1e7aaee639560c333cd381796dc6718114a85c7f51d93054ad20a116a4cccd152be85a8a288eb26428a691d2a40c323c52a8a66af215229a458548a699a618548d919a99b02c7855d150b1a7a4cd8d19d1712cc1846caf26b45e45494aa28515916057f0b30c793e1327fb561563f8618991173945a84558d31c930d68a56353361cbf)
(br 95
(k 7 11 0x55c1572ba518c3139292c18bca66d78899792b229252a82bf8b18a69491152ba9e88e96375c58c30d1d7ecc90c095d096518728a69b24484e565196c69fec38a285fd6318d0a55149caf2a0849828d8158430c3fcb5594634d693330614533424d1d1648788e9452357961c3146e86054d43c302a6b560b5214634675594e48d5a58f)
(k 8 14 0x7f89f61c29647c558152c39b27f8fe0419165c8a91873ac2b2bc899b1e6693e6585a8cd0930a119a4189e0ed63c8b0ab17743c8f30c1da13ebf832d8d3fc3a660cff06747a9774e4ae9fec68b6c38196769595dc1831d415ca16bcff0504ed12660da747c8315917f27c5fd1f2ac0d3852bae498ae1da75c9f61c302498c314514128a52baebf8133675590ceab2a29ea3657743cc7069c215590bca2e14276946568459621990ae769660c2972a09b232657455d171da66a960910dc5fcbb8fe3345dcc72ac03f946ab94b5e49c9411921391795057f0605455e577564152a08a0a2628a5042925488e28a5045728d8f43ccf))))
(k 7 10 0x1470e952c5a41bab0a968e82d25fa8e2f2a5a4219a1b2c081d654af2b49151614854d06399e2b687865833c8743d8f0c719e226be8b28638c319ebaa1ebf824d0f06c9ea4f8cb186c3a720ce054887a726c8ce22cc305f9b2758478eb2c609f3a4d923e6381fcf11792c65dd4b09f1131fd8732d41)))))))
(br 163
(br 105
(br 85
(k 8 15 0xa189081ca3ab7e33545057a9a565330c7ad26a43aa82d985a4af36e0ac9693d48f19e28623c564e91693d4af67da30564f50a296a17aa0b1e478cf0a192a204264274c792a2a4e90ae979514f52bd935dc2db0180e190a3f8e195ed2ad216911773c7f15ec0830a8993f72428270b4a266c08336a41ea395810e91ea548ea1793945a961117564cd6cc29266865a8a0fe7081fc5798f5a4ac9ea0fe07e57b5e19f33c514898fe0af1b4679c20fe0da578593d5790d486a95e9098a2ba0a92ba8ea9214b5a4c08aeafa579d2d185385645155d15d4741cd653d4292504e10658e6a28a2a26728fe0930dc5047f33c1ac31428a5946a91d5747d3d416a5749515d2a4e92bd935fc2fe908e50e523c17a3f88f07f33c5fc3a8de0e55149088f2655d13f0c995d3947f0e10c7aca7291e5a826467d9d2a4152b482a51f514e907f11e384574c98cb514e55055b)
(br 73
(k 8 11 0x67c478cf8cf11ed58bc8bcb02117214548ead985e5b31431b35e4998ea356beb2eab869d791796fc152a0b1e1976a429a2d4f937e63d791692f26fc5149f89f952c789f85148763d97505b308e91e23a11e5aaf20bf6fc73c5e5a52faed84fdc10bf20e135745a4b8852c8f5e54164d5b0ceada2ba27e575453de0fe2be030a709f997504df846e5b2611d28a8a99717923a23a7cb0210a4545e59702c4e145c99b0226855ccf0fe0af515330a2b3a5b48eaf207f64c54a823c876c53b262d2674a2a6614564c675a55053f6cd7f)
(k 8 13 0x1570fe1bc394292394b31f45fcdb8a28ba8a6cfa822fe2feaba2e67814123d9f13c5fc5fd490b907d2d4f51fc1752d4a0ab618a386379a35fd3f1791170e12d47505496a45ccd0bfb860b567474b5650d7d0cf11ea5aae43855d7f02a57f19aab99e18f07c33c3d48f67c3465055b1331495057f4fc0b55948517f3d47f0b51d25e428a8b8b693d2d4750b52f266aae43b6631e30217e1573847f6cd7f0384574e968c1fd935fc33e728c9945296a095d5dc1e407d3847733450d7d55c2eeae832ea2aeea0bc618f0f95fd176cccf1570cf95733d77037a960cd3e4628c08f55e43a4bcb2e1f25f5c168c5149095d32ec9afe33e63de3066aae5dc5042c45a9793841f22147f3d4214e95fdb321c4b)))
(br 103
(k 8 14 0x17a7281fce51bc3845d485074ad2548385a52f2a5a820fa1835b42eeb6af27294e2b2514604a2982334ed0a0afe2965755b19514b0b6b025d4910af5a5170a90a95a4a5a821c20d595ebe8b75a490abac187286c83dcab76c29a8229d9324c5fc396bba9617ead81843797e34ad78364abb3ea5855cbf05059f56c1dab686c9c2bfa962b663cbbbc6258c79570ab9c2d78578bfaaea5863cbba6ef18ab8db95769455cc7b861b234a5255d4ddfb18c4dc3b4c505e57f52d6d0aba961793953765c7b68c314cb8394bf0539ba39476a96b68394cb1b21f247476b0206ca962a5415a419a8e941574e160ca30578574936ac2d2574e58f60d915e37a96e19b30e11da14d935fc6acd983346c9c23b429b26bb96639e5dc5dd5738603855d60caf2ad43)
(br 101
(k 8 16 0x44d491f48f9215a437475aba57b06d78c18c18c19427b97e0ab1fc1bc44c63156578b765c1a560456cc9bfe5f85f8535690bf55d131b30a35dc67c898a35fda33262d2575836bc64c3654152c0ce2fe3f83348eb66ff97e30251464c475815846cd57193306aeb5e3265054b1641491fc6695613ea58a5af20504ab5fc7f15d22a14d294d919a4fb5e3e8bc98107f52c52c1e40ce4f8bf295450cd13d1cabb8f9605591970bf604a5aca2261cb28da31772b25253355c2fc2ac27ad297ebf8346bbb5e0af13ed7b9ec084ccc195ecbaba508a29cb1262d2c1a3e7087f831e352bfa66d985fd3368c5f5832ac2bc7f8335a3306bfa961336cc63cbf8bf95b7fc63c79d7f15b7fc592fc2fed18c1a82a5af20b495d75ca5b068fada0d98c660c0dd141365931fc9352c374708ed2acc5)
(k 8 12 0x2d2a087096acf86e85f4e55b43022d46cb3e2bce15fc2ba1694cc4cce5524e10c0afab6b061834cc558508428cd5e581157181284a509323c2b2998a331463c2f2504a2a66bf8708c7b3a0bfa92e1af2315835b413e2ac27ccd0ae9324ccbf38429624c4cca58f6bf827cc9a96bb9b25982bc364709b316950daf5dc2822d25b53313ee38669412fc5a41c2e3870aeeaeb5ec196e7b80c629c898b36cd7f16d1c229c2829f96ec18cb83fd93074a66c1bae04f99a3e83fd8350ca720c2241462bac1992a1827cc93846cc1812d2d9992bf966366302302b09690a0a7e1493746495eaeb065b86489311203198327cd905653311d575833254302d49f324e120daf0d989992639e378a75fc1ec0e5aba565931612b2d9926bf95e9b833e5fcabaf22cc13eaba66d982da99b663d87b93f1411a518128457aba7096d02f2b69ad27c58a920d25c5414cc16e6c86b06c8f6504c529d832fceb))))
(br 139
(br 177
(k 8 14 0x669c20a138429256c60533384cd0269aa7897e0cd0e512c31a70926c3830670a920f61890d2504e124caf67c2824985b0a0b6672c3305b0e124d371791813a428a498a489360c999c25fafe638c0865cc18a694128adb9422bd8f14555c15ec48ed18a159334638564e1394514ed30228a32e5fcc71e2a4af234e75465c2bd77514181385a707289378d971fc5dc1fda70a365c31d8377c366c186cd4565d7f6753718334e18e1655e5b71816cd77057aee0ae9a924cc70932bd8365c69c28ace8ceb6e139605b35dc1f2498af65dcf044859893384af0c19895c4385595259f52c60c24c3947f1811e3126bcb9ed38594a49462daa281c2a4b0630c60c9373c28ca285258373c370bc9453947f5fc1ca3c59d1393a428c1cacea8adb81426194651460c22cc30bb1453049373c4f63c60c504bd0a5176a4b3e063c8f385450f1535572fccf)
(br 171
(k 8 12 0xa707097e19b96d182bc6f05d93e2fc331269982961ede30bf0515771bdaf296e59461920cc2ec19b660c96bc3c58f1bd4333c19e31219e508a699a2585f8f6518bf849b0e9998e17f1fc07950ccfb1e2862869e9455dccf14505d8b1204bf07f0e14cc6f03ea8a28a44860577384cf6cc18f594f799e3ded98d1833d7723ad9b02258b29450e14742caac8574e1475ef06fcb10e1475b36045d92669868dd70f51923a470b3e1c24782ec788499c2cf88f0cc41824d3d2923c427a5147914515968d81384d317d2b2067949284cd6042926691e3a4524f12fcc3)
(br 173
(k 8 11 0x63cbf01c2a2a6e3183f8c772c4ddfb33ca30c78394ab61cbf0c393e31e11c708ac8e1284bf32c12641875d9730e558bf0384932fc524a09452ad7f31d330384a12fc38449937070946bf98e36e31c0e16dd370b29cf1bf31d4b5dca333c31cc38338498658932d45db0e37e18170d970475cf61c9331d3d03858702bb864198ea49fec18334e11331564f86080cd872ec61cf118711e0e2302c498e74850874aba304dd3fc6dc604c71566784a88b0708f122dcf0e90c0ba670c8b61c3c44f2fcc3)
(k 8 13 0x1a66ac34da31870d317961db30d36ad6d0a0b06ae8698699560c72ac1c2579a6d98c08579c21bd835643065186245e8af1ec28da30b36cc5658331c33c18e709616cc5658330d3701593962fb3e5799e1860e11565798f33daf05595e0ab2bdcb34c0d595e37b5ec1817612622c669c23a49f30d8750c2ac2b20c11fccbaca67a860648fe1c25799e2b20d665c67874896579a60e128a2f43845e559604cf2cdb309e8b4a926a81ba53b3e27c29caf32c1c25782da9e82b9894e5773fc1af4f57715e0a93845393e4181c2cb95e3fc2ec3a47095e1811696ace127d9f24cc719f09e2bc65c7f828272ada11a7f8ce949302acb3e49832edf89e89e2cadb85087497a6387887f9c257aee0f115c604e10624573fd611a52f2b68c08709962bd5967ca333d8306593e0cb09c8e91ca2b8585af24cc760cff61d4b))))
(br 127
(br 165
(br 93
(k 7 9 0x35249849866a09d229a2b617964c5858724d416cc2f2585870c630e34e27edf88eb0ec99260e91caae853aee2721d5575495fc132748ad9615341dac0acac3b06c48c38518c61a72fec9823a7a8a0af2c9b0e4985fd7927a1aa8e8535872f2d48354534e561d7d60d6d)
(k 8 12 0x34e60c24c0c61e55960d7f03525b54169d930505a71fc2e453a265581fc1b22d56564c936cc2fab69cf0c11b24fb06c382f23f9ab64c1429e8ac8e14e5835dc292c183b472d4113c0f11c2acaba19324ce5a8257afe1822826c8e58ae8ed60ca30c9a822ca76a86bb99e30e17f2ee0e11fce3b0ee58962822b633d7f056d5d2f2dfaee0e15041843853d1fc53b0e558c989fb0616d72c5585e5bf0ae2f253b2617960453b06bb9060a5052a82d388e8b2a829f8b68475a56fd7f08fa821c76cd6505aae235a2da5293f5046245b5a71c76cd6508d8764c5fc64c675bf4fc3846a8d787d6243b4b6aca1ba3a51d61d8324c0f6e59872ee0ac8ae594e10992fab684c9bf02b932d48a16258328cc7))
(br 173
(br 195
(k 8 14 0x16ab49450ceb2e242c4a925dc6045a4c0a7a312a4b06156063a9255a2617e1d20b6708432926393316d0d9196c78bc8b6b4e63cbf0b493a196c78638b60865fbaec992619622c22cd91da3125e4389d218e6e986a085b82dd4569c5a4c485a5451894f4b518f50431c5b156eb81ca5d88f2d4bf04a8e511c504394b52fc638ab44c484574574b496a9e86b472b2aa48d3880dbf326c48384b50c73b4b74e58303753962425463b560d91da374b70bb0d94f43b46ea72c4ba617ed18574b51813641b25da920639ba5ba72c1986b28234728394b72647682546a8d2a3a4c832c9f2ca76926c18498634c72ad33065cb6b92314d90498bbb125b49f0c496d27cd53c4768dd30d4d)
(k 8 13 0x5086730c514a08baafa16d5142ec4f8b75a58f0b70ae933694a098e9f8ba8a2b1e2665053f06187b4cc5c4c994563c2e2a0a7ece9420a0850a8abb98e74864c618bb13c16d0e52ec93504c199f31d1f0aeb06186cf860cc74fdc320c3045a8505130fe678c303a4c367c1794e4a099f44c3a4c30bd1591ba7aa66bb8a2899a9219f30c99bd62824cc1d2c4986e1afe05aacace84e460d69594a09ba18a7086058328238e419333a53f31cab012663a82c981ca99a9a12630c326b6a66a0b3e0a167c44c9998e18324c505132667084ccd93157f05a59324cbc9330459e26182ad331865342da3a462bfe2da186a296975d4167c266b684cdd767c1d7504c37fc6763cbf))
(k 8 13 0x20c7b0bb68cc991f0d9b5e35ed18638c30c768cd9b3a1c261d7917911f60cd1b221396bc385795742bc8f8ab05b9b2c3adaa682ecf1b5e0f544c385812ac4f41b76a5891812720c09569e98e70b5ec181c2c091314575cab64d59064a6614614e41b861bf16e31299ab2d783154d15d15d5946294ec385b8ae87296eeb84cd4d07893e6a8e902d4d51caae866c397615d1423127485085655d3a5c31590e9575af20c594594e504fa92594e11333a4ab0655392921d28eaba16d674d7a9ac398e9f819cc31560f7b1e2669fab2d786c8c31931822bc6195607699e30d6114113368c30d83565af5dd43)))
(br 187
(br 97
(br 160
(k 7 13 0xb2942708c715b17a6986984a82dd5b614e102b689b3ac788796e31a18f2748f56411e5194a7c9b20a52f4a68dd14514a564e90a11392f4ed2ec384768384a6a722f25b54556c1b24cd0f0d914a3b4cf58ca91591593a42f49994d19676aba1a60698cf245590d319ec78922c6878266ac96343cd9054b2e6bc15b63ca95e443cc532cf1)
(br 172
(k 8 14 0xd34e47c8698f967c3c418e9b9b218e7093e1a68f86449c91e07cb3a9c9b23850f0d91b31b23a58f019d3767c9f04aa8a8fab635e26e4790f58c4dc73c0ce9bb3e4f91f60c00eec09c29bb060a6945364d30771f2077364e14dd5b15726e14534c9bab6c791e17655c3a47098e4f8cf834d453a411e284cd22a7089e83085e8ba909e267b46171384a183644f9e250d210d30c08bb34cf50d33a40f21b24799a04793a7cb0270a8abc82fe69834ccf6bd5709eb5ec183a589181385635743120abb12d7aba608f10f517a19a31cab0bd43d3914d2c232c6d4b09391661ea639c219a5c543514ed)
(k 8 13 0xcf0d6b4a22627d8763c34d434e43742727c9a619e6c82b86999e1a6c08698dd0c09a6748bac7819a3e98134c50cdd03b91f34ce903c92a2d4e15f447c47c6ea1e5b85a850d393345d81ea9c99a5987a87731ced51430eb49a503855770474b020cf58c18ed298756ca1a7216eaea7a19e08f28c28cb71926c863d810c09b25482e82a4d35f41872ec519b25ba8a1b22dc31265cd91a6c7a727a834ccf02e8a533ca909c91e1b267966067176d998910f5b49f3c41452a49c9a604a99e519b223e2ae47cd35f41465a50f23e1f26785188713934c4e4cd63c5d0d914621e6396e0d92a418e4fa2a649c217232c11f142b899e2ba08f8a133d712a42e254b725c8ae8bb09f334286678ad99715b1e4e12a5795140a9384669ea32d393b54d)))
(br 91
(br 103
(k 7 11 0x44d0f10f58c2ca6389c959395370a30af38428ab19ca37844c5756343c3942ca728d938537048a722864295626e1c2878638d944c374364e128ca18c21ca2c660cd90f71633955d1bd4114e12218e58cb30514a0a1eb194650ced)
(br 99
(k 6 9 0x1b9831f4cb8b194632e14255a665781b23851356c396624d983e65c87c3dab6b183d8ed1ca2b63b4674e14e42f2674e15141dc3846c8f63660aed1956a682f2659ca02b8832accb3841ca2587b365414cd0f)
(k 8 14 0x1c221e0c53846c96d6cc19a8fb06a68c188f85e8409c2579561c23027acd909e9b2c9a1eac8504bd0733541cc3185046365cd90731b27084089518365c8306cd416bc1b23858723d8f14d47c099ab266a8a1fb3669995d5340f66cc428ceb266ca8287ac62662662666a9561562c635699b0ec78318564629c23743667ed4d2826ca6615d5343654158d0f56c4cca09870ac89c9c2a0b5ea189b85b06685b18c61daf27c60c504504f718c505431334dcaf05703654118ccbac6036541366898ae94158c6356d0f3ac47c8781ccd184b43c1ca878af0e515ed19560af47d835342bc558708529ca3661ca55b2687ab20730334e543c4b03b8e543cab4cd5b0418318832045db5e0e55151f01893ddcb20ce50aea8a1ee56d4118d0f58ccb)))
(br 103
(br 118
(k 7 10 0x1ca0e519a5b4b3179156a1a8a0a338452d434e46044dd5d1430e12145e8cb4e41ca598a306d4c15c455cc79caa1a8aac815270b023c432d39032eb2a9659847ce158c595435154d065ac606594623e599ca7082acb32c6a28574a944d41)
(br 83
(k 5 8 0x6c9a61b29b8a68bcab20d92ae6986ca86a282ca2ca9ca96bca2672857539172334f1)
(br 160
(k 8 12 0x1b28994501b27c8699cacba8a3e80b31eea59b28e8395631a6a28698749b2898de078d9758d0f26e2265144b1561ab44c3c5a32861e21c23c59d057b2e50ce5b5eb18dec78a187919323c58cc1855b261b8c98f968c1d28e8578a118a468708e52b43906754b5b42e5432041b27c88f89e9b24a87b8699d217a2e4f112c43c0e9364b928ae78cb204530f123a3842588f0c70e10e92f4d944c2b46c85088118c4dd832ec7d0728f128c2c6c494324433ab19431691b2c18a18e1764790c19636dc7b91e14b365131bd590e10e11392f5610364e11568994556ca1872cc19b26ac11356dd70708f16755918432c6c8dea58394cb18310f71c674a198956421e78c6318960da136414614576c3784b78c625cb43d8f58ca5)
(k 7 9 0xd378c5584a9390e91c28e8c48d1b2ea6afa23a648302c9a6e19d0ceb7e55b2637ec1a961c221ec4ac6ac85582cca1172708708599d28e88e8549c2648708604ab9c2a68226a59d215270a3abe81af2bce158c55c9bb460a352d835646f))))
(br 99
(k 8 12 0xa0832dbf52c64cb305755980cd1a264cc22665c2ccf752c5042ca7085a9ead18564e11593a49e874a8289ab61690f5196ad81dcb48509ca658704770ae7ab46a68c08830e1086f18a08899694e5b30a09c2c9ab299a1e29667cc98534659da1692b232c790c91830e243d59604e14cc1332044ccc93845042b65fdbf52ce944c9f0dfb26070af2a58fe08111c5a4282bf8a09815e5931ac32611b2e698346be8b48f53254d0629c2062a727487dc451791c4e1605594ccaf)
(br 101
(k 7 15 0x2bc8f8ed1b92f235ac38c4aea16d6740b28798f5e463cb698ab485790f10f15eb485f4af07d18a87857b1eb6b4615ec1a9a33e44cc08878bc91f34c1306602849ca263f91f04c39c0630a17a27d8110c0fe4f870867ce1604af68c4f42bdaf60c2bcc889e96d67443ca0af23159356427202d93e66a8a30e1523950f53451470a829985048fb3e1412663f90e69ab6040b2e579130a0af202334d7f14e3dc1063dcaf65d930af60d4b)
(k 8 14 0xcd38411ec7833a359c21527a95e1ea1c28fada2722821eac8845489272fb88f8893224e5d923c2ea5ea263223229c8e91c21a4322c79f2c0ab20c511e1c257a9a0728f567c8f13918a23c1c2cfb0257ab2d1867c7f15947c5381eacf91e19f4ccaf68c0e53bec791e15928a5a46b2bccbb26a18bf85e8ae941204398bc85057f0815e5931acaf17f0a09021ea2595ecba9636e17a18a5e4f543c604a08a0b9e23a314bd099b3a28abc9ea0c92145e82f47d1395e4629ea87829a999416cd1f1fc3943b87285a90ac78ac99d18f3c4bd0e147c8f56cd3))))))
(br 193
(br 97
(k 8 12 0x2d2a482fd9f2baa0bae29a50419e47cc71b71bc2b2508acb8e5fafee1806c8c73858133cc7b6e2f23d42fc2ec9f0bc9b2c484f5813855967d37070b1e1eaa485b49f0b52fd3d0c0b1e2fa63d494746a4518c491f3d4384c7a3a1f21b2b2975242b6a9a0f11c25f91d2daa0b0e15606dd595d58f6bc05d93e0cd1764fb1e47d4d5b40f55749f4758750c0564e131d4947c63c2f42dcc761c75d3723c0e16bdb70f113c28c384c74dccf05b8604d91d235278b125b4254549c2518478a50c50a918ad296d63c672fd63)
(br 91
(k 8 13 0x6045056d05a94929a504eb6fc9b8cf15d47c604eb93713d2925345b489a82c3b1e0af0c70f982d3313315d1bdc30ed6bd4d11f11f6bc0d2a7309a825f835ea0a723781420f75351f20dc313d1ad534272cea825fa66c793714d2820d9504f713d17952433a9986c8eb2654d0d90b6b1e7082e47094265834a6c8bd1ca4295d3ad412fd8758c3dcc78acb5e16163d8750c5a42b25099d574574505596bc5942d8504a3266c797e1955749082baceb2a5b54919d0a499a314ceadaa68694852baa0b0e0e520c898991a74cc1815a461d6d4cc292ac8c3b02aea9a2261c2559370479c2181574eb0f4aba898a361d650b685754918759513384093575873ad4131d3f)
(k 7 12 0x749ab4754b0beac60af5654b1bd7f11d2ea58c0c99b2bfa3a33a56d136841e2cf8bc87c8ae9aa0a61bcd4b12b1afe078b12b1a6eac844cbf1134e4a185f8530709520c8b2ed7b5237ac6c7a8217967c7291d1462b2a194e0e5594575591650c4ac663c59537565390c705d92231d6315d18f2da196b19ca70913504ed)))
(br 103
(br 171
(k 6 9 0x1371af78ca1829a5089f3345f408b6cca1534a90c11522fc514549a6748bc843ca958c2f42f4cb0bb3464fab2789863025943c5590e509f1caa1833454986a68bc9811764dd65514ed)
(k 8 13 0xf187091d14623a64c559a63262ec3846c95289833a0a6c6926c98698c68bd1cf2fc699b289a720d364c1a6e0af20e517612669b2644d6d51541089a1e2b228d391650e5176a08b28a11568982f2b2b4651a8a7681c2c08d368c0cd385a32fc34d1308b02628a5e42f26ca2668cd313c1b35fd590aca72524a6b021c25b5456dc302ac8a699a191624b69e22ac126a682ed6930228a5e5b318168d5934d9f30d5b19d0a69e21e21e2a6b3e1e22797e0286cb8de549c21962a4f12ca8783c50f0a6a1e49827828c78a9adb828d4d43c6f6c46dc4744696d19a3c4bf21eca81ee3c59d286318789860f12eacbb5e0af384728284e10932e4d90728fa16d31a6c8e51859309eafe28a29a6cae21b23956d2a40960de4997217a2246598678a1e0de146258ad8488bb76c3792615214d624314ceada789865fa82282182618a69416dc514cbb5e0f130c395650c32caa28548f15050f3b563))
(br 177
(k 7 11 0x176cf8e18de23e374282549c287828a5d8a36dc8796e1691693d4d91c21e23854106c93323e458bd28c1165dbae0bb08b282789b2312748662723ae28cf11c23791e09e0f10cd152152ce9c2508594a6a721e2a098a149272c08b51413c4e956c21e3354d1ad35419a56581384294365593a53314d0b294d33422c54a8a708e947cbf)
(br 171
(k 7 11 0x1522ecd919aa4870a8a1a63029e82d4a915b334e10a9145304e95f40f119aa485b4f14f5b3069834cbd09f524909e2d992601127a97a6991e31243c9f2ed591212861990ae66822c8f13e5da8a0e930424c3a55b21e6c834c8f0e927cbb4f5650314f52ec0e12a5ab24c12a6c8cd1523c4bf1910e10e13648b23c064b0e4dd9f3645b40fa5d8c52da6a9e219a76854860533334e127d4d)
(k 8 14 0x2ec47b3e68c11e17651bde17619a2ec9f67dab02edb3356b691d58413963499b6e16e8f84cc4f0b519a5581da181314676cc605a367d3714116e0d91d28eb1214d19ac09c216d16d67c5b5416ad331d733e3ae16d5359f22c1652da6cb8e1bceb8a0b3e27b46c393e29a16d514a08b6a9a29a789b2312748308a6a722d459428ccf8cfb46a699a708181184669f26c8cf86d385371561395645e8474931491267080da4997629a17ab285eab29c9b27c9a647854873d134e45944e4c8ab21876ad4d6044e4dd0d904591a34c5aa722a4514594a695936447ccb02e8da1c4a1334e10a90ac9b2c09d21a65345356d0fc9162da2c991564f12fd5b))))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 279 (0x200000000000020200d00000000000000000000000000000000, 0x2020208000005c0012000000000000a8000000000000000000) :=
  (br 91
(br 163
(br 187
(k 8 12 0x5e5330cf0cf23c2ca3856f23e3f96614115e5bc8f90e23c4707b8364e15bc8f9b62825bc8f83f8af384cb20c2661c2319ee0e13dc4cc1c24199657b1e11e1fc31e2cce10e12bcf714127a27a70996b781fcb333cab06c8a72cc141564af3ad3705a8f52ac282bc8c619d2f2b48b48c8b822d2d98c61813445a4f52ac6b16101c2d2a8acea8257465d7933c2c27acb39b723c08f12aa296a1790cab4ab3a8a688ba81a2b0b3a5e569504af63c2ba514f51413843d4a0b6e16a16a688574bcace7a9412bd1f0ae9a52868e87a99506a59d5a55d4f40e18148f11d345415bcd3)
(k 8 12 0x16527a34a50c694a1b5a7585a46995e3ac2ac5245281acd32bdc707f07f2146b4d33ada503acdb34c55a868e832c6995e3ac164428345691d669b821a61337ac69890933294524364af345c717913717e4cca53ada55642ac418384bf26e4988f82829fbb6438eb0399a250447cdb8e7849b7e3faf2d989f95669ab61960d2aba9f96f34c23a4186a89e91d384ab0474836744ccab0ab7bccb0c08f54f41ba31e70a2e32a5e445dc180d4534caf0cd8d35bc27a514d32bc14ad297e75827eaea3a15e4fced836c55ae2d289fb2ea2a26b385a4aea924f41265783997e75875826670a927cb020bf3ac0e6d987095e2827590a36650d615642bc9f85793f0dc998a744d83))
(br 160
(br 187
(k 8 13 0x15e5586346c8b54e46cd693842de699d6a18364b323e5e40759b2d28e1675370bd1873643ad750eb2ea9c89e96d5a543584075b3ad296d2041b25e5a513d385b90d90cea1e6385d8708d918e5999e9b8b68b6b82196365795bc34c3642bd6933c7f89987595ec7a86ac865c3ad6d2041fece91f2d40bd5b5c123eb781762cccf5cc33d9d4dd5d18332e30604f58f1b6879ee60da536613721eedb2ece87f93730e171634ce8568ed5950f5e40d95bcdb50d63)
(br 193
(k 7 10 0x1871a110f63d5b2de30e0d57a56f09f8e6d989f95e31e5bceb5b41ca3b56f073073385b30b79ee09d2ac659c2578b79d6ac81b2ac85d8c7574db05098e2ec11ec39d6ada2634a0429b2879af63c31ed79370b79976bc9b95e0e124c4196f2fdf713745c1965f86c85c8eb889384cb43c38432c5f8c78d92e46b4eb43c930d90893845d8899b605b18c498893ac8f61d63)
(k 8 14 0x18e89b7e9b8598d315eb783dc3b6879260a12ad1356c34c8e99b0d32bd6f0d78c615b5b4a19af05b17e4587087b97e43ddb24d6363c37e89987076ada069561664b29663821b25257934ceb5bc0594bb44d3f5cc21e5a5590a571c5c417e598d323ceb5bc286678bf0ce8c615259a1e031b461ee428b7ac2c391e0851227b8bb20d6363cdb05bd612bc6e8b182b6c796f56436d632e4e50266c795eb9863c9356c32c57ade04ddcf31e6792631e1b2b79b6b19c28b823ecb842ab215e3ad4315d072976b0a7eb984182ed7318c13f67411d1f31c31ccb98f14531e9fae608b16a08f3944f63cbf1a701d6ce88eeb8c61651654fda70ce979515bf0c508e3ee11b1f15b0e499b305d8c73b46e8bc86345e5455ccb294272956ad8b9875c1986897ed38cb8cb2cad9b0e2e619e259b31870af21c61c2d88375c1166c8e52fc9363d6305d9af18c08b10e6585091f394b366c176594564a1394ab5bcff)))
(br 172
(br 187
(k 8 11 0x4dc6fd450d397d23a9b8e08e506895e21e31d376fc234478a733d455e42de604e513d31a33c382ce9895bc20ca1b7e68d3908328626edf831c6696667a8a768226d2b3a0b7b3ab49022c6678382cd963674b99674e4a280d6df98e0c744c5d87296667a6eae85e59b21e5cc5142acb785599b3fd9d087a7221e1c27fa8ab981564199627a7b8eb63c8103b5450ed0cb394674d94f5a50284659daa28cd8658af2ad3d3843fd436e411eb783188d2bc0e11ac3848343cc74dd33)
(k 8 13 0x31d136fc2cc698af5bc2bc484a18474d95243854534421e635391732caa29dac784f49f82cc16ced4f4575493ad6f16f075adeedace0599da2c6a480d93d4832ed3d27eb7b4e28a16744c35431247b46b19a211a3a633d6527a37e0cb39565514ed63cdb024d6333c0e12bd730728b31695cccf58d8f0384d32bd670d30e12bc36d635bd1703553351414545c9358c2e617324c4f73d5b06957917656d450e51da063926e98bb5753d18922e05d98ec4aba9cace1764e56f0932ce6bc2ca7295604724c5d815c93156ad98e9f9fe04cce53fd3f26e15d4fd150b099b31246866c675bf3b4694c2aba2ce8baca22e4ccf94e42ce56d8107a8bd36420c399b646863ce522e0ce94e6cb2a10a2ce63abab285a459cc716f29d5d0658c7385333553d16326e3660e144c5798e9f88b95d0eb4cd6f52583))
(br 178
(br 164
(k 6 11 0x23a34c89ab65bc68d632d58f16f16f09521e61d6369c514b199b2f206b2ccbcb0e4c8b794e6d82dab795e2e631c18e709b6b1a2e11f6949f95d22e27ecd8b78b18c796f27eb6b3a11358d7961d83)
(br 162
(k 7 11 0x18f0d93fc33ac786ccff0b6b3ac7bce2e61796cd8719e1795dd0f65c196bb8d296d63d1f58c1c26dc8796a179394ed02ad8718763cb51a747c0e12ad875e4ff07fb0e31e19ecbad2126bca2ead869c3527697963d7311f0ab0cf1febc8679daff88fb6e16a254af5dd4311f34e2e661d8f0af45c3b68faee1ab23ecd87095635614272af219b0e12ada54e445c37258461c5f916394932d4d93fd67)
(k 8 12 0xbc8b19da1a730222655b0e7f8226cba1e2c644c3b45a9fec3b0616f2accd8306b49735bd950c7ae6b183fca70eb02bda363cd32d4254728f50678fe5e9dabb82d5751672deaea3aa182ba89850db30c1aba899b61b216720c284574c0ace498b331cff4e461cb0a429f861cd28c3b120ab61c61d831a563c30e9c9da3528bb3a27231e27260475b06c3acead832ec1a262c632ef29662d230e5dcb4b4a2d2cbb3a18161c5dccab4ab3aba19522ecc8b78b6b1272867876aee58c0d95dda5336caa720f55dc8bad232a58d5d50d3d)))
(k 8 12 0xb6a922c6a280ff5e55b2c6a28b6945524d50af05bcdb3d470ac60af3d47fa7a13318f32e80cd30d53fd670cf32eb1a8ab88b786ccb196a163514d163c2922c6a29a26d89e832ab3a8a6e8654cbace4f4a19d67f85bc3846381426c9c26dac6a48525790ff356384cbacea28ae867ac6a1a2e09345c56c2dab4adea481c2694d9b1ead8d2ac6a28c69610b9b4e61c5849eb1eb1a86be80eb2bc1213459116a5eac2a182ec57b1e0fe0cb344dd3fc5ccb095d33d455dd1d)))))
(br 105
(br 139
(k 8 12 0xe132c5386c80f210ecb96674a3a1b2708a381b2bc9caa2865c10e59867c3b24d473a51d05bca38e60911ccd92cc16a33e1da8e59c933857f1fc52424d4b1410675245385e57f0e123ab99260a499a5383848ea96498becf82442f4372cc2b263c4b139296b99561e2364514cd29d7733c09eb02d9b7e027a8e9456cc936fd8706047f21c1c2d987058121c3846051d039a3a695610f90733455967d7f51c0e14f463ce995918134aa3a8acface5f88e818c5949359d4514b04b0c60d11c4935642f2a585a446926b3a8a6c8499772de28ec8850ca3a2a365650c89655a4e1815633d7752ca3b02ac9d20a09566441e459cb79769cab2788a382dea38648c0a8e0d90ecd83a56f0a3a8ab38b789c8a3a8ab3b966cc4b0a09495bc59d4709e9452964088e93d32418f5156751de31792b233ca3b6631867ca1ae60b14f49c8565af31e35f0185643567d4559c93384af)
(br 103
(k 8 14 0xa29730bd2a427a1591c259a92b785e4a49562cd4744c23c27a514e51c2598bc9732ad7708e9595bc565770a283aa38f12bc44c728226a491e24ca9070a922e6bb8b994944cab06757756418d565392dec78898248930ec3e46b51caf0a2b7e11d52465c9312c2ca1e25e9724384388e8a38db3848f0709b60d93854765c5648e976bb80dd3e5475142ed592bc0d95dd592b6057a8a7c8ae8d93854744c7d0254af0af09c92a628b92ad59070aee23ab79b60a921c15d28a4a8fe0d96741c33857f5159b2bc16921c67d132a48f01ac952bcab51c535042bc2143f8870268be498204a92ca47c8f09308723cbf09112644c1261d91e23e24ca90a91652829c85059b0ab126daad24a95a08f3648f8af2cce10568be21c15a49ada23ebb8c78a4a8e899ca5a88f867d592724281b2b7ab22dea3a260bbaa6ca854c5f547514335495e428e57913504f909c95e2924e4cd3c4a7)
(br 109
(br 83
(k 8 11 0x3a85f1b210e498b28931b2ac80be3aa3e2724299a0d95bc33ab7aca1b25dd4744c2926685cd4516f19d4fc850a3adea4a267c8bf93f13d1894e56f05bd136fc2bab790e1395bda72eeb285bc8713d2fe47d7754c27a5145d13d6447c83651333e4f427e43afe16547cbf94527abbb4a0c28cfaf243afe4fd9751cf50c09472fc65c5f85e4b918a2fd475fc54ca485693d2920b34f4a4a8e8984e4c517217c7914928278c21cdfaa61431ab205655dc8f5bceb)
(br 160
(k 7 12 0x1760630fa274eb09d0f924481085234b31bf11351c2f5772ac44c106549a2226106759325f88997f29654cbb98e2a62decf87322618f54c2cadf82fb1eb79d615a15307d2cc810a39664c9b22f4152274598b693270a3ebb91e15916d5145b58d2e42ccbb8b7b1eb9851d7f2e64982a4b3034952264bf5241662fceb2f487)
(k 8 13 0x7303190a5c83acbd2444e9662a651c0bd5fd4744c37ebf89eadebb9560e12a45dcab31c2c2b78a296f51c54ceb08e87aa7ab791f5dc8f0b293d59c54c2cd470b37fc87afe23a1ea9e8a38a3b3aa4ade21e1475fcb9a8a9f90e0c717ed3847b1e5dc23c524595453ac5bd7754c6fc2ce5c90e0f528a438a29d6d3859cc0a7abb8758c694b21c59cb7b4e37e5bd7756415617f4fc8711e2fe5fa8aa382fc8790e1eabb8305390f5514eb54d5d11f08f14516d524872ee70828a4e57723c14563c8f21cf5049a8a11a2b53916d524eb1a72ee0a191e2fd455f423e2fcc79775156d59452c5fc3647ab1a5f545292ac8a282fd45575475e4990bb0a3a2611d1d4468e6598708bb9472de7a9560b30832a4e12fc2cec7863d536cc398908c7a3a1b232217cf55157723cd1)))
(br 163
(br 85
(k 8 14 0x1450bd4116a1491667294e27a0e63a54523a09e9ca6587297a8981a2a29962d2a49c21e237e598ae93208932c5e8b32d42ea5752106fd7752c23473514a49a203c8c91f4b319d2f23a94e7a824d6517a2fea4a7e13d066dc139474a928991d09e94132c5a5493841695753d1692baa49eab78fe0233d4b78708689ea1ea1bb1e2de14956cb38515674fc5943829e9ea346704e7a92b78b60bbb465a94163d130f529224c539410e915d59d3f0708524b514e7a8b6b78708909453d44f45ea82c790e478524a0a261a224450569564264274514b5145504950a0899514a93a42d45484fcb52545748e88e96a0e26e8cd344e10d516a11a2f2bfa9212a0d10943faee2346aa8a2d25751d3d4af)
(br 73
(k 8 13 0x17e3f9c710e2bc7585fdc71d623c1ef6cd7f27e438b48a2aba59c514b3a3e1c75fd4b2bc0b53848f10e2ce57bee1b86297f08ea0367c8f05a8d11fcbf1d619f23c141314bc9962fc7f0ceae29f90e034541564282b484aaba8e82c2565792ba4c8aea032d423e3d4e1345455fcaf6fc08e7587582ea68b2a5e5670b50730ec2d4a08d132d7f67c34ab09592ce13f2d43841b35e4e12c4d11ccbf0604bc9c259d9f23c5f40febf8d2a7eae85a4bcab627ebfa820951fc2cecf83d5754fc8f2d4871412ba1323f85642648711c358c680c0c09616755d4f5672bddb0bf14509f9aa7a8eb0f50f527e6a8ea1452bcf95fca7)
(k 8 13 0x27450c4e88f5bc9f82f47f07aad23ad9d0e95144745e8c65782427a8eb3044fc1d270afea283d54502bd7f5155d0658b0965382564af5151d5e499044d9b2bc9f8c90f514334a66b2a1ea15e33abf87ab3ea285656f0b4b3ebfa92bc94e1ea29c3d4708bd05e88571d950bd2445385256f1ca658fe2925145153f0b318a8997e11d5245a4a48bb8b3b3e2ce9f8b606617528abc96954d8f3d46cc2eeb7aa6394bd23c6543842eece945704585951455e412a418b08b60e22f44a8a601b360bd6b45fd971671d29f8965796a1662e44f4b113f2d4070a7e4296a1aa15d2d2548d18852d4e12fc474538bf11d1a4b15241e2588d9854b3657412a2a59d514e11451e232e50cb113d1527089213a374f92bc1e25896f17e0e12cc7c95e658152bab3a50c0e8f92f541)))
(br 169
(k 8 13 0x47c37ebf8fe0d1384bf0bfb7e0a747da717f11f69c0e10ddbf05a99247b1e2fb6617f1fc37e75d8704e96a3258f23ceb0302429ea87850cf52de37ebf8fe0c3afe3f824d8f17db317d29663c23c10a0b57053d2727a8fe8783d57d65c32c16a9e9393d427a7a94e0aca722fa43cc6a7a7a91eb7aee55809376d790be96a2f45e42cc7f0598fe5eb7ebba1e2f2272196a0b82382ad8d199d386cb8505b317965dff03d5bf7047bd9779c704db8e0ab65f81eae094e181366edab638e2b25145e58124c179514f5139605c16fd0f5fc6dc6dcbe91e2fa8781b36546cd6979cdb91e1956b424c7943cb508f21ea0b1e1592fab684758f141382fb856549149324eb0aca724f45eaee3463ac3129c85a8e52f5777bc8f1690eb504704b695d5f415d6253d29264b5a2ee2da2f2575775f5975bc87)
(k 7 12 0x18f5042961ea2bd455e4a0ab22f234a73d7f0ae979774565410a0ad22f2b289e9921a25fc3448a9415e5591fc3a447428aa09d23d4811923595e0f50a2acac791e1a20f1565410f517a1593d4479a23f89c9452d23245a5591acaf50dbf01695f5652bd4308eafe0b6b661415945046311d325bf1fcaf52d9713915d1691d2aca7a0e118f725595056f))))))
(br 161
(br 103
(br 85
(k 8 11 0x5dc0bcbfe33aeeac83858f1420a15bcff0671a738e0fc7f16f17931a338608599ca3f942bbaca11d50417c33472b8208a9229c817d795158f564078966cfa821bf5056f0b794563c673fc19c304728fe2722f2a2ab20ebb3e338df8430d61fe598fe42aeeb98c786688e8fe16a7088e8a5ab22fb3ea4852c8b0df8709a2a588e28e12a1f5410e13443c5171ac1475bd9f0a911a0ff2343fc4519f0b5624710e163c9519c284344549121471c43858f2546b14c292a385659f5cc51450428a468d55659f13960d8f24caf)
(k 8 11 0x21c73cc79fe15d27a7f87fa3ec19260af5dcb30b2ac6116179504be92619d11d5249360d9f16547c0870912bc632ec070b3a1223256518caf2cd7752c65c0af5055907094121d530ed2822821bac6c782b257b065d8ac94515e58cb343c67c2bc504514ed21d8f07b90e33e73c7f1390af5146b5dc1fe11d2f2aca2ecf83ae8ea2ecb836ab187fbfe3383a6b1a821e21ca2cd615659f15911d0d1514ff0d10af2d48b8f39cf84d6311c384514ed43d8f24c36439ebbac63fc0b950476aee5d83b58f05d9da5990e08eab23ae3954167c8f88e9412b21ca3387f87fa8a23b1e4983fc52d7719ca736d73))
(k 8 15 0x8f8b78af51c0832bd4724cf705a863d9532453aa617321c478266c19065ccaf0c1906539fe7585151f17758c30e2ee3ea82272769d628228a0faa09ca304ff15d2722b250407d504ff594b913f15d28a2ca9c9fe6095610637e24c2b8be1652ac8faee5d8066aca469da45c4fc475cc4fc33460a3e4194b0b291f2ee28227e76b1eb994b2ec3b47f93f07f07f3b4c113f2ecab21c13c4397716308ec38bba960930a0aee8fbb606721c7f8eb6fc8b90623e52c47d8711f33460863d8758c2ee63d873ac1cacd9fe2d8bb860c9352c1a335ec7ac623ebb9065d83843faca03fa2e7f97a2de51ce28b297717451cb78ac8ed67c7f8b666822eac8bd63cb283fd651fcc105f18f0a95dc8318f33e31e439265d95647867d3f0bb02eeb29ca8f972a285dc6709fab2cf99a047aee5cd6f3ac1722f40a12ad41055a725e8fe01fd652ace4972165177675392f45b3943925dd410b29722f4833acff29cdb))
(br 182
(br 98
(k 7 12 0x19b4845cc61c19f365175643dc6d8e15751d07155d54c36d6503d5795fd594854b1650bb1ba8e8485652b26da7e0af38431c17e32ceb54c2e6638b99d6b187b85d9ba1fe36ceb5a41dad8875932674c486e8eb5a55d2a43fc1695cd5d24c1c332cff3ac1726595d3b4b50f70f735415e7b85c96a6787f8cf21e0af33c8b32cf118f0cb45c0c7294930bf09332c2a4eb1d4ff0369c20bf3ac70a1e3e4db36541)
(br 84
(br 160
(br 188
(k 7 12 0x678ff5fdc11e256c33c7faa634a1532266790a0ff52d753126c8528679da0ad33ce102fc5d9ca348ba9b27fa3e0f91b44382ac679963126cab6c782a6e29c30aab48a59535d458c5fc21d8f54ddb0cb19e0af1967f9a278b3a0eb63c8b8d08b7b1e6780bf1a2429c2b497536d49)
(k 8 13 0x498db16c5e83655363c54c5386d8679c256a9209f98eae8a48c72eea985cda10439b62fe67b56a5966175294352679da0a51452d24999e1ca51417e43ad26d9c20cb366ad94b0638bb0c408ee286ead2428d91530bf56ca5886f18575a91752bac4870ad22e824da717154c32c3749356dc93fd1f1631171b6a58a98b32c6f98bb0db0b19b6c198f6941663ac531763061fe33d5b08552da57a424c688b199e1da0449963e9fe19647c3acbd1741da679ed0ed0eb374812155d0759baa2b522ea2ee375453e4306a5867860d5d2ea6dac654d4907f97f684d995318766c0d29fe36dab07fb42aea960876ed535dc47cd08679009456943fcbb56d8f5a59d))
(k 8 17 0x7f8db52c5e45e57734e1ab60469c6584396a11f21c7f99ebcb362f265c3028fb4e5dd9107a8be1cc724eb047da724c558cf0cdafe0ab5e57714df30ae87caf26d8eb1b433c39272a3e3d4877141332f2708c117432c8f8da0cf47c7a90ebe865d811770ff59dab17917e32ef1831c679dae4a3eb8a8a34e19ec782b9a71cc36cb4ac61b67583ac6d99a2de36cbf0668e15e4cf21d4907aade13366d8f0c7b12312c0949052ade63dc12cc604cdace9e8cd8c899b6045fdc50f518f19b30ed5b8269c382b394b07fa660d166cc3b56e2ad2bb831e5fdc15a463c58da75e57d063d795dca99b118f1ea56ae23560bb17e7fb0e5bcc78604e114b2a6e09660af32c5dcdb59d3d1631895f46cc5bd7d54d4945c2fe6d93f18f30222e598c381b27fab654d1759d3d1531530e1794b3054d69384688b4a2ece8c396f0b798f5a43ad9b54d795251d))
(br 112
(br 162
(k 8 12 0x32c19ea59661662c6bc82fc6c8af32c6daceb8869d7914b2cd7d17104cac21da678d885c8b3584b566433a8ba92058c9936c67bb636265cc0b4ebcaca31e1ab52cb3072ad28f82d4d11b21b22d4f96742eea58c7ad22e217e469b2bca821f252469cda8429d63342926796a2d2f695a0d91ad1a27f97e0344cb96a49af20b524cb333c2ac69c7f926639aa2f218ec086047face19e599960cf2b45e4cd0b11326387f8678bf24cb547db10638b517432c638cf0174c72945886795629be608b2b410a5f9d62925e4cd05999e5a90e1ad1a25f8498ab0b51165999e31cd567553)
(k 8 13 0x17ec78bca964fc6741b6bfaba4fd1d08f9fe29618f34459ae647c93048ae616aceaba29632c33c5a58f2cabc8634d392617e7f824d6933c2642dec69530b952ca50b9169244ad36d1f39423e5782c64793f24c5797e0d294a8f8296c6ae2bc97222e0a552ccf0265a5294db2ccd9504604584d915316552d892d25641b25f8f50b7ab222a2d45bcd954ca5966e0857452caeb3661d892b215d5dcacad2b3a7a0e619a2fcb30a519a658a58d93020bf63d6924c4cc669812d25582fc5799a0b4ac6cf98e8b83656f06cadecc95d0b195d16a49824d792ad0f1410b3364c0b3e2f216f2d57d28232e16ac7aa6b499e09311e6387286899a558488cd2b41ca4884c9b21d62ca21c91334b336d49))
(br 70
(br 103
(k 8 13 0x14b2de2a6c78b7a9228a2a65bd491490a29dab2a9631e5245256f0a2b9e5fca4836d775cd4b704b307c85dd5d56416a7c8f70344cb0811a22ccb53fcf15a541067d7f52c5fc5a58f21e2fea5ac63065a444d9b5bd490cd0a4aa672863c57a8254cf95159d0584ed51432aa9a9231233a31eadad20e55a5455051f02a6cdb1ac79631630e2b1eadad205659d15e599135bcb1a921ca21cbb8ff0a09ca43d6318f56d451171411b21f711d9d113595770ab1f22a6d18524ab29d7f0364d9a8aa98a2913504242e69f55959752d79)
(br 109
(k 8 14 0xa292111f2e44c97617622e3582e5651eab3860af2558075ac2489722e85c85d9a2428c12cc1065c8b98832643fc5051f14143cad0ad11f294cb0ad0fa1dab381fccb5e4ab07ca8245c22a484bb1d61da72c0e22e8e88b814ce55059f1411da45d852cc8702e9135149090f1652820b2a26c3b1e47c9905b0cd0c119ac18a09ee1fe44cbb63c499560ff0bd2641e43995a5d8cd099304b323c2b411f1cce5294182364f934428a72a2e1413e4759325f8514ff0bf93f2dece83fd4b5e6070f91b21f2728eb2045049f8449a70e524c1ca43966a5b3e35631a27ea58a4bca598668365413fd1f614a7)
(k 8 12 0x52c598878729591da3f84095e65819a538bf3ac386ac83751f17e5299616632c1b2474f72fc9305dcb78fe2ce5f99655aa60cd21c394b397e0b33d4af45c2b2365210b51b21e259a7a0d92f2b28bc96954d450d90688689665659d23e0d9705793c5410564632642caa29aa27e4f414e6a8538d912668a82788ac8364bcacaa2829cd51b2a09ca0b2af2a285e4cb504ed2ec1790f12cccb5042ce658d94f42d22e861cbbb3ab0a8a75824cbc8d92a6a28688d95046b4478a53ac47cdd2fcff)))
(br 139
(k 6 9 0xa28a294b3644f43d4ed1ba052a8ace836545282bc9ca6382a6558688ad11e49b3a15617e52c935e42bc788a29da5999e22a0f52e54516331c4f4a49453642f2a0945394db)
(k 8 13 0x266bf98e1450ed52d971594cc5056f32c23ed386cda70b7996bb9561265642fceb08f9962fcdd21d53058ca554c28ab381822fcb34f416672a82b7865d7f14132eb782e4e5182f7aa64385996717915d2ca5982cd0f54d411535143565ccb933e0b329d7f52d7706c8ba2a6474851820b7abaac95370452c54d4547c1ca514ed2bab3860840aa616f295495e5a736c19534436cacaba28a7686ac36c7697352d772dee096615d5bc4755315d1f72a6a09455dd9d0474524a554d7f044d9b5256f0a59b21b247aeebc99e17718e2ca6c8f152c5953f1670db1ba9fa3a17636c678c0965153704b31952ba61d674f419b5e5672ee1da2d46c819e60bea1822b5a75e5655141595ccb30cf1ba344c395904794a6cb3a1e22966c8294c39e25c59d2cabc82a6728dd31c0b93c45a9da6582e4e536d1f504ff))))))
(br 98
(br 160
(br 203
(k 7 10 0x1532ca1b6ae828e659560e5aee598574a90ed2d4ab33c6da262ca54c614b2ab62fe34eb9977574ff06d8ff5a41733fdd1172ba869da90e16755d07699e07f11e6c9b616a364c39feb2ac60c6ac6bc85a823cdb1fe6cad25751d)
(br 196
(k 6 12 0xcaaeab19590475696345bc8fabaad81feb78c7ac616336c385171733fc11a70b5a6c83848eb1eb4b1a575610ad9a90d93458d5e42a67f8bd1ba0acb1ea9b66226564ed1132a645c364cc96911f574ff56d85)
(br 210
(k 7 12 0x15911f3a451c7f86591f36d690e91da08f9fe74aba0598ab51c8f87f94724ce15a4b519d02b4eb1d28ead223e6755d2a40c732ce102c64998e70a2e1da0932d458caf384cf0aca961af132bf97958cdb4e43ac156c782b267ac6ce95e1768f82a4ff0b90a93fccf32cf10708cb45c5dc2eacea8e0b0aee13275966b783f8c6ac22eebcac66d85942b2ba93ace8296498a58bf58c8d6343a51d3fcd9)
(k 8 12 0x36c7358c2bc39adec68488ed16a09d675851611597a4564f930ac6a721ba05696a1aa4eb3a0af274dd6141b6b9a3a057956ac8930ad1566d8ff6356902accb159284c70274ff2c64996a0ac9561aa49b3a57aba15b6342b2c2a721772a61feadb1a13a17244d9f032c87275a92b2c2ad22ee02bd396749d32c18e6d8639960ca9fe5a8eb24c57ae6aeb821ba4740ff1cc5dac630a1595dd7952d8d1610bba961feb1b1a788306acac20c6ab2b0b0a17931a6daca9c85fdd50e12d461cbcb2a2b61ad63d5311d09d67415665a262c2374a5b5aa3b0a1957b41472eef1b3a5aaca1633fc1feb195363c0ff52d795dd8d5a41fea983fcbf58c1562fd9d5645644e8a58bfac6c68659dabc822e6394b1da2a6c6ab2c282e5591471b67586c8b53fd615d5b3))))
(br 156
(k 8 12 0x6395e3a467474aba3b457421c1d6cd9771fc2bab391e769b60bd3b45dc5dd73574cf0ed29611e52c19a43a7e0ab2e6ac94b1850c74fd5d2642269f94e6d87682e6bcaeea585e476b1ead99eb2833cb3aee09333d630478bb863ac6679721e21c533ce92bc594bb8cd08f17e6c814ccb2bce1565170bf08792675831c8f0932de5f85a99eb181fcab0f523d77036cf517f71c8706590e21e499d631a5757770461c1b67a85a9c25587b8ab23c3ac3ad811795dd0f1630cb5dccf6cc5bcb28759776340bf21ceb56c1b23d452aee58d7930ac48be855ade2ee58ccf65d53)
(k 8 14 0x1d65f8164bbb7a5f4aea8e08bb1a6c88b8bc95d5dd7352c9f8408f91b60c0822a96499821b66c9d20a38b9a96d29b26889baf21ee30e6d8b18ff0c70c72a4bd17f182579d22ee2b6678bf95e708a58382b4b2e60a8e19e5dcac9474dc1d27f8638c136d3f5743340eb24c550c11223acb4b66a38679730579c23028b9876cc2bc6042bd3733c7fb12a5ac28e8a9814e75b2a695470cb87a87fb12a5aa60f54741aa47cc15dc374658db1d6cba8eae83fc47cdb3d43b26057917932a14b34ebc966d299751c3646da7eb280fe23cb319ecd83d4cd2ac584bf0cf4dc0cb2ee7f9eaa587f8db4fc2eec689b8d16542fc19a7899ebc85fa66d987f9372964fd8956521)))
(br 112
(br 103
(br 73
(br 177
(k 7 12 0x8e8a58cb17e6a8ac9894dd8334e0d12bc4746bd412d58f1410d107f2d4bf0b528a1cf312c7a8287bb60524d128223b1e16a52433ac7a828789e9a72fe9b8a60234b52fd8f22c63c7f80fd4b2bc19f11d7317e18173d372841522ba9c98e748cb8514e518d2d4bf0cfa82b98b88c1bbe5fd3767431acb8bf0c71b29b9735e517)
(k 8 13 0x2fc7f5145e56930616a16a558728b52fc2d50f54c28e2ac2f26ca6e43c7f56c32ebc815a728d915234b0256403eb3a5aa2e8ea962d208e23d4b087b06ad8b082ad835a42a45e4b50b5584aca96306ad8becf81aa59856ced2b4e50ed28254847c65d6551c1fc1fcbf29643d531970f223d1d2d48718f1d280c5742982cd37156688a296a05b156b4855abac1a8e28e5cc3a445c68ab26058352caf18d1b21ba0b52b46eb0a0b556ca5b1ab482d4748b32b235acaafeae83b58117f2b651d5d05aa8e37ebfa969e86c8b50dfafea586c8cf87f2d4284c756c16a16d9b0e7afea586c8b52fd535145fc0ba1b231c3f5fc1162d4bf63d530c70ab63d5b4e4ff))
(br 89
(k 8 16 0x19a18e898508489db44c6708a8e21fe58d171da0a2941272bbaba0ab31d595cc2823b4e507d31c2724096ab2854c8bac6a482a4ab0a39521da5691a2823b4a132c52c5645284658c4e4284cb5040e25096a6c8fe0b55bc22419aac8b6b189b81ba9617752d630a994a5a85a939152a09b22ee2c65f94b47c8f0bf05656f1cf63cbf54c09e14573d4717ea989c8cb5bcff22c5a4488489420bb9371fc7d0a29427682844d2e652c8b3945747699a15319c14b595b307f147296b2b3635a23e5f88fa96a99425a90e10e2b258c5a8d62fe2b2bb8b0868aeea38505ad1a2b7b36012ab0a6e366a58d68b8d118caf)
(k 7 11 0x898870bba9614c574b1876ade8991e1422bc0ed1fcad15e4399606358c2c6548b19b2a99162de63c504ff0335cf06757950468b7ea5aee0b511c394524b523c1da428a90ed33415a4296a3384dcb289e94951ce50852d47f02ba5046b2548517f3062b2bb8b281f55957541284c744c5e4658c78335453b4a117d0bca8a768a0b1e32d7754cab)))
(br 109
(k 8 14 0x394344a90cb2a61322e4f714115313910a229421492823e93a1061472842f8b65c9ca5584982ba2ea823e8729da45c28a13a9c9da0e6a08d932c1774f517324244d12cc2a42142e6a09525c8cd02bab49452a4b90a123e6696605a5455051f0505732e4274b79563f8c6945334cb21c47c3d45151f27447ca91173642642eeae952648489a22b222e3454914947ccd0a9054c93604215653941a2a499a5591e10629410642932024c8523cad1630e65285048514129424ca145ce515d08f1068b82b4aea828784c9d654823c1c458c8f0b186e499422cd171326c97e183060d5d4fd672a6558bb91f06b44c8f03b55323a22e50843cf70a11963f91f264b91171172043b48b8ea09eac6a082ba109fea99325485ccbc90f5dc1feae8ed59cab20c43c6cc45d832fc078eb09915d22e9e84ca8a0ce98d274ae8f22a633a5cd632942853f504ff24cc7)
(br 85
(k 8 14 0x2d43348f18113330ed98266c08e61264ccaf51c5649e89989351411eb2842ae6a08cd3fcbf051c184852fc5fc4381cc43afed98524585455fc165525135bd470999dd514674b3a7a2f2a090f1390769a92843b4b34f45e5415bd771fce50a48a3a8a46841a661da4cc873343442b29999a13d28e99828aa3a6623ace073264564a3a665095e6584fca58458830b124d5b0e52ba1665aa7a07f2cc12a2ccb524d4559456c2fe49841ab6ce820c4fc9356d650599871fc1cac895d24c1269fb3669d73504a98a984cc2b9066cd5907a8d9ab299a8a2b259541073d594ccff033ab216908eac869159204832bc5e49e8b98b4af24189eb2e11356533011cff09d564349065784dc32c50a96df8564a5b7e899335fc7f5dcc7)
(br 127
(br 160
(k 8 15 0x14a0332cc8315b2c654c8b11f173296bf8a5b0e1bf34eb9b2e1da4f42e68f8b9b0e07d704e79b35fdad1af1d761c59475d5d5cd971e431a8f8c695d5ccd105e54b58452d5b02cb3ab18c68b0a8ab994a2ca15d2cd734fc9331c23c294479062b65bc47856db344c8b087116036578c68ad3668f96610a3641d4214508991b4b50ae8da1d2398e51343641b4578728951ccb523c2d47294a173574d124cbf09caf227250831a9c8f22ba2bc9d2cc1e4529521322a64584e8274792c454c25932418344a90b3574274688574b31e45e4a55142144e99715d1e458ca54e49331c0a12fc579160a14f4296c293a638284c291a4f4a9364cb)
(br 162
(k 8 13 0xa11061420fc2545086616766cc39162ce54c32ea98664196617952c2cd590b3a960a914a4a85494223859d872cc2f2f282f25c5af6359720d5305a92a2844e41aa5aaba59aca4998e06caa6398cd90617f51cd98458871b339e8faa6598688c38d122c116b2873ce3b02a998e01d4a989a459d226411eb2a725a8c085089916a4784791a6c9265f85982bab39522cc990932ce0ad5955b15b32ea9866d7951c8b0a395e15322c873341525f82348b22e579b20a12cc2ce5985288f966a99160a112c0ae0aed7b2ea9906036962b288b96714b5fc2058754c9331ccb)
(k 8 12 0x1925782a55d05095e6c99619b15d54cb30a11660549962baee1655756720c66c61cb3aa645859c574b3aa6cd85985955d2a61982c65aaca302a988ec383b45955d59c830b11c154cb2a964998e15d2a418445899942728284931872645653336423c508ae95e11611e499b25a97e05b30e1332cc83056cb159418d65cb354c8b15918d3021876043f2ba15931a199eaa98c38d984fd877e4590693d433658cca96aaeaca4998e2962b618959d4b5941526c814b22d8d334870c29320a522c52c9301c22c4187a95d24d8d31d53057b3a3b4aeab26581265a8498c18479265aab6b28b498908f14a65461d81050b5a294c0b122384184b1af0b563c16a2ab0e49b9ea98568a11163120931322b86c91ae792a56d592fd39)))
(k 8 12 0x16f0c6418574a90af2d4668eb2cc2dee5889b360cdadea48a519b605c1099afed997e059b3611322cbf3ac2cc2fd333340a54ccbf394cb1490a11b31c15fcb7a9239852d1f09995223e5a99208b0b1284bf3acb316f08b2fc0ce5bd1f0fe0c21424597e7285f95d0bf4cccd32d530c791e21c324eb07f32c47c8795908f87eeb9a71d663861c5e4736cc59cc78bcb0e34e0d6c7b66b1830250916364cb17d2b275cd398e5f86485745fd4b2bc324eb2cc2baac8214af16967c4cdb3604bf0bf8832963f8458688fe364bf32d4724c2fc1532b6bf8574302aeb4ec38e998367c2f24c86354128aadafe5fac633e33eb19732bc930cd1671160a122c6c8c724c14a284cd21cbf041a8e4cc106a385cc4b4cca102b24194b51c632ccaf32d17)))))
(br 196
(k 8 11 0x15d1812faad8ad8bbaba7aa7a5241b624c33d813a436d3f0be8b55a41b25a859cdd06392674a2eada7a0d12ba6d8ae858d172ba7499ea4a3a1da08f926638cb02956f4e49e94936cf5053a7a52429cc79260c914e878c097e439d61670bd1ea43837575179302be9429c8b887aaba0b37047486558759d814f4ff54c2f4ae83b4cf0aeac66da261260bb94aa996336ceb0b18b1b226e847d5b1dac28ad9694f416f2eed4a3eae9fe1d25e41b574cbcb4ab19750ad975704c2ad20db5255d47541)
(br 169
(k 7 12 0x872de14e39237ed799609936c50412642b8a264550c0a7a4e4bd31cff20c0db21cb1a3e08e8872cd770b334636645ac667a9622e22eb7836cb311e19628a614db29c17a4998e7fb0e19e1b6438645450f5574196ffade11d32ccf5dcab)
(k 8 12 0x7f95d2922c6a297d06945c4f55753d07fcff59c575370cf52d455dc167514ff0ff2c64f4a4a2e08715e8b8658dd1d222e24d3d3fd7d03fd5b45c5a433d6352452c9fabac182fab4874abaa58ae81d2558ed8af5ccff59c3fc52db317336d63515774742bc22e2acaf32c45cb88e194b5e4db1172e29e8678cb56c2ced09dd0ea9c16859d0b547415ecc85595b70432d795f42c42d51d52406dafa8ea2e9ead20eb47436c33cab0559662fa52cdb1d6de8b506da9614523a23a7acff19e3f8af2accb5dd5d51c3fc342cea8a1b233a6e8449d28e83fc8f0c707f9261492ad1333ce90a2ad223ab8b3aad836dd73962e6d09a71735dc1d219621edeb3abba260ed1d2b88fe8dd0e973415e74b3abba8a17317333c639d28eaba14a126c18c18a512612663a2e2ee2e269c933667f83a472a2e17345d711c715d5ccbc876d736757708f60cdb58d41)))))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState 279 (0x20200d00000000000080000000000000000000, 0x2020208000005c001200000000000028000000000000000000) :=
  (br 161
(br 117
(br 109
(k 7 11 0x1652ae59c3dc5a59f27ec19c320c1fc7b8ab8bbbb6a38cf93f60c63c6f6bc4fc6bcf70b91ee17c2e47b0cd1922ba3b4c11adbf0a70a73348a89faba02d94e505773dcb30539af5dc33ebb98f05399a1ee6083e18222a5c8fedf829d9f0aea7ef9b0641876c9fb7e60c504ab9ee51ae617213f575a70c119a19a5983046b04a8b90eca31663fb7e29c5dca09af3dc304c78c793f16c0ecc30f718f10ca360d87)
(k 8 12 0x2920bd8318f1596bcc3a6628e16a51cb30ff28e53851c578a293d29d932726084ccb90a511551cb304194a5397a13f2ee27ec1ae61b35845358361cb70a518f33e55c590565774ccc1b5e14e878528a90a68668ab0e619b208351c3b41eeb98a4b0e2722a89c91a5aaa61494fc2d90f13f0a551c831770b643c30e2d88630641952052aa659883234a70366b89834fd7321e306c396e33e142c38ab98d157306bb9874cc5dc60d0f29cc33345cc18cbba8e1da5a404cb56a493d6558709eb0eaeaa610a2a4183215675742c22d43053318f15d60c6f6bd472bc27eb99471950d7a7eacb0630ebb96e0b4b3e61c15ed78508479eac385ec182c8ab8de5353330cc9))
(br 97
(br 195
(k 7 11 0x12663d4d5143345aada18319a2ca3a05dada5154d18f3068e9b6153514ed0ab9b231a584bb049aa6a29d2153514574126ab91f1e42ae8a8a4aba4796a14d0cc54847a726c85353323e669c20d55f4ae82ec49ae2a28d1a921a714960d5d4740c92d46c86685ec18d798d059d951650f05aaba2a46f24d530c196d08d08d2556921e6c86c86c8db2eca90bb2e2524cd534f5)
(k 8 13 0xa3514d9a1e28a43cb6b9e10643c2da8784e50f73d8f1610455af564b09061065845845855943d8f67d8307ab5e0cd59420cd966c33860c419b22722ca5658d13922ab49c22720ab33c5db9e7495e0519b22bd9b2d21462bc3d58307a8d9306278af20c15e0a65db1e1833345d9ea55ab217a1066cac2cfaee0d96bc3382783644f20c3a65d956cf84986f13317655851455a6624ce1058441b36498bb3a4af0139165335659f09354c07a8ed2ed592dae78b6b56c1a1eb3847d77099b1e2788b08ab1e266bb8c78295452b24cd7720daf0b68cd1455943344983b4872edb363d0f0459333345283a51509994266bb223e524909153441daa28335455941d933ccd5650f0548cd3847488f9160e14cc3a4932bc8366d57))
(br 103
(k 8 13 0x8b98f5642ac8794b5b58316d068926334474c156423ab08a08a29a2acb1eb9847466d595cd5701fd7314c2963a51d0ed334a30b50ed334ab5dc51c11687b1e11663c2945dae6ab81415650f0a5146a5b060a33845842e4a08ed5658f5cc336a5aaecf828c28c335cc33e1da3a55728d4b0c999f19cab5dc5f0384c7aae878ac97752c2820a596a334b30bd28c36cbb67d77076a8a64c282b0876ab2cfb1e11d5dca9aaeb990e12614b146bb9b20b50d107b2d59d2caa5852c648c61395dc648f6b9833ec7ae62ae87866d5752c9301ec8104e5835dc475cc63d0f0cdaae0c22d45f4d15dd4b28c22c2b22b29cb1e51cbb8a61152ba4a8c528cab384175564abb1e28eae84095905f49355c126abab2052ab251aeea5832573063564ab45c17612a234d9565413a4af)
(k 8 13 0x1c22ee4385dc6c906a38bb187187176d98af1af51c28c2e6518bb47c1bc4183656161daf5dcb73dc182a288522a0a29a24099a2824747a8b09591da66b5e63c2963a451ce13145c8292b6876ab2c19473342e6ac98328e608c39492ae0d133434434579564a0ae67bb3e02ec5ca9ab6b0e1872ed3f0b98668bb61c6763c3dc38e5a4b89ad5358717339e23e2ed8763d770f50bb2e43dc5db0e12630e7b94e159514ed0284e13645da82cf8be1a20fe2a452c9c9c2a082eea58198b62854131464847c515491ea688a733427e51573304ff09c9da19f55c4fccf89e5380fe2ae8f965514ed30452c2342394b2cc01edbf5cd9f5dcc79465d8b99570a0906bb841829abc9415dd7367cf721cdb))))
(br 182
(br 98
(k 8 11 0x15b0a95f4c31ee09926630dad09315e689c21b228e23c5299e2f2574f70308fa266614ae89a6e40fe56c6d364e156436c36c679ee16a574e10d922a0a596a70ac23022fcd282d4e152d5d51c5653f0b49b21690bf604d969410215e689c28aa9a8e83d55914d33c4fc3c54b0789864cc1893c4c31fec3a9a6c81867cb0e4fca59b69082eced0ed2a41845c95d0574cf2e4ed2d42bc64ca5a3a19630cf90bf2661331cd9305a8da1f21b58d0398b21b436cf96954b384d90cb172024cbb3641265d9967f865a26c980d963d5330d0f0cb15e44c126c695b30c8b3c541)
(br 91
(k 8 13 0xc1a9ac788f8204d90b34f5590b31aa0c3ae2c78c799a758a28454d2ad2409c2032d716e5453b54d5dc31c505830c313d0eb43d830bb27a282534f7b3a392bc9fec38b98b9933186c38364eb07ca8ace8a2af28791f5dc0bb5049eb0e47c64c30d6929a2ca1b2344214d5176a0a8ace887829a6887f9965db0ebcb1ead809361d9d18f5ccff0bf022a70926b2b0e0d61a53ad8f1412ca3fd876748fb069f8c185143dd3363d9b09fb065fa8e0aca42c188ea8e133226a3823ecd98764d6551419a2ecc319b44c484b498760d4d18f0bf3362ca574a6b0ec182fd6909331ecd8654ff61d934f567)
(br 84
(br 179
(k 7 14 0x14b18351d1d0b8b2619619689a8e1b60ad67426419636c61af221cad6c4e10c721e2fc32c61b624cceb0639022d4ed54d451453721b6cc8d89b222e51d690db0a39b236ded362c08c19950d945c454c0aa6c4a7a31e34e63ccd8c22bc344769171b139e0c363ddb29618f2051523abcaa60c49a2d8863866d9f16963cd1061b3651c1fdab32d7944c2f2b48694c30c379d8760d4d)
(br 188
(br 160
(k 7 11 0xcb52cf105dd8719363ca98c391f0cdafe1fec3b56a5b8a2ee21e2a6e4b1e31ecf8a5b0ea68758a68c994b10e534ad3859d5140a4afe1eec7b26a987f8f90ff61d4b5d43447580b267ccb344679e217e0fa6883e84797e0fa68b3a1a256863d53296a69c229a1867c83ac2eb3a5d59336569)
(k 8 13 0x8e8ab8ce8658c338476aee5f455c52c23c68a1ebb8bb8ceb360e1834ab99d5f57f10f0e11b41b67a90e10f6ac67aaec7aa60688a5364cb0ed33c2a644ccd36c2fc574a9b3675a8ea282fac3a2e52c69c52c3aca5b260708eb5159319d6657d5fc21e6182acbf0ad8346d08797e438be8bf0dd95a2fd0f55d8f54c66c0d1675695f4156cd99aa3a921ab1a367c2b687b22266cdaee070b3e21ed5a6617e43d5b0bf0d598687aae0e119a3687a90e19eabaa6c78ad9b303e4cfaae61b464cd87021e67b025d58f28e2fa2fc87831261b1ec3aaea487883343348163c55cadb3e75833ea586d6a41963eafa102669c28a82fd8f0f917556d874754d))
(br 143
(k 7 9 0xdb0c318f4cce1067ae276a8a186065b1e70a66a4833ced292a38618998c336419619640a6630ce10cf18630e63836db908718667b0276a9a0c33b417230ced36c31e64cff1866c821edca8a1fe4fc5c83c9962b56938541)
(br 206
(k 8 13 0x22aa688a95d6241fe2ae619e23854911318e2ec6d90a282534534c31ee6c8294f12bc282788a09d62922926685754115d19aa49c2229210d90a294a6044cccd3ac2d2428cd0beb3e63d1538443c4557d3c54d32c3b4534534670eb0a5a426c8ed1748d0879d65a83ac604c336430cdb1bc36c42906538708f90871f2a09450eb0b89a2788c398133270a925687f8524a69c23b4c70e115e44ccf046976126609b616a29620c33c215d41f466a9a1fe0b6ba86685b11aa68ce1d60db2ec8d0eb1b6378758b62e8c129c126678348f51266d95a1c215a758385491a41023fccd14d0db1fe2c86f234d90eb2f4bf1ac1d66c8cf0cd36c63c63d4d0bb1b2bb8678a39b6cf86d8e608d2ecff3440a697646a8a7a8304db0899b63acc702046d8933854b33cad1530eb1473fcd917a1d644d572fc8f)
(k 6 9 0xf53fc56ca59b20709fe6c97e22663852c930a321c3b51333c31ea6828c49b0ea583dd8f54c3041997d1f2a384391355cdb0ab9b604cd572fd8f54ceb)))))
(br 112
(br 138
(k 8 11 0x29a13229a52af20cd2c455828e558cf9069995eb385e4cd057932295590af0d90dad69715351f044926116334d906c91ece8266a99d622e4cd9f59c0d53644ca8a1b22654d5e416a438c38cdaae61a3e5f8bc9610cd514132c483ead25e54d344534266ac94d47c1aaa28c38b4b1e6a54d5e45e432cd50c7a7ac48c1a9ab39720bf13366d470db28e61d4b03029e94566c76d4b5fc0cd535790eb4cd8f54c2b2c997d19a10e2bd1f14529aceae62262b2999170eb54c334db59cb3)
(br 102
(k 7 11 0xd8ace1660b33b56558428e535810a3b3ab09f2061ac22ceb897e26645cb336451c5745f8d167430c4187f9661fe51dc33541663c88f157344344b114aa6830c6d047b62b88d12b5790c095a15629a68828e55b02568b885894b2b463ca397e358a38a3aae47b3a1811592a6ab9868f8c79a71a22a651cbf0cb354a68147535811a4ad5e44cca994b14b153296d58db2b461caeac21876054d1451475743fcac947664d52cd49)
(k 8 12 0x31cd10659d619e30c7b8eb2bc52c5e46893229414aa697263857854d671792ce5f9d60f229434417c3697e4c98e428604f70d105f2fcc7245450bb986292428638cf0cf2ac758730a9a9242b260d297924c518b333c63a9609330c47c3447921415e558689261cc1a23c90ac982a64085791f51c44c5e48bb564999e2922e4c752d690b3049b266757317927a475570c33d413f1a2bf98351d49574b506196129a5c84797e05f1676b424c3991e5f90a1530b523c9f97e02047fb86659aa5c820cb30b511e5f8e614535a23c9f97e42b260da1f4428b9065a6645ca5604083294af0a0a3e59c514a6af25c86585a99e1ccb352cd9)))
(br 70
(br 179
(k 8 13 0xaea8e4fc5e48ba9a0c136c34aa69b28e8a684fccd3ac0c361d4d365210790ed30435415c5fb621821162fdb12e599075a666c8c39173e43652106599a1fe5d8f705c99630e618f71f26c8668bb1f23dcdb0db08532c5a8bb0cf982669da19b54ce1836466b86a38668cb44ceb5e41a20eb6ad330eb44d4729a326a9ad2a28304890f22e4172788c299f304ed0659fe0bb564c31ee04c966789ea6a83fcbb0bb1865c8788eb32c29a7597e6c87695d36d3d)
(br 188
(k 8 14 0x153282768a99d628a14d1e2c7aae19ead80d15058f5a4ab95d54c2266ed7752d0f0d928a10f5dc514a08a28e0a82b4b1e07590a47d9b5fd530b4a822a6a2ab6034465a827f9e22ca0c699678a8276a96c982cc30c689ea6d8609da21e758304599ee182768d21ea3b423ceb2e430c2f99b07761c7b8a69d66c86d8ab83bb0e75a2a1531d6a294b4843446c81e4d53d451c28e658cf20452ca68ae9aaac9e2a499a14519a7b8346ab94b14b51ccb19e6c8d2866a8e1723354b36cf9)
(br 143
(k 6 11 0x8b2e4524cd0bb07fa8214713314eac99aa49e23d4d503d4ff2ec2825c8f932c619b21452e4574cd1f228a7a9b617233c5a86681165c9823262d4224cd58599514ed)
(br 206
(k 8 14 0x2b62ed210a99e2a499a17a29a6680c630d61484a68ce0d928a484cd1742d443851491534d529c16a6a8664525691743c4d563c2280ca9332ecff186ac9e2908788669860d9334bb534d112116a0f2224f12b414d2b2669fe0a3a8a608899766d88999e1b2242b094d0b50db2ec5d07f9766a94e1b62966795a0733dc364eb2fc6b14b2ba31e0bd3121e2aca82bba1e28231ea98a2b321a218d574f123a26690ab2525931212b210e1534ccf1524cd1f25987f8c31da043d212ecd10f92ca609b61da3c4cf17731e61ca585d9f215730d0f0db1d60f53fcbb64cd91991f219b4cc2aecd94b72d590f9121365450598689f26d8ab9833c5493348f)
(k 7 10 0xff2ec2ecd919e1b26d8a48be0a9aee292ab98615730cd10b2aee55cdb43c1b21a2609b67c8428ac9822b25254d334182ac8c7aa60db5cd4b14b0cc52c3c5530ed0cf14b6ad530cb4cd7743c664ac86d8204f1355493347c8d593f15d1493347c87c8cd5dd470c98cd3c4226659da10e6da962ba16a3ad930f73341e23358f43d53794b3)))))
(k 8 12 0x18719359c266bfaa62a618216d1351c2e43ac2ccb959c176c98a3916a0867d673041f431cad0eb2e459c5690a1715e4dc8c094b67cc1514ed0af0579491f4524bd2ec50444d531670a4afa59d7f51c61c59856af229ab39fe65852d9f1760a99febc98e07f8b93c4cb504ed3441472f4b31721722ee51d133b4cf08e8b933c2e4cb1710d1294a38e62ae166bb82eea597333d1705999e34665a8e5785c8b39962e65d85d4b90a309361c64d732ecf13fc59c59ccb14e0a75fd530bfaa6166e1a8e759b21320529b2598489766882446c8ed1d4073364b30a71da8f94a1d64848a88f92221e1a2398a09d66c8fa5c8528215a908f972528614b34f4ed304db))))))
(br 112
(br 196
(br 156
(k 8 15 0x7faeeb4949065aeeae8c68bc85a89d6155b0bf9776755d5042fa1ea9baee1c133ab9ad20ff5e431430cf50c31d6508705811851792a4a532d7756c1863067fb521ee19cc2aee17944d9f59d4d032d872b6b38ae9730b996943d8f2ce898d49876545cc31a7053d59d8111318135639ec1932306618659da0f514263873d832b6659fe0cb61c4cd6718d1da19e5aae652aeea982d53f0adb0e4fd9515d0ae92218a30c575791b4c707faba4f468c5f5796cc4f45b8639feca96a8981dadcace0c31b43e8ed7058159407aa26504999562ca382c0986638af02d8898af284c731431ca09332943ac2ce6eca6926638af4542cc5785798a1d63dc2ba9b8aea9a63942488294c09963d431c7a9ee0d62cc4cc8b8c3314af2744cc2ce27ab4b864fd8513307d13a619f229a30a5dcb9b5e59c284504916749536559)
(br 138
(k 8 14 0x1b3724c08ab96506392615ec1ac2a593f0ab96a2ae6180c665a96366ab86586588f3257715706492a6c8af605171572261b22ce65aee31e31ec397d605534f430659c4cd732ae498cb18f3ac5ccb380e798d6cc933aaab986c78df9a92cec1a3a063d8754d6109b98760c30d8f56c4cc24444cc715e68ae6c08ae8d4b660b3baa4a8a963c186d6857aba62819ccfa6615661cc317d574cb0294cb31c2944885ba3a579a2bba9a2d2534bc830d4d1815f5330be94d4cc0b3b029ea2e11a275337a49513f14b5f59908ba7ac28cd8578fe2544fd65015ed7a7ab38b393f5fd8157559)
(br 174
(k 8 13 0x17711e19230662b027b859d592921868e8a58a9a7a525ad27e23c1b45dd570610e91b4aba922a61162cee1ab29eb02638ab94911d60455ca48e61962825c8c27583fd7711e1d61fe44c5dc8f31d5314d52411367444ca132c6554950419618630689942638c19d6614534f5474a914908f07d3440c24a95611324cbf0c311324c5b82a51309311e619b62922ee9b94d564a131c0388eac088f284284c70a12fceb2441febb830c639eaa989f87fa26b29411574740c323d17524b5)
(k 8 15 0x1594f4bbaae0db4fc39b2629a23a4f45dd4d55c475992a42b2ce84ea8253467cbba7a0cf18c5dc8f4745048eb322c2564295771a908bae2bba7a11724c6da3ac6a960a11f47b4952c235e58461b0e0fa5cd331650ff54c18e33c950cf1b3096658fa2ee2ce6593a8b8398991522ca2ee155bd34a1422a46d1f46a424467455daf1cca11e959c950599ad58461d67274c315315959c1b44e9ad1875c5774cd3d0a4a2e18726ead9868eb026c8a686c856cda9616348eb2607f92623cc716a19d67cbb9b2a5856d1d1b533aa6952a0852cc70c098ee082e464b0214d2e5ad254675851ad30a2b6c984e8c996725581059cb345d4b3643642fc5058517725456d931cc31c67a965a8a08c0a2e17d45d570638cb45d4b0d911e13ace967534a94f569))))
(br 217
(br 156
(k 8 12 0x2eea58c19775046743fc548d6902bc8b9a964fd4d14b2ee29633ac28a5b1aa0ac20b351410f36dab30ea68cc9835cc36c314a4b069f8c186da7e0933fd87065a261da59aeea5aca16960c24d4b18318552c30c6753d4cd770ed22e1da0b333d1752d7356430c32ca69653fc1d65a8639da30c6fc31cc35642ca769795341d6c78c350583014d1331c31ceb055a666582acc730d7756c2ac634e7867b5eb98ad86dae687833de705a99e79cab0ab3dc2261da5588b33c1ee298769266d818a2b5695e4c343d8f07a98e0c703e141615cf0db70d8d5cc2d473dad07f18ee1821dc30f218d9330255afe0a90d9314669b609914c5589331c0509b2499fe65836c5e50f24cc361d53)
(br 138
(br 172
(k 6 8 0x15b0cf55cca830d7118105fb1eaba9a1572ee4ca96bc818e5fa8a18e10e2bccb52d170a10c797ead8bb8b89422159117d10211a54c70ccb1572fd715e533)
(k 8 14 0xc318151c2fa6882ccaf19631d1730ea584a8bc9cd33a1422648b90a36a0bc86a478d1674b50619d22ca31eb0b3216ab492a8e8b085596139a2c2daaf20b09b2b88e1af2c691a0318508f2bc9aa1860b32d4d91655e56133458456cbb840865952a9af217324c51caf0b332d692754515b061cd5364284658ce9b2adae215b30c55d17065a2ea3ad20498af0c3b266cb5e6742bde925430c28a2ccb5365715853d0a9ae60d925561063ae65c40a931d7109115b2a663b02d483145995e31c3ead268830eb0aa60cf23ec8aae15768d5b30c1375dd5b08f9920ce94261947365712d29985cd9b0634931b618667aaec787055b296c181323458d14b675571e71ee55d8f0ab35e1a924cdfa3a35ac0b0ea9815744cc0b822cad693218a284549711696b4c30658c32bc32cc706d952294cd345775e54d))
(br 162
(br 102
(k 7 10 0xcb0ff1b639823c1ccb52fc6d85086d9da2d447cd12ac14256c8f8c665aa62921b232d790bcb265dd5919f31a0c72ad8111f04598e50afa1962ee302a9956bcab6998cd91f17f54cbb863ab61424cc156a9a3e2ae31d5b17c1da47d570ed1b6a98638ed16eadbca618104a496a3b42246a8bca9ab88a986a8ad2d476aca11771d590af1da2ca51cb508219e1474fd7f13f0d5e5584b3)
(br 84
(k 7 11 0x1da64547179322bb8a697961c6057f0e4b1e296c3834476b028f8c3b56b9861c3ac5fdc15c42961d8c094b7040e66dbb6bcaa60398ed54d1f18f1a25c49330c0688e624d1f1810ad724a5af2a9ae6ab854c32c758c35dd810bfaa645c2a6878c76057d03a57d1ab33e33e2e581534650658c7534f50759962748e88e9d235652cc0a9ace861865a1e08f2fceb2b57956c4742fc68a9a11d29ac08d12b42b46b0db0c3aa64991e0c75045a8c33a569)
(k 8 12 0x47412aa6972294534534a52441bc7b84a8a997d524c7274254529b2087996bc8bbad256c5fc43c9bab64986c85596a0e93b45e51d0a521e2ac9d31d5364c2bc30c9d01dacc9ad5dcc32d426e2fd7f061a6ebb9870ff1b6b99b20489a27b8eb052a7a4741663793a6cb021b236c1b25f9d6c98e60ff1b618c36c7f926b98eb88f97956cb4a661592eebc8758c754c3ac43c2c91f153284cb4cc1d2b9845c76942a9b8e1960a624cc73d5810e0af25a4ad8bf88793756c930bf039a3a6c824cbf19e5a8c754d9321432c39831cdb196a98c38658db1e331d93031d873fd7324c3dc19e5a90e0cf5dcaf2cd4b)))
(br 180
(k 8 13 0x2f24f41d263a9218e43c18e65956c98504f709321e758e603e9967583a49511e1562998e4287b824d170bba2627e49a8263a960b95344749e87164c55c879730c191e5f88785848f2fd931610a99864cd4d604730cb08f2fc8500c6659668b818a659720e659a82a59b21733ac24cbf1130adb1aa08306a491e8e90a04717e498ab05f9d6398c69490a391e8e90ac982bd7714927a6785049331d4b2d42a630d7915305aa8ece82fc3e88f2141ac6747d0b523cad0c098631ce94742fe55ca99a329656830d8111e74afa1331b26747d11e18f44c5688f1a2226e48346568ca15a4eb02bca9aa48ca91309d032d4744cad6743a4568748ad69418e74b0a1477b42b5996751d0c3aa633ab9861d53153724a5af2a6a821132b40ee56856b3a3e85049323c2d4e94f4a9)
(k 8 13 0xbc856cc31793458114b31a186c0ac22c259454cb295952c5e42b46aafaab856cac8b9830ae2f695a15910abc8acae2ce819ed18d10cfb3a99ae25cc2e6ac95b0239d52b4ceaaebca9a2ae244274c358581524cd0c28abae26182eead8cf18754d815e4171475571651654754b0b299a1535ccb2a3acc8584cd0b8aae2962f2b9ab68e8c388f99d4cc186678392c3ae6a9af2a6b02a482a53f0bb8b92cc475990c70ff32c2c25c8b336d8d52d410b0a960bbae2a5b1a29a0ab986a6899b3abb8598e086130d650b317e0cb45d4b585814f4d9)))))
(br 231
(br 156
(br 169
(k 8 11 0x564878bf2263565a4c30c19b63063b4c30534932fc2c24c9b61af32ae085a5b9634cb3fd8707917312444c53063226568a484698519e6588508444c126639fe05b7442fd793ac7b18315d3fc31c759da1ee2ba63ab24cafe19a2d432c5e4bf19a0a919a6585a97ec39fe09330e4584785f8836046689e61822c368a09425f85f9ee0432fc61a1e75b1e0cf2b430c30c6bd3d2e427461d3d2ccd90db0ab31c6e4c33d45742cc67b1a18e1fcc3b0a0c644c306639322993d32c57461d8f065b1e528ae94d0c7264619b614b564ff28577)
(k 8 14 0x196ae94b17930a1c5674056b32ceb1ebc8332bb8508d68dac7af2c68226c79fe30644d776155b09d1da6140e91b4d2b1e2e69fb1ab0865860cbfa265dd73575410c19fe5fc44c6785f9873fc19a5f98730d8f0ab21e10f3b47fb061dab9aee036da56ac2eeecae6a286058356d670334cb0cd36d7730ea5875819560d5d19a898eb36c1d2c19fe9faca1fe3b4c393f05e4b9902bb94b27eb48b98c1a7eae85e4ff1870cf5cc186c39735e58f05bb062ac61cc35dd5b1ab31e60c634c786acc19b6ae8ed186bbacea68cd867431cab5dd7302665f9fe33c17e27986c786659d31a2e6768c6863b3299aeead833c65b3a3b45dd1752c31a3b41fe33565575834fc12a30d830cc99327ace8cf9b963577061aee332668879733aced044d735dc2bc2ac89aee30d8357430d1759d59))
(br 162
(br 97
(k 7 11 0x17933a3b4d58e183b456561604344335615c4e1b3607699ecd98f68d570d398f3864cdab59c30e2dd6517f5641a25fc5e4d1b025f8c094d2824cc2a466b46c3b1e1562f2c3aeead8345790d12a4535810bc99a31e9995b1811af334270cdb0249ab20b4ace5fd1f0b3b4e31e59d4d24cdb0604a92b42a45a9d20a919a152334cf5e54d3b553)
(br 117
(k 7 11 0x6363d331770cd4fc18c31c65926ad9fe0152b99265c9da17220c518b3264db0668cb4cc5fc5fc5b05799641b26a385ccbf84e8a943cdb0b33340b64998e1661523022a4ad1662385b32c5646d8116bc91e116c0b1e0e21fe564c08a55e4a68e62f237e55d8f28c2d4b32fd53)
(k 8 12 0x5ccbfaa669cdb17122e63c51c2b667926c98c78519b6b98a3a662e6126126b99b619624c99a8e2f8326a5859d7369cdb1cd9f0f70c615b1ee0a92b4cf5e4a308364c2ae518ac98e0638a6508f536c61ccb54c31c10f564cd18e54ccb4cc099364b317f0d964c6ac50415a429a27bae66d8e6bb85b89e84791a5f88f8ad8ad89e2b6c39960ab56c266c3aa65f99a2b62b6126a9b0e5a82ad7705659324d5b0c38c998769c9327e0cd3445f8a10bf28c574ac94d24d335cc15d354a692617e51820ccb0e928d7709313328d7f54cc73fc296598cd9735dc0834cc0d11ad3328d7731c0acb26bba6608b33459c59b260d12ad3351ccb074946296598ac852aee63d7333caf)))
(br 138
(k 8 11 0x326d4aee5c470c15657b02a393f1691576bc32c6f1812ac2742bcb352d61089a8e33a35474aee1773d24a81964eaeeaeac20af0658cf2bd5d51c2bab098754d8109f94b47430c30ca10ce94259ccb5dc67474b02b8a7a3525a431ed4ae22d231eabaf21735a467cab8abb1ebca260c31a2d49611670c3314214579a2b4815c365836bc67899b1ebcaee35a19155c322c798756cc302e55b057932b0b520b7254428638fab49a22ee2d28e8cf1773dc55caf57419a6d8c3b1e2ee63d5b18f55d796054d15732a53452d790ab8584b8b5e2fd814f4a5a2e1714f43349eb1a28e31c5dcc35353317709fb0654c534478a69a944d7715715724cc331c3365cdc314d604af57559)
(br 158
(k 8 12 0x177152ab8b296152c64d8d0ff09d33a09d0fa659320735256145c0da0e62e5711523e85645647328478c584711592656725430eb38731524e986c09b230611e30641b5e2fc1852755911767c51cb8aee1062fc7364c2c26c85646118e2b659cd930d810d90cb45c5aa960b388f2e45fa9a19f302218a0aee3dc226a496a5685a8770c0b0630c9315e74952b48578c31572ee1865dd67564a085caa6093284254564749423788997e4884e83e84993a7486593254857857aee2a4f70bf9a944c3fc5fd136543b4478b087f9655a5ad16944d772d55d)
(br 164
(k 8 12 0x15923aa58bc9332e6ab8ac8b2a3a28e58428e5a917614b299acc822e6493a2d431ca68254bf36444c19e3e8c191e8e96a428ca889b3a0c75048b8429b205523cb54759308ba3aa5854cb52821132b59d05fa2622633a27eca95a3e83d4851131d65691e18e74a3a1732f2c79831db61d4d2a56911708ba3a1a2a69521735341422fd4d0a9a3a534995e416665857a3a8b9b215a2265cca9a9a2c21ab67d4d3448b99ac0860cdb02e66bcc736d832ae1833354744c2fead8c18e94fc08b754a326627e6399a7f8c087f859981386a3afe22e51d572bd5d)
(k 8 13 0x2d455d7916935e33581036d775c4c0a961b69f8b4981066b02ae833cb50d13354b58415730c68b020b8b0261830ee889d605793640cf63ca90c1ace54cc35a42bc23cc095216760c7157731c324bc8c53355d53418d64d3f0931611726d82759d23a658bb96523acca961652d456cd906348eab65a90a16a15a2264eb0a2b654d8d0bba8e54d1d0af16a1aa6c8e615b32a6751d02ad8f306ad8bbaa6c690ac98475472b20b9364db0ce91d364cb52c65489856b3a19d1f4478579d28e8d499d05dcc7aa6ed94b5e54d2a569068aee18a33a549960c2a7e63851cbfa260c344d772d5650ac94d14d2a418ac28579d24e98e33a1c431c9d2d57357541))))))
(br 210
(br 91
(k 8 15 0x578eb1495c5690c39a9524382c3b22b280ded79d6a3836dab3062d247c57860daf3dd4719128e21e05ca8abcb364dd5919d575335dc27200b97357936aedb36bba8aac8306b4b1e102bba9a0d661c5dc24dbf31d37014531c9331ea69fe181535834fd7302ba8984e4a13ad834fc71d4707f9265cc27eacb06d3861875b061d632629ab986314d60c933fd8702265099d60ceb060c9361cff0b08e9acac3986c783ad0f0b98c6146c18278a330d875dd5b13327e5344fca6a3a18622e51d3309316561c5f85dcc70cd99657906c982c2655bf3fc1ec1eeedb3636d775cd45061d5b1814fd650bbb1e45c1f44eaba3b559033ac1aba40817331c9d574c3b0aa6a722b64cc564c397764c5dcb48578d798eac8d7987605834f567)
(br 49
(k 7 12 0x574365935dd470a390f2bc326326eda8e0af5048baee0a5926c989e89960cb99fe6c83fd5b0bba96c18a582b2c9a8a57889aaea399a658648b315b32c2e26486489999a59817f1fd9b64ccb51ceb05e57328c0cd68c3b57328c870cd44c29612aab84a8a6d185dd4729629649b2617752c49b0615714b6bd17115345732bccf0a69834cc29a66d1f19b4cd5709e8ac9c330ea6b06b3863ce193755c09e28d8f26660d8756cc3)
(br 63
(k 8 15 0x64820caf32c0a588edf8d1a66378be899ab28998e02b24eb3eb995e8b84cd770d11413026c9960b332424ccd99675a8e2e62e65189308face12c55856ca4956b984fd7330e5dd33167020c7d2ad7744c13361d5b0b2b26b38b294d1875257324cc70c902725148359d9b0792e6499960a297359c83059d455cc9331ceb3fc64cb38c38b2acedf83b4a6ae60519fec3a961930d15cd4527a4e431c6caca19f5cc89a9ab395766c1b92ca5c56764c37e419c32725343fd4b5cda71ab0e888f87bb3eed9ab5146ad4d5cc4f59313d02e4628e6a6ae644d570d90d96ac1a2399ee17f3dc2e65e4836fd9352d770b315228c2e4eb0a58c9aeea09b2a39b61471175cca317f28e2e63d85fcbbb460ab5dc1d2abb36b994619f15766d7324caf05aaae51c43d7719b5cc15d284b52cc870bf86daee638bf97714951cb544ccf)
(br 35
(br 245
(k 7 13 0x52ccf02991751c075ad2cf87595ea395b20c2d433caf063ab618ea5852a7a2b69c9fe28e75926c98ac89f8bba9a8e824dc114b2cc27eae9d2a488b97715e3ad395cc10e8b8578c999b3ad470ab06c9265f8599d67fa66031d7324cdb0cd0adaee59cc73fc02d49328d5b63c56c1463da96bb99e033ad26788e9493342cc658ad97e75a8e8986ad33063a7229ad5ace33e33e89867d335dc61d1756cc3)
(br 259
(k 8 13 0x504d90ab88523e688ed334db0a310e3fc16628d4719c20c338a331eab82fc4b2ee3fcd90531775150f041a3e055a66418b30ab30651a8e57996043ae6518c99830cf96aa58ce11324c19f226adb1e196bb946878a397317f2ee21c2ad733065183457324caf33c56c56d8317930620c5f0b998324caf09330614624d7f05fd5d60cb995736d1319f1495cc56cd1afe7f8ad9830cfb062bca305588533cc195b44c0d7ae6a695699aee63876859893059aee999fe1bf2bccf8bf993306d7832ced15ecd8285131674ccbf51ceb1330bbb563464cd9b55c44c4cdab09cab215979d4d60d670b894d22e5dd571771564dcc756cc3)
(k 8 13 0x51aae2d487876ccf2bc68c68d8f0a695927ac0b360eca8acd89e94d60d670604605a361d8f56cc3167167186c18c18c99831837ec8509997e2fecdb72a39d61695345a8c08aba92668ad82bad5a9ab38a085ccc72b2aea7ec182aea499a17f2fcd79d6a3a261832ce5fcc70a91651b2152b48c397f5754917f063afeb4a8212a2ca508535672b6658ad97e9cb522263443353f56456c535690999b29e84cc61d8331d3960419b5e5672e62f25fcb382fc5784e8ed31dbf5cc930634cd5ccb30bf98e99a8a7f814b60caf28c2bcb306c84095e6784187a9a218320c26eaca66c08418f506794242a265598e192364344cd1831832ac518ae94144cc736c27a6485784f483284c73ac2ae15763c8fab6d19830a68acb7e61d8317f66d3330d77)))
(br 245
(k 8 13 0x56afa535491330fa3a53d17f14731eada821855a49e8a694752432ca4a82ae89e8664d4acaa08a3a922fe14744d4918f28e8e83d87487b14c59cab4f5692d430e4491332a56430eb28b9ab2cc86193360431e51d49474cd0c2ab222e594cd29a2ca09352d8d29aa08268c991e53438664d695051d0a51330a530229b3a266c3850ab69e9b217719d22ea3a7a1a90638fab49a24cc61a9a0558eb5dd330c345d594540ed59c59d8f36c52cff0ce987156bb9ee1595cca599e0b4a9a196acaee9982ca639fe0509566385199ebbab69c8272b3b3617734e6d8835cc3accda6607699a364db09cace27a4e5770f75cc3ad3366c3d9661472bc75869d4b1472b69e8ada727f8759171feb987585f861d5b31cff4cc931330aca7a5356730c2b)
(k 7 12 0xded39770ed2ee2e65a59f60cdb17330628e7590616751c638a3875b0665a660bf3fc51c3986d8bf3fc431471fe418758ac9493fc2bcd3a2eb985cc5f9fe9984690f0e619e354af1a73ad8324c0f714522a1ee9c836cd89c94b24c36452ccd36d931674cc1592921eccd3fc6dae6598564bfa6604a89b95e36d5917d3026154d66c564d5867b46c797755c6ace19330878af5358359cc3))))))
(br 91
(k 8 11 0x1feb28ed15d352604454aeab2b88302759135c5471ab30633a33aae8898d113d6e430d37565330af0c1b5e7ba8ebb8272bba9a57463c514dcaeeac80731ad0f36d370a2a9a059b7e126a69fe282c1aba3623349caca9fae62d215e64d811472722d29eaba04cd7764d3d13315d1fc76a72ac85e5690b98a11fc76abaa68758c3187356998ac87f8eb5c40af20d9b5dd93069dab0c71663adbf3fc3ac5786d9ee31d775cd4559c28c61c21e9f8b99873fcc724c18e418639265dccb06317328e4984fd7315d1bf1429ca1e61d833ac30629268cb294163d8730d5b)
(br 49
(k 8 12 0x7315ea38c98669922957708f917193306a390f2bc2e63387f1412ca1723155361c1fc2b6a9b0e2e62e45f5dc47c265472bcd9052c672aea98a69530ff2eea5b062ee14561cff56ccd32c2cc2146594619ae382954105cd5728c5f5dc5a4ae8cd44c3145685754717752d8314b30649852d932cc5dc63d370a4a2eabae65799e0de2ee60c266aba2a578a2949145302a68c09a315747d591393b42baa6992668c08ad97718760c6f09e932649b26184ccc909999a598ad81a3326adc020fc4cb0ea98d7864caf2aecda8e658a997718756c43c43de709961d8330ceb)
(br 63
(k 8 12 0xbf90e10e2bd470c91a2bb80934cd47166649d6050a7eb985ccb2926c38b9849a26b385089983320c0661ad130a10d208e5790655aee15b2e67f8af45c1424f49c9873fc2ee29a4e5676bcbfa260711ac5c9d6a998e15e31c2cac3855aee17324d5b0f527a2269cace7f815699b0234430244d9b3ac6ca8e1670a61a261c933fc5dc4e5672fe8984c8791815dcd903c91311c2d9d6a99961132eea68cb1920a507d3447305298a1325c90e7b8142b99652e4eb05c89d4e44c9b22ce172534264795cc2e67f926050977504302b39327f8eb54c4e4a08df81f4a12a41f4b95751331cdb173045ae6518298a3afe5dc0c555d9b5cc2ae45d7324c22ea59665782e4a916a15a32ca30b52cc8704983e89caa6bf855aee638a08a3aca524b544ccf)
(br 35
(br 245
(k 8 12 0xa5b1a226634614bf97752c54ad20af67444c44cb55940c75dd131a24fd735745a428e64c1d28988f2a5695042fe45c9317f27ead856ceb51d5d4742fa594cd1130a695252da914d67d690b495b30c5a42a466afa99b0230e2fe9f9131476055d524093226c988b8b552d6915b1774cc0c31f499365810275813a41f44886593a6388996aaea7a1476043a444d690619d20fa4cb029e82e2998d115d7258104e899605a90bb95233e75ad2a6857830ceb0c32bc66ae213f2bcab0c356d594544cc2ac7699e0c531c44c44cff2fc67876986ad865843d5330c33caf06184e98e748c50629855dc4cd6732d1314c1fe565330a90fa1a43fd8724c5641a455aca6783fcbf15331c678c356ca10a695959c1a33fd875941969995b19333d774f539)
(br 259
(k 8 13 0x2cc338504d90ac9a21664e4ed334db0258ff0ce1b6ab90f3342e660c5f2ee3fcd91330c513a3026ca8e57996043ae6518226b495d2d4a58ce19f2ee518a485aa7289a1e0ab5cc3458316616a344932bccf11709fab256d830bcae620c5f06892657824d5d30609360d7f17f15d27eb995736d1313f1a733ead97f3fc156ad9830cfb062bca305099e60cada2607fa9a55a66bb98e17e50476864d6716624c302bb93f4ccff0c9b5e66c2bad78abb3665850499b721464297ea39d615d2b25fd330af14d6ac5358359c63c879a31d3266cdaae05358f2fc9baae137284c756cc3)
(br 187
(k 7 8 0x21e17d530c50a144c689560d91832bca30c995e5999e19211f344cd1b20a120c6fc5f055aba142a0a26639b615711f56da318714127287aa62a62b6c3b060c720c2266289b9a21d83c8569998618e30c1124184304330ca10cd03eb026195a2cceb)
(k 8 14 0x678c79173345a84cddb063d7376ccf2bc59c24d17139152a98ad89caced685756718f56c61c8a95d18780d5323c54cd115b2ae334ae8ab95d3451d0488cd345590cdaae2ce5fc2658754c55c356c1ace1da09972cdfafac3c060dfafa565170d1aaec784884e9b21876fcc754ddb604c30529b21b26d816a5989361cbf09fa6610c4187154b2e62e654cc1afe1da2a664c52a7a17929a52a72b3850a7e4998e7f8b980c7284936fd8309c8604ed18130dab326a989c8dfa8a5659b07b29ac1ace159302a9aae1671667f8514a5302a9afe0cb0a32fc4ccc1bf64288a9930ed605b951ceb1830b4b06306b9b5e1534e5670aea822a69cafe2d222a4e4b5149139534cd63c16754c5cc31cf560daf0a9a72bf85356916a29a66b1ede85fd530b499979cc9b0628e272a99d6ac8c989fb0637ebf8a389fb06d78a6855d4d3358f60513))))
(br 245
(br 21
(k 7 13 0x66c1fe298ab87f98e41aa611f1eebb8282438ff14c61c61c5b0f752c47d0f1cd5336c1722fc731061960f2cd9534cceb075b2622a5745dd5915959c1eebba665cd9b0b394b64c3dd7336c3d821c758ce0eb674f70f761d532cc54c5f8c385f9b214a639fe2822cc3b4cb03fd7380c4194a10f54c8f3ac59cb995e4981e53315929ab3863c4cd674e4a483b449a1e31c8354cc3)
(k 8 12 0xbba96c685a856856b1ac98a6952b481f5730284c75cc91049ae628e1267faca5aaba028ea58be64d6950431c604f70692b6a38c397f28e49aba8e8b28b29b22663658104794d1815f4a917d2d5690e918723c23c89126aea9207b47d265810a596a0fa16a74952b4807d31ce92a41844996aaea7a0a398ac0874889ad214ac0a7a1332ee6485c8638cd325810469d62a65dcc75a54d0cd09f8af4ccab0c356c2bc66ae2aca2a13319e5585957f0cf5cced0639fe63d5b181187282c282e676a9ac682b48f16622662acaec8b38498cf3a461cbb8ada2668c8f08991e62b7e31e31eb48cf95959c5943b5676042949fafe2ce1cc57867a26b98628a68619176348d0c533431a6054d173594ed76419c12665ace12633ce917722668c8f1133462ce56cc3315bf14c3140532954122e67830ea9986226595412ba499420c09a361d65159165605670cb19333d774f539))
(k 8 12 0xe3a8e16723e68da70a09eebb8574530d12bace8ed60cdb02bd4760c306a39d64189f8c7075a8e60ccb4cc34e7591705f443514a49fe1fe51c51c398ff10c45c7f906c987fa660ed3ac678cfa2e0e63ada70cf3558324c296b3852d7714b5a422e5f88ba96b3b261595dcb3a660ac949334ff0669a23b4e19b6b99661592fe2b25fc794cc35668d8f2ee0c95f42eec08cead2a68d199d28aac8ac84554d32449ae2cdaae10f66ce19330cd2baa693d14d1835653959cc3))))))))))
(br 98
(br 196
(k 8 13 0x1f4d10534c33542bca699e2ba2bca69ee06395e8b95d27e74ab22661613641b2bbace1b250a9a3d41b2618f70af186186678618af3240bb344999fe05859f56d3730cd93c4336e981869995d5dd373d55948436c23c5282fc2185f9f2619b21ee6d8498cf08732c619daac86086355904686d635530619f21332f2bab0aa69b218359c2bab3ab21861327b8c754cdb3d5390cb1752b6574ed16917a2bce903658d2bac9815b2758d093575933a43441465c996769fe06c88d6944eb3a3b45cc3c4ed5d41da9c85e8f73642f4126c7b2615b24c8b3c58d0ddafe1375dc4dd7f6755d565410ac9822963024fca5ab218d1cc45caf0d5b1e59c30e49ab661a9a6c81772ed7335429c2966ca826d9ee031cd9604aeab217360460436d5d2445a459d5d2a54d3d4302575590564c115912663a2e0c133c6d85789322663abaa583fd5d4fc2b21fe30d5b365413a51d)
(br 210
(k 8 15 0x15e30cd519e3dc0c72bd1727e74ab20ff1773d55d0db1e2161604284558bb5dcff534055966a39eab286085d9ee056cc34dcf505dcb351cf736430c7b89b9ea6d819ebbaba0302d9b3ead98639624ccf4dc9f86c8b9a661672eeceabaa69e2aca421b65941b2ad9ea2e656c67c438c319e76824cc114b2bc2bcc73a415e99857a2e05792a33eada6e18163cb397e619b22ee5ccb383b4f5186389b6aca7217f33aae9650ae9652f55b15d1722c256cd90a93b40b2abad4a9608998e498d956ce93fc3a436c7493a15d2664dd7717723e32c64c45b1aad9e22ea0c32f44e96506197abab3a0c9aeea5b1a6cab2a0860860aba090976b99ee29615ea6859d4d30c564a39ea14b51c362a39467b9b20304d93455906c9a230d4d1413dc2b25753f28e7a9b618136430463a964fc146b995715731c548c1574365413a51d)
(k 8 12 0x8b345130af1861866a85e54b29a678bc9ee15e2aebc94727e74ab20f96343561eea99b2c08d682a4db1ad1f26caf2b483647a9a21733e452ce945c03e57f4dcd96057956452c0c324c22c638c32bd153a5614742ec2ecf70a69860c32344dd653d47b9b2055b02ac93f296534db1470998584d9344ff53434465812645af2344cf033ec6ab69b986ac9e29087694d0d91da5955b07694a605530c31da0c35dcb48c7861aeeada9a18632c1cc0696150f30cd907bb1e302bf9b6a99ea063aa66d819cbf8bd54ce944c0cb1864688b85dd3730ca13642ac9b8c336c31c4dcc33a40c6ac2cc8bd19429626ebb8956348d0c319a559daaca721da1b62a6639d2196788ce8c9aea0d964d8d1da0d91752d26586c8cb0cd9316906d534ba8ea789fe0d91d2b4a3a1b63a42ec274cc84e97963450a966c8748639b6034926c68a1365390ed061ad24e864c498ad67476aea0cb64c63c8b634f156541)))
(br 91
(br 196
(k 8 13 0xff3b4574d18b2b3a2b2d79d62b211336d370eb2ca1feb0a7eb983d55d2b20eb5745e4c2937565335dc1cc43cc39763dc18f61cc3047cb95dcf714d27a29a3029e85aa72ce8595395e48f9ea6c8659da0a11b269d830659262ca534c334e3020518a174d81534a0b06c384984745258161cc363c1a323aa68aea82c38648cb2fa87aee75ab624247456c1da6386d89a1b236d855653901b23b4ff0c0b0675b0ead83fc75acaae80eb6bdcf60c9988b93364d594f461c2cdc32262422a45d86da72b98ac8575591855ddcf0418c356489b8661d8353567)
(br 118
(k 7 11 0x8d059cc1564c302644d3fc3d57731c2e4ac88523e10a7a99a2ee2ca2b25e5375cc2e23365cd597b430c2ec3fa26dcace6d8638b88b8ab2f68224cd6e4cb1590c159431c5d9969c8428acaba142594db13932d3d0ae95228e6d861d5b32d41)
(br 117
(k 8 13 0xf233ac1ab2c78ae8c08e7b1e272515735657702c26c92630dbf19560c306c38508a0b3a282bca1ebb8c383654d2821492828e8e499629a64b82508619731ee43c524a08a486ca823b96161d9d63d5b0a6ae616a574ac94d60c166b9817ecea92c199a0a08e628d8336d3f0b897751432a44c36d73514574c38bf4f42bac1a7eb284fc9c88b5742fcc318317e99ab216161c3255d535670c78d960c282d98ae8d9196c1b5e0d924c63cb308ecd8604266429ad3026c8998b3334f70c90853353f2fd47)
(k 8 13 0x11d1453357704689218caf0c38af4dc306051b46bbb1ec3ab607d13aa694559cc31590c997351567049b0e1266384189332c31c5dcb2b0e61ab651cf515907315ea385cc630f614d15ea28f508f8be5c8b328d773dc2bc59cac80f23ea8abb98627e51c28eaca3a0498bb59ca399631c386b38c3ab661a8a2e651c59979524f50b3ab251c5d9ee6a8c38c3ae618344d3f06bc7f5dd47099186b386bd77076d455cd673dc5cc60d3f13927a226a2ace1135dd473d4db))))
(br 142
(k 7 11 0x50b0255c55d4906d0b3986528abb022ceb4a9a7a8c1830c7d324c79f215d284538f90aba922ae2bab3a9a7a9b60c1a9ab3820cbf04994a18ccb56c0c6c3819231b0ebc8a11812fa1b3192c3a9aab82954d59cc30ab986187574c91826d9d616918e22e176604c33655b17755c33c6382f42e44e9b2b4ab6a08c091508a97d30c8baaea489b985093274284be8ff1f43064999e0fa1722244e8ba234db574e9)
(br 117
(k 7 11 0x32c294c356c17532c32d7729432c31ead942c082ee17730d8756c5dd6736429459ccb142649fe1771eeab87b98359cdb5341b961c61d8332c2eac38614cb5dc1752f54927222a4e53d654a518713d2ce55d950519b631d7723c1ea55cb91823241735249eaae6581ac49b5e2babf98e89859cbf98e29a1fe55cc7a9217161cb3a7ae98be94d0b38da9eb721864f4e960553)
(k 8 12 0x2a649aba0fa2ce2ae32c578fa61a9a788ae8ae9b602859d574cf15d36d413b467409331c6dabaa09d22822b6196a59810c3196bba9a2fa5742ce30c59ccb2342bc2ee6c8af30c5dccb1f54d34447ced0c718131ea982fe63ab618ea9a9227a1766d8574adb4a5e4c7504e93fc30255cd92920769b69c94902ce61b026c8c09390bf98eae9b69eaa617934433e5a414ae8b021861327f8c9154525751f40b3976c39693fc8d07f9762f259ccb09314a2ce0ce50b1e35e61cff30c6d3645a45d4aea921671b45c8ed4e4db534f5))))))))

set_option maxHeartbeats 0 in
theorem closed3 : ClosedState 279 (0x20200d00000000000008000000000000000000, 0x2020208000005c001200000000000000000000000000000000) :=
  (br 161
(br 109
(k 8 13 0xbb3d4306c38c39ea55ceb05d98618908330c68d6510a5d8e558c061aeaeb98760ceb05b58730c60c0560ecc32edb3028d8760ceb27d8f0874fc4747a9410a0a3a28e7abb60c11421461bce91ea8e8ab9491eab698632265c32eae9411fc30ca0842abade8584a327a0c917a3785e90aa9b520d69a63f8a0b0eb68594abb1e15723ca50318de3d4b2b5a65d953ac574a497d2ca1a264ca0b1eb1ade16665cc184e55d0c3524f5ade2820bd15cc363c5142de9c8aea925e9ca17a14eb29450c316529d390ae8fa30c538204acaea14b6c583244a28618a73ad4933463465d5d16f18d63c45c5bcc35953919709363d45304ff)
(br 97
(k 8 14 0x12160c02eac6ac98348431eac93a5d8b398f06f1369e82e82ed5927545157474c10ac92147c4d99a2ca698878ff1632b20c6538a98b1b1e598de26c63c2a6b7ada698a08b78b7961524a68998b7b5231e87a82b6821ea0b1e1fe8bac62ce18d2c6d399163d59344f10cd16d5bc334b6a3e1651576cc27ab894d2cab1b1e2ca242b691d60cf50515493445bc9991627231e54d45304ff37469c29c10ebe8c91feb7aa630e17ab78878ff11d254dd0508f52544f992c1861dad32e0648d2ca96105309517cdd16519234c5045b8d314161dad32e17ade0f53243065bcf51392f4dd15c2c6a681bcc6bb2aca66c79d62ae1762ea64b1e15945c564b38438eb55c654654bb1912ced7ac6c795e060b1eac8b185f59731ea9a8a8f8cb8a506f30618745460b1e8e85d8a0b0eb1ade32e2ea6bc23a514beaeaa98789752fab1b1e1af6b4163525af65d6f3fce9)
(k 8 13 0xb69592a60af564b7a8e7b8654b78f62ba7f815c529fe53815ea0b0617563cb7a8e5b8284b70951fe2caa395e6282925e9fe15311a3e8b527c2de7f94e1715bca3861c5ea662d5832dccd16f16f3fc2f4a489919711d6ac5bd655755304c84fa662ce5bc7b034a66c1a8e578b786556f51c35a59595133565832dcc93ac31e5783d4ac98f2bc12621caf32e63d5706546f3ac17a2e44a9d63d4438d112c23a57956b7a8e2de23ee385245e9975bceb54cd3)))
(br 182
(br 98
(k 7 12 0x688d31963dc15ec79d61b934c7b8c79573ad59034e7a9b6a58a5aca1595a43754b54c56c63d5719b6c4688668eb1ba9983fd6907c8b96a5a52aec3a9a90821c4f9b61b6b786e9fe0b558417f52c4d9ea3ad5d51c2ba6d8dd4fc187485a50eb4554d47410e1b432c75b4a0659d652cb1b261a67caea1932f48f81d6d4902ceaba54830c579d65a832ca90cb2e432d9306598687812627d4732c8b3c541)
(br 188
(br 160
(k 7 12 0xed2d21aa5a4b50c7a8e1ee354db1d60568d11e4cb3b54511f0558b72b45499617e47ca504d8bb17f21c31e3cab258ccb03ca8ab29721530d263834eb196ea486a83ca8ab29fe18e28ab282dea396e659d67282de659861632bc2d25bd5328e65b5222e0eb32d5364cf1)
(br 164
(k 8 13 0xcd51c59411a3c8b133451cf73542345d8f91ee22a6a81e48d0ad29a548c09f20d143cf7334db0c30534cd2343c8a96e454c534dcafa378850659021e4c9845d572a64d9aa15a64c16225858902669a67882dcb51e208b16a408528f2145056a8ab888154ca914710a5899a7583fc3fd4b59455c26444cff5bd590c7832ca981c67089bde69c7f8a29b126432c32ca922c3347f9a2dc87f88b26c2de31d131d65aaa61d61f2d283ad695f42ea5a5b90eb2d59b51ce5)
(k 8 14 0x17f3954b23a2b234c32ceb0668ff3943d47f9b6a5a422ae47c3c46cce515715e1863b9d6c781a2c7aea4551d5340d53442b4429767a855d7f15b2aec7afa0c30c370c89ace0759861ca61cd563d5b06cc759b60e48a96adf519178c7c986c7aaea6826db319168cb3875ab61ca8b813663d8756ca5830ead94b394693fc18f1e4cd0abb1e264ad07fb72609b6b280c36e4c119a11a7b9b623e23e19b2fabf996438658cba3e6a86989b0cb3e417d65d7f44d5739444c44c5c429d571dccd3ac07f66ccb0a5aca32e8fae231e31e878618db18f43d7d17f18e36d4b55ced54c2a6394698ff65c33acc9691a3366d2834670d9d5f41ca36da36854b0db0d2a262bccb02a4cb16615e5fb3a5948107c8a9674b296acdafe0cb1b617e69869936ed83956917e66c386344d53dc21c729a6d9854d9b1b617e668d33ad8f51d45)))
(br 179
(k 8 13 0x18361c2c6c7a2e1ca57499ab208ab0ea683ad475751d1630c3a9ac1830d4d32a1d699aa69083c4d323a0a936cf50db0b954d630f70731ee6e8d32bc2663b5530ed2baa382a4ed36ceb0a916a1a63b4c10ed0598de6a8d33c4c34f445c4cceb19b2960b191e7a99a768768669d65c8758c39173d4186768d89d65cb520ed1a25c858cb530430c5c9aa19a2d4608d515229664cb96c599089b5655c54cc30d89ba8b8c7b0e7c8a9a420ce2a6f68b90c32a62a63395266452ca98c330e1a68b9f20c7a66a3899aa631e8bb72c0863c8ba9a2ba19b2bce19a635666c1ab66d7f5751318f1ad1aad5a66a38dd98f19647d535a545)
(br 143
(k 7 11 0x2de7c9ba2b6504ed1632de4fc29a6e8ed30d83031cdd2942e2a28ab8873946a8729a65c84d99709b15c26d8f05289b32c870ed27ccd03757128276986a982ec2a6bf98731ce50f10c98b7504e53542a42a5712d22a65bc618c752439541374ff07682d54933468c10e68ca997276a8a658ae94134d47)
(br 206
(br 89
(k 7 11 0x6ac524a68a08a68f3b4ec39fe1cb3fc4cd7f45c1875954906aa663954d0d11aa0ed2a4db5058f58c2c6d391752c52c22eb2899917565495bc3561bc0d55a4a4b369983348d1a67ac5fb86117282b49596cd7f04cd9b5256f51c17a758d10ff39407f2f42f4d30a497a669d63942f4379411866d90e15d0a094970d33296bfae20b51a236cff14930c474d30cba923949b35553)
(br 71
(k 7 11 0x18f2dc7f9d61fe30c769a21763dc758d118e728608898ff2f43d44287b8bd4842fc5e9ca1865148e9820c7ab23e5212926691a16544ca38534a085fa92c7ac60c35256f2dc52431cf51411fe2828997a549b62de54c3947aa8e28e2dc6d82442de6d912668c11412f4c363cd3)
(br 62
(br 110
(k 7 13 0x5e9522ad530cd51d490a92a61f2a3a8a09f97a32ca95041b615e559960519b630ccd1472caa28c7a425048d1472de0de2bd8f34c671750d14848aa3a0bd34c5245246f5bc23a3345a51336d3f0cd0bd2a4ff2040ab186a48579f26689097a28a52828e54c2bd8f32cab0a991d52457464d75504bd2a49b)
(br 65
(k 6 10 0x1ca3b42ec638db1fc2bca91a70e66982a5831631a62a58f02dccd1863ad495bccb08e8f231c31c7f1a61fe11d36d4b18e5495a1b61fc5bcd329c3069f85790f63c9b)
(k 8 15 0x528f22b25247c8d316e4082a65e9d63c4729521fe1bc5bd610fe34c5c4d292129a5494e06723a3c8698b796e48817a6d8de11d36d4b18e5495a22e32e4cd5313334a21d4721e11711351c45c61aa6a49215bc2de61917153514a6869a8ec782f4ff0bd30c578186788a39caa495715e2f8534ff1861fc548d314c51c2d9212c643c15316cb1a924856f0af18658ca294d28ec79966882f45aa424743f8669a628a534a929c2263fca5a923425a5450cb0e552c32ca59520de698ce0e51d6a496a1d68e95a133296bf9170758439a6bfa8e2a621e61b1e3fc9b7ac2f42947909f15e4085e85e9d63c4514e52a429a668f70590c3196b087f8fe2a430cd33c433451d131fe728ed3443fc19a3fce51daa584987f0eb34c8518e5688b8af27e43c354ff26c47)))
(k 8 12 0x2debe8b7047234d105148d58c999aa024cd1524e5145145304518529366e97e0a98bfa665fa8e7b82a4a505d4a95041ee54889524bd05e9521fe538b196f18f2dea396e669d622e3fc187304ff26c2e21e4ff1da1fe759520c3b069f96e6383acbf0d12827c8a29410bf134514a4bda475930375493445399a0bf1a2528c997d2f417a689823f889947075b06b7843c2fc8363d632dc45c2f54103dcd122ea49416e416c2c83fcbd374670a717a344a6941474a936c19b5256f17f2de0eb4cd8f54c3beb789994163c69c3442f141266c78a093321d7f51c2ae7291d05e97e668af45cd3))))
(br 89
(br 224
(k 7 13 0x618ff3be1a63543eed59475a4a2b66a08a3b2a19314971c34dbb6653363cc383b58f2962ca16524de70871d67b8c79810eb5253354c0de898282b4b56d99c30b4a9207aa66b4a8abe8395413e5475fc2266596516528e15d2f444ccb0d3605530c9b1e6e5594f454d2105e9a636c296ac845d7d54dc906690e44c7f8c32acc3a921f23369983c549196a99935056f)
(k 8 14 0x11d1690b1b32be90f15370d3d282bf82a645a7a1e2395415bc0f92c2505475fcb781cac4aa62a68e85bcb71f2a097ad580eb4ccff27ec38c486a8a9b0ae485f59b326559875bc3366956113208734c4d9aa28e1996b55377454c335470ff13354ca3bd613354c57547735c30f950454ca3836c6a89ad68bb27e0732343f8b18af1860e634c3f89a0d35844288e448398af1fe359a25fafea4858cb7a2e1da3dc52d9708b90e1da43cbea7ab7aa60cd1f2bf866d495bd4760417f3e4db0a28b9187524cd3ac32c2e4cd3b5650cd83e5450f95a5b3266a380ed565bb4cc2b29e94964d6f1651eb0eb5954907585a48d3c4c30354f130d0f0db3e4394b75043d6334ff18645c186998658af65ca91361264cc7b96ea6ac60b497a878f91412de1ab525696543c475a663b41b633468a9232ca90439d669830cd513334c9b54d8f))
(k 7 10 0x7a9b6c181fe6db06a39570594b74fc5941466da9656cff61c0de51cdb15e066b065b9d61a62dcc35bc0ad9767f8c33443b430ceb3342a67f8eb16f30cdb14716e36c1b65d9332a60be97a9e949282b785e8eb56cc334d8f)))))))
(br 105
(br 169
(br 117
(k 8 12 0x1861453029990e28e0ad11c998c393369c9309928268c2f53321c7f1331921623259d1955e4674c484899165c6bc324e90b119259bd63a861db30ee32c35e3e8c39653a4936a40d65153318d56c1ba2cc630dd2b23cb8262447432cabb2acbafa37afe2665045d4f58ea3463b2edb522661d261afa14528e4c8a082cec097a9990e09cace5e9865f81dcc323d8f16515723c0ceb1e7bcdb23d5905982cc632f5331b61651dc5e986c085648f05e90e1d261b02c481bc17a6590e9e8a4864a7ac091d65d6f)
(k 8 11 0x304538a49860fa314dd1db18156c186c097e23c23c30cbf6cc6cc4796f65ce905396f30c11ea395b0d4993574b90c791e18ac09867488f8ab8c0866aaea38618e51d2ad8668e947d7f0558bf09997e439721a2668748f130d8f6cc182122304ab3a41a25f868ade7889c94109b3945049e9d25cb12ac82fd8f08719730d7f028ed99655fd9d2ce6e88f832c49af218f17d1f2e415b5fc871564d88f8870ab26d973943020b297237afe4382fe47c6f2ac9b0b11aa2b623c7d30c23e4d9410499723e88f88726456c478bf18f47cc36cc09330c70cc39576cd7f06f1362fa63cc347d973a545))
(br 163
(br 203
(k 8 13 0xcd88995628aff95702bd9b604ba9130876cc14c5a5db2821412ac9b0630c51d255a26ad87a8a5b022bc1ea2bd4544d674fc1d226d4547c6cc759672b6c784c823a648d191d0af514d55744742bd45505cb13306ea8aa0b6628219aae8759a31574cc1d6a489e3f83ac530960b3644b28c657b360aeb3a9e87893d44c574b4848857ad274a3a2f247c5781d46f39415d5c5a91a12e2b48b4840acabc9eaa29560c506f5e4f523a2424746cd452bc4cceb24c1d644c7f36d7f)
(br 217
(k 7 11 0x3220f924c43b021414fc8fb261260f924cbf14526617ebc90e075a8aa0ab6c78748e50748964d8514e90cd394344f508b93375c3946b26c1e23595e0469653d54527a1e2a0a265589e9450bf0de8e8689ea07d0f93a5450f15647a95e05e8d6578358751bc1ac633ac9302f272a8a8b80f911acea8ab4a6616944c33ab4ab20e96743a4dd5154121d7f)
(br 210
(k 8 13 0x3267884c8b709916e318c992611a3268e9567a817a7a8960c99eabf9564d81ea49ace17ec788e83548eaba0b9515333d57f17f03863e87f23ebf9ea559361e21695fcb39ea57bb60af3c44842ccb93948e84cc6dafea28668d10bfa8a2425156509b0ab2bd1d574166a49454ccf571c1ca258999922662663197a1673d4b714928211d5bc4f4a2afe7a828cb4aca729560a72141fce5053ade0fe68d7f3d4db44c5142259b036d7f2deaea3a2f22feaeaca0ceb263266dafe1956b56f504eb)
(k 8 13 0x5745fd450a4ade5fcf5065ace3a459c74ab20deb262f27cafe8e8b78b78b3afeae8bf9674ccf5074aba1d2a28be8bfb263e51d0375c35fcb78514f94ccf571c87068def5fca0868d7f45c0f93de64d7f21c4b18f03d4b29c75147931ebe83f88f64cab26c2ae74855c2ad692744cd1556459c35458899926152559d2a28354b3aba10a998515672dc1792ba4cd672fea297124c5143548eafa2dc66c6a88d59cab3d4af1670ae87ca82e582c5450f95059b5fc17966d4927ab78b719b057ace9f83267aaba2ca1967282bd9b2ca7aa8a19d64d415fc2ba9e866d7d326a4ade5585bc2f4b2afeed83e56f29c292b797f68cdb44c06f70c99afe336b782d25759b5fcb789303155d374db066c98574db1361bc2fe49962be85f5450dd57499ace26656c6056f2dceb))))
(br 139
(k 6 10 0x17d6f4aea92049982bea7a74aae0c69d2578292c09d2c4ade0af161675570338c7b4a1f4af59c59c2f25f5b355ce55141330872ec57b66176bfaae31e15ec9ace1726243a4c307cb463c4af5bd59)
(k 8 14 0x28aa68634be8c49bb5a5db5645147a8174bd1265f87482e4773ac8f74c172524eb0bd2fc5147aa3ed18bc86ad4547c4784787487aa3e1d247bb614547c47b9edd8bc8e921c17a788eb2fdb31791333a44cc17c932bc2749981645d2ec788e923c2bc870689265f8b299505e4f91d2b2a8a14d27ab2a3af782a5453ad571413022925045c4a0bc68e8a08dda6670417674847d3356c695a371c604eb5656f06acf934a6545f579514336a2bc60bcbb67a8eb5341793d5451954f475ab2b389f8b78b7a262de6189fbae2b817aa08a4986b796e32e5042ca4c94134630d7f14927a1d6a08214bcab2504990f517e61ade438cb94b09f97f514ac94d59c564a583ac65589565391b15256f69c50428a7582cad5a8a61ace04988f17ed998628a75aae0bca92504525d30e3ab2d19860bc8bcba668cc3524595413ad6f63cdb))))
(br 98
(br 203
(k 7 11 0x28e7a9630c336c2f2a39d60759923fca5aa61d61b67fa8e2964fc26d474755d024c78ab67f8c7863cc32a6b387fab6b1875a2a06d91ec786da7e16930e759fe8ea9a18615d2666e8ed18f30d4d0cb0eb5fc47aa69c8a98db27e43c578574b2b5216eca9fe15310f15e618ff67460c7faca1fe0f130d0f10f56d8f58c5bc3a56947541)
(br 196
(k 8 15 0x2ae898eb0f71b615752ce918f29a75ab21fe3aca5826e618c91ee2967a9aa2966d89b9d6ac852cf50f536c75aca18718763c2b6c7b02758618db56430e759fea6a421b61b61b66088babaac85bcdb05858731c5fcdb3fd4b06e9fe2ba6da7e18e3dc6a8dd056cc363c7f9d6a6a3a2a63b43463b553153186b191337456430d1305386189321c50aa61951da2c8c7564eb027499564f536d390b794a44c36cb4a3a13a3a458cb49522fe57b3a1391e2ac91d1592ea508b195ec781523a85655d2843ac6da1ebf8acade0af58d8f32c5742dee9b2a13a3c55947d41)
(br 217
(k 8 13 0x16158cf102558163ceb0534c33c45f4e918f29a32aa39d6ac856cabaf22aeb4874823ceb22abcab20db55c1d6c08bcad2a386aca9b02454b4a9a1fea5ac28e83065e4eb51c18613730cf11473dcd50bca8e7589f9b6ac87f8c31ee27e52cdb0bca8e75aca0b930eb195b1633621e2688ec9a561d615352107aa960c363d5b14b2d231ead96353415b63cc30b097f3b4db56431eb1a2e0eb11343c4fafe0c327c3ac508db23d8f54d390b2a262fe2feb2ab22cab18b0832d8d58cf11612a62a6758bf8bfaca898ca8b931a07f10f3b5d10f71f243d955fd6318f0eb1d227e6dafe1d678ab2ba831c758b524c2cabf81febfac6c795e28e0c6ac2c7ac606db0ac7863d850f95fd9d5648e97a28e1b623aa3afe16343c51caf63ccb5a541)
(k 8 15 0xc79d6c083a46db3630c30cd55640d49eacaaba28e1fe3ad81594061ab675b02a687f8c3056ca59fe5d84fcff31c13f2ecff186788a39ee6a8a68b096551ceb09b993186b78558c160cdb565210c31d62f23064fc1366aa8eb4aba1373a40ab0ff304d52aec2aba19a136a3af2ac8ac8c2965604b4a9a8e86e82c6a695963cc314b16353431ab3ab26d859d5945d391690b4b1e594296d5969306595130c18adb1eb4a3ad48ae851ceb58411f3fce91d6adb2a09fb0ac195b0db1d23ac9d06585a58f6355b0cb5bcf156417f60d9d06596ab28b4867476aeab082fc1dac1a1e618469fe1524e4db5fd8f58d41))))
(br 91
(br 203
(k 8 15 0x11d1491710f90dd5a5495942e41bad8ad223e4383b51f28d4d282b181c36c5635356713711ead8a68728911410c6d79d761cd38a48a4aca1da3ac2d2e1847c3b28cc3534a0b1e0b34f458c1ba61acaa48728dd5056f18f38661c3ac8f1692fa2ea1da3757131eeb9c330e17a39418c619d6478a09872859d56cff06a57951430cbca9207f2854d0a4876a9a1caa091ec78b186c56353433689a7eb389e830d1d524a0ade6d80c73746da269f8674b3a7a1d623c27ec3b3a59d3956c3fc3fd3f0ae8c347c9b861b0eb1a922ca56c33aadb0214256cb3a261f51f2c7830c951da8f84cd1f75c674b88484dd30c768524d535aaeb5e27a878618394a124c1d889146c3ac6a687686bd8f2e43b5135058303d4832bc44cdb0b38b899232caf3ad47)
(br 196
(k 8 16 0xdb2b21590c3b3ab29ca2ca6e9fe03fd834fda7089b064fc5f460489aca17a2fa18660d65285c10a0ad269c302beb962cac18a09654fc22660c9373d9d113352bc9fec3830237427ccb3acc313317d126c98498c37ac242242389a330c99b0e7fb1ead843da703ad9d2f2c180e532250ba61423d59d534a086e860c6eaba758b29caa49fec38394d485db2224239585534a08518e552408f0d61bcb0985534585410e5525d32cc4e4504a307fa9a524e5072ab22ca4ccb0a9a2c2a0ad2ce8a4a3ec7ac61494743b55926628223e518b958c66c4747588e906c9861d490c3a925058f58cdb0eb1ba4cc2cd93149282b19fe1ca36c564cb0dd30d17058d49594a08759c70ff1d6d78186879696bc6760713445c518768bb1a261ba60f536d37565835bc15d36c72ab205658344cdb4fc57460ceb23a11764c99830c999d6c1ab29e8564c32260c322ec7ac622658d8353567)
(br 163
(k 6 9 0x574999ba1064cc60c266579ba499aa23a514344f50999ee1674cccd3742d4ed059ad27299610e1ab3b69f98344cdb024d93032c9f1bd836bc3b4a086b5674cd8f037b06336505335bceb)
(br 179
(k 6 8 0x14509e9393b559075ac22c67ca9a16564c44dab0d5a265bd9b1931862b25356363cdb04ccaf76c6d84f4f530d17036c72ab29c830c559955653d11353583)
(k 8 14 0x13644c2d2899b60d556433ac3aca165394bb3fc06e846498e798629ae5b0e1cf3fd1700c73b5594fda70a68c0995594ff61d830eb17128461c999690ff2ac5143ad595859d0c30a2bae7acff47d8f56c21e306d7a6e07c9fb6745057960c29ac1b5e1764cc2c2e984cd8377cd7899bfe1f8c18b61aa2ca2caa09ca0fa35e509ba499fec389e89314128c524f914111e1d69988783e54d17550591072a9a3e585075926b0ba65989e86a91d282b48c8899983524f90d117656c7c86d8d1505616745c4a4830cf95351f05f8c69fe498f7061a9a8f8ca8618ed30ea681caf2a926454160daf63d630c3075986c79830eb47423a7fa7e2c65f458d651692fa5951d03350f0cd28cdb0a33ac1febc95d3955952447422a32ceb0619826d8e55642ccca9615953d0ed1a23545a44745d5632a4db0eb0d53fce55056f)))))
(br 84
(br 196
(br 139
(k 6 8 0xdb30c1ba36d493d423c524d10ad97f1ca9e83a4bf98ea4b027f8bf88f03fd8131cdd0db13d29223cc73a51d)
(k 8 13 0x2b65bc74a920eb56c1da68ac6a08768879d6a687595b05c9963443454158c2f4534c91d28eb1e0d9986ab8b1a92296296d389f94b60d5d0ae8dd1a28e8ab8c1ace89860d0f01da61a1ecbb1eb1a9a2260ae17f6746f17523ac7ac6a09b60db52c9e8324eb2baa4852cb7aba18631d5b069d5d524322bab1eb1a82024cc70d130d8731ead8dc8a48c0942e9872b3a32e0dd285d333ac791f58d4d3fc0fa378a69b63b474863d410769a23954d2e415d5fc574c3ade2e8618c6292504a511e14a13d295ab09e94a659570cbaae21e21c1965293ed9a92ca863d4d17d4e45d42eac7b0e0eebea9209b61c3a4395877a4d997d4f5813ac1ba394534394cb17a6da72196a08605710cb0619dadd8c95bd3d0bf21e5bd4944c3a45989e87289b1bac79420639ba0a15bcdb4e46040fad4aba9e97a15d5051f0d10de8a32fce506d97a30c4cc5d5af32a649d60c91ba3a58731d493fd53))
(br 163
(k 6 10 0xceaba578998930a9afe378ff1912bcc9058a922ba5399a2ce2ce5fcdd0d0ad259d9313f06eaa67f94e2260a117aa99fed19b60ce8a2a968988e9d62263fafe47c22678826c89afe7295636ccb)
(br 169
(k 8 14 0xde6d83ac5f4695245f4bd0eb15d2ac6d9960dda8ab885c58157432c638c315d36d9d284674524c0ae206497128581574b30a48c0a8a302ddae2302ae9d2065b4e63dc305f54572cd9b0e2c644d4b5e42bac08a48c9aba06da8ab8830581574a170410e2922c6659661712ba6d942f78ae96369d9d02ace532c474899b634e21ceb5e47f5fc32c1493356314944cdb0285cf1645888e876ac6379861da63c588518de1422f41863798f524db05ea7a1335f5490c30fecd90e75ade0c35340ae6386683b4573a4c35151f0b105b142648a70a694228a17a0be509d6668524f1344c30e91421d2a486e813a409367497a1215749c8748bd0999ba50b025257f0499ba1c1146a29d28f98e29a4f427a514c331e508285871465c44856f1690cd5bc23b7a19a44a922ba0c36f430c89524bd36cff)
(k 7 11 0x2e251474811f28ccd3b4514b3849ac6192579d6a6868a8219d1da3a541050a1e47d4d03b56353567163386adb0619a192a68ae8668534f1345630a11d2ad98614d282b18a48bd0dd284504e956cc73fc2aea28619572d2a484fcc757464c55cb7986be85a54913f57583027ac098358cc30c1a269f830d572ce0ed30c47ac6c7830d633fd4d0c717a1132f55d2965bc0c343d830e563d63504db))))
(k 8 13 0x37b86bf91f17f14947d6311d2b20d55648eab623e3a41e2a49413546eac6c78638142294cb0bd18f2ccc93ac870dd0768e94cc3a51f58c2fc304ed05e97e304639d2ac986a985a8951933542b2594e513d2927498e13d12a0a6b66999aa5d85a863c4b22cbf0608e91413c4d51ba618559b30a10ab3942ace944c0c1a7e5e8961ec830509ba16a7498663ab612116a648788e51421925e8538bd142bf83088b16ac797e02258f09a789aa374c30e503a4c360430c52a92292149395212f5870b2a722ca47d5d302bf98ea985a8951aa0aeb069f88988faa6bf8898a361cc752cff07897e23a0e91922ac7f5fcc71591ea6586e88f3020c93a46e98629217aca8648bd604c70e9306bf8518bb52c282619530a49aa99854c9997e1812925e93331c3d4524e90c1374c361c1766a8634b49aa374c363d5b3fd17)))))))

set_option maxHeartbeats 1600000 in
theorem result : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro c h132 h146 h128 hc ho ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · have h129 : c 129 = false := hq (129, false) (by decide)
    have h130 : c 130 = true := hq (130, true) (by decide)
    have h131 : c 131 = true := hq (131, true) (by decide)
    have h150 : c 150 = !c 128 := opposite (ho 0 (by decide))
    rw [h128] at h150
    have h149 : c 149 = !c 129 := opposite (ho 1 (by decide))
    rw [h129] at h149
    have h148 : c 148 = !c 130 := opposite (ho 2 (by decide))
    rw [h130] at h148
    have h147 : c 147 = !c 131 := opposite (ho 3 (by decide))
    rw [h131] at h147
    let l : List (ℕ × Bool) := [(132, false), (146, false), (128, true), (150, false), (149, true), (148, false), (147, false)] ++
      [(129, false), (130, true), (131, true), (141, true), (181, false), (175, false), (189, false), (197, false), (75, false), (77, true)]
    have hm : (mask true l, mask false l) = (0x20200d00000000000020000000000000000000, 0x2020208000005c001200000000000008000000000000000000) := by unfold l; decide +kernel
    refine close_prescribed (l := l) ?_ (not_goal ha) (hm.symm ▸ closed0)
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [h132, h146, h128, h150, h149, h148, h147]
    · exact hq p hp
  · have h129 : c 129 = false := hq (129, false) (by decide)
    have h130 : c 130 = true := hq (130, true) (by decide)
    have h131 : c 131 = true := hq (131, true) (by decide)
    have h150 : c 150 = !c 128 := opposite (ho 0 (by decide))
    rw [h128] at h150
    have h149 : c 149 = !c 129 := opposite (ho 1 (by decide))
    rw [h129] at h149
    have h148 : c 148 = !c 130 := opposite (ho 2 (by decide))
    rw [h130] at h148
    have h147 : c 147 = !c 131 := opposite (ho 3 (by decide))
    rw [h131] at h147
    let l : List (ℕ × Bool) := [(132, false), (146, false), (128, true), (150, false), (149, true), (148, false), (147, false)] ++
      [(129, false), (130, true), (131, true), (141, true), (181, false), (175, false), (189, false), (197, false), (75, false), (77, false), (79, false), (201, true)]
    have hm : (mask true l, mask false l) = (0x200000000000020200d00000000000000000000000000000000, 0x2020208000005c0012000000000000a8000000000000000000) := by unfold l; decide +kernel
    refine close_prescribed (l := l) ?_ (not_goal ha) (hm.symm ▸ closed1)
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [h132, h146, h128, h150, h149, h148, h147]
    · exact hq p hp
  · have h129 : c 129 = false := hq (129, false) (by decide)
    have h130 : c 130 = true := hq (130, true) (by decide)
    have h131 : c 131 = true := hq (131, true) (by decide)
    have h150 : c 150 = !c 128 := opposite (ho 0 (by decide))
    rw [h128] at h150
    have h149 : c 149 = !c 129 := opposite (ho 1 (by decide))
    rw [h129] at h149
    have h148 : c 148 = !c 130 := opposite (ho 2 (by decide))
    rw [h130] at h148
    have h147 : c 147 = !c 131 := opposite (ho 3 (by decide))
    rw [h131] at h147
    let l : List (ℕ × Bool) := [(132, false), (146, false), (128, true), (150, false), (149, true), (148, false), (147, false)] ++
      [(129, false), (130, true), (131, true), (141, true), (181, false), (175, false), (189, false), (197, false), (75, false), (77, false), (79, true)]
    have hm : (mask true l, mask false l) = (0x20200d00000000000080000000000000000000, 0x2020208000005c001200000000000028000000000000000000) := by unfold l; decide +kernel
    refine close_prescribed (l := l) ?_ (not_goal ha) (hm.symm ▸ closed2)
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [h132, h146, h128, h150, h149, h148, h147]
    · exact hq p hp
  · have h129 : c 129 = false := hq (129, false) (by decide)
    have h130 : c 130 = true := hq (130, true) (by decide)
    have h131 : c 131 = true := hq (131, true) (by decide)
    have h150 : c 150 = !c 128 := opposite (ho 0 (by decide))
    rw [h128] at h150
    have h149 : c 149 = !c 129 := opposite (ho 1 (by decide))
    rw [h129] at h149
    have h148 : c 148 = !c 130 := opposite (ho 2 (by decide))
    rw [h130] at h148
    have h147 : c 147 = !c 131 := opposite (ho 3 (by decide))
    rw [h131] at h147
    let l : List (ℕ × Bool) := [(132, false), (146, false), (128, true), (150, false), (149, true), (148, false), (147, false)] ++
      [(129, false), (130, true), (131, true), (141, true), (181, false), (175, false), (189, false), (197, false), (75, true)]
    have hm : (mask true l, mask false l) = (0x20200d00000000000008000000000000000000, 0x2020208000005c001200000000000000000000000000000000) := by unfold l; decide +kernel
    refine close_prescribed (l := l) ?_ (not_goal ha) (hm.symm ▸ closed3)
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [h132, h146, h128, h150, h149, h148, h147]
    · exact hq p hp

end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 :=
  OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3.result
