import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-
Green 14, W(3,17). Exclude 2 prescribed colorings on cells 0..278.
Recover the other four central colors by opposition, without a global symmetry.
New branching certificate: 22538 leaves before the three automatic splits.
A leaf consumes one zero bit. A node consumes a one, a nine-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 256 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1.lean
at f52030a916d7656d2509e415742eed565a74b1ee, based on the Green14.W_3_15
propagation checker by Michael Siebert. Use direct codes, not a prefix table.
-/

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2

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
theorem closed0 : ClosedState 279 (0x40000010000b00000004000000000000000000000000, 0x4006c401444400000000000000000000000000000) :=
  (br 166
(br 102
(br 155
(br 112
(k 8 12 0x177245890db1c930228afa1b6b48254578596c46c41a49d1951a24289218b1a5690c5a7e33a161145a527491464186be80de29cdb2dc1ec2cc9d05395b61c9130d190d59532d2c5866d7f0bfb3a61ab2918f22b2062e48ac9611e41b6d88248618f23d8a994e8c83a4274a707482894e4abe21882b97518e2ea274eb1a4585815f406f36d8f1e60de0bfb4a75a7e31e578f60f24fca75a4ab0c312231648d950f318b48c0af5ddb151c30e7059d565a502bd8b6c489815ed8b2a34afa16636ac393f07b2bd692340f65584f8c70bb98e0fe3d9562bc6f02149f1466d9be0f2604de8c0aea0de5dcaf0c0ab6ab823c7913a4898612328e6187b05708f5d463c54d7531cab04fd8f1815d4ab17530ceb04f8c30791ec6f07b214db29ca1)
(k 8 13 0x1566382dcc4b4a0f2724c0afa7c867cb49560458bf2849f11a7789882d2de89f5f456d470d12dd7717716e27d596942dc51c51c476f4b285f517063c696f4d15dd893cc34a9883c46915f204eb0469221873ac817a4918bd95f1d206f902d89814c411a34c56cbd8f6778c587b1a66f86057b3a5770bbb0e0816c4c0aea75afa069274ba9130ca82bd956f44fab633abdaeea385e5330918748f372cbb0af0f35d59b0733ad73133075aee398695871815d49f0ef48d8b564c304fab20b2ade568a70a14c4ac9be15621e48854cab2041e1654b49811ec116b4902509d60d32fa40833ac797d5a4c08f217d205313e4db))
(br 152
(k 7 11 0x5ec2f691ace5940c34cd0f05ed676d43bc5fc2fe3c98670aea919422661635952302bc8d0d891a70ac6c580f270a460c348d331232b2336d0aaeb9b4a0810618f270a661c20ef0a737e708538b39de618623c83bc2ceac9c2da8266709863c94291afa0b718623d7b13a2ae2aeda9652342f654c33c61aae2a7069790c45ccbcaca408b29a52443425e4342abaea342d290215717b59c5cda56848d284f1)
(br 153
(k 6 8 0x1753850f0c33c4061aea70a1e3c5730910e10be9c25ba1e2ee1772758908b96e30c45b2a78ab618627e0e91c2d287495ebba1e48d61)
(k 8 15 0x33a709891bd5a46d4c49a95dc6742bdb532aaca3233e2fad4868d9b1a933a61ab22d21cf43cbeb5211663c6f8d8845b3a1776c5a93851965443c57c879e10cd8f2d8afaba891857a1e0caab2918d4a1e508ac8e78f3684f115f3c20f31a6bd8bd8bdbc278ab219b58da10b191f0f15dc696c57d15f1775ed696d567073d9b091312d2a1e2460c097573cc4afa1221be50b4a87b52070b76ca83c5950a10f1655e562437c6c421450b4a122ca9c2d4a32ad868d190d8a32d4878870d832f68cab22be60cadb0210a5dc5dd670afb3660d136d443c604f15d5791771a558c18629ce12bc254d286c577302be8bbad2698694e148c37c694e10488d29956c4e158d195845a436cb18c599b565cf062c2735a70b461c23acb4ae60b48ab0f25b9c2091385595e43e41d66da1e1d6b9a3e1b61953855910f58d6701b6b1a1ed28c0ad20d2ac60b72458b385195853f))))
(br 72
(br 120
(br 152
(k 6 9 0x2dce902fd172f42bc5f96730cd3035a4632a55d5917e6785bc39c698284d355ca9ae6d084dcbf605350a104d2cad8848cbd9734dc5cd57685a5)
(k 8 14 0x4f9ce9f85ed7f51c0711e6a3af6b387382dcbb5cc39c5089196ec5a6e0dfaf2a382bd73051a46cd85789f0d51a64d8578d2ade57c8b62d370d0b0a57c30a4647995e0450f2bdbe2a3ace2ce0af66c2ce67ab6a3ac66185f8c299d2e65e5590c31773426052119b1336949a97ead85dd5f312b39ae1162743a49311a14217c4992109d17a5f9ce14756c24c2bcbf0ac97e68a6e619d628e2340de6b96e04d916344b717b06ad852749f1a422c2dc4b0ad0ada8e5bafe16ea997a33a614eb94708b04a51d891b530ad0863d9d0b2b1e51d8508b1a6b4863d7b2cac4bca189674ad8b49a16d44dc15e9b96eb2b7a0b3b4215eceb6a2fec2ab2469ce0d355ca982b2d293a2eed5a6617b27466caf09d15e688d34dc27c2fe4fb4613e32c6f09d2de43c4faeea398613a6245cda50c5b4a0af185274b75ec68c4e8af27c31c4986ac6f60422c63caf2dd654dc1592feafb0a6954735513))
(br 180
(k 8 12 0xd31b41b4af0b3b12464d709b9a632a694bd8d511e578508c58d511e5785e85f91a27e2b8d52ecd708b10a26c51c9b9a6899ce18b4dc51d671672bc34c5fdef30219e518b3ab28981165183684991a509866b9be0af08b2dce71ab30e26e5798613f4642dc6556543c30e8791930c464e71f415e8985b8c1ab25f8c393f15c2dc7305797e7982fc61d5922c2fca39372bcc32340572dc5fac21862beac8c089c8c32b2c59b69b97a7582fea3a3211921eb092a21e14248c2853762c31643c50a6ec09b61730db15e61d8b4dd5905b873916d591b44c16f46c6f86591b2b257a8e0e762d3f59ce1)
(br 140
(k 8 13 0x66cc582f291b36246c5b3e28ebd86d8d7ace057afe9b85fd231b6386bda8eac98617e5dc13e9f9470c5afe5e557564d709b91e12c67862da92b22f6c2812d3703cb4617a9aafe26aa9af24e8a38b286513a4695e8984682a846ab28989b97f36c44ccf15b2ae0db58c6148f8bf8a32755951c17937ec5ab29b9866f8a38b389b8bda8eac9861632b2a39ae7982dc87a8e62c10f655613124a88d833630c956156305bb169face27e1874dc27d3f28cb19b62fe0976ad791851856c4bc82f24e91b66ca351c30a38616e31d8f5e49d4dd13061c6da6ee481b69bb92f88e485e8a3b5308b0a0e189a235e165417ada8d480da5197adabc2bcab270860c5cd9561c6ad130c31b68f828cacb7a17944cac889b564e8738ac9865786d8bb8384b75cd5961d370952b23060e12dc950468e65f9ce17f6540fa5b862d5328c730a1384db4fceb)
(br 210
(br 70
(k 7 10 0x2623a4f35ccd313f2be26668463c9f96e5657339c3840e72bd474845f82d6abae60e74cca3ab68982bcd089316e739d28784c4bf2b2262798e148c684186bf96e1ce98863d8918b684e906f8e173c2bc698a3624d0a2618b5dc15e34ce71c23ad7356537)
(br 80
(k 7 10 0x16e36c6186d8b708f30c350df21e5188793738456c565370db0c31e639c791d46d044ce756c9b82fc6db126a4ac9aa4e858c9b9861372fe4ea260e756c07b36c6f1869b9c235226e2589c88791f1774dd895fc5182597f1464e8c73acbd)
(k 8 14 0x13117f37e6f828cb70da7082fe619be57cbf0618df1e6d58cf34c35c5953117f3061b6b1959385230ad9c24c42dc368b09a92742dc69c3986d1d444ce112c2dcb19311ddab0aba621c2b0afe08b264538af33ce709f10f2bc564b08fa2c227433c48c879461d6344b71349910f0c4afe33c6d0618cf2bc5b89a40848561090ac2f884fca35942b2578770f328c4d1d46513f37e2b23ac61c9f9c25b858c519c29187c5611311662ec58c9f9d63b8b189673858d5b2621d658d6143c61c0766195e09b96ed386fd312c26a5736ac15e878b71596a46a5316540c31d430d0f2cc3acb70d421e749590eb2dc3cc7095e3b836c9724615e4fd0f28c4d0b997f12c3b8a31890a3564df89183ad7f39da91d45849f84fda95fc384a343c6d0e70e72dc36c39d7f1468784c4db051b42898620e12626d8d0a260bf1ce5b8b08618e75fc51a1e26be22261136a57f0564e148c3850f28d9d27451)))
(br 230
(k 8 14 0x2dc3686fc45b3626e22d8b39c1468988b2b636d0f0c5ade1c239d7315a0c5b3eb9816ec5a6ed88698e7039d9b43c530e762c3846d15a34af226e15939c879c20df1ce1cc70a6e89b3a9a844c2dce14dd5f051a463429b8ada1e09199b62d6f089b521ce265312b2b982bcc59d62e63629ba260eb3929bab2cea6a0eb47c44c615594dd5f09b9d615f1d65f8e95dc3ac4fcbf1d2b184d8698a34dd136248d07150f56c56cac82a64c4ac9ce385736845dc98873869a1e89af29a844d3511f6158911f57ca1)
(k 8 12 0x27e2f613327eca889b3a9aae67385fc738eb4d46857b02bd4759cad875ac2c4a1e2b226279828d953852309faceaf8027dab4dd8b0384db15f44d376059d10f1594dc3369baf63025655f5e5c5060cc598757c4dd7b6844dc2264c4792b2bd8898ad1131e4acabebcb6a19d09d2544c581091a62acaf628e59c9b8ad8c3aced4b12ca8ac8b995b17f2f69ba262e62e6aba620a3af28795f068451af689a6e6f8988b9937564f30bc8b9ab29b85e50f0675792753744ce14d4a1))))))
(br 120
(br 152
(k 7 12 0xcfb165cc67c8b2fa18e55d6702aecd9a318b73c6f2ee619de17f48c091b42b797762c0eb765950e71a6d083acbf605734dc1d29baa69a81869b9920bd68415e5689d6042dc7998e74811317e4d8af45cbd0af32426e54d6f0bf1855bc6d1731b532a50847aceab986698518af33d7b1850750cf3b21248d2843165ecb9a6e2f618eb9aaed080c31ce3ca26468816c5a5)
(br 172
(k 7 12 0x2f6998bfaf20ceaae9182dec598339d3f06bba6a382bc5d4d748d730bd0750cdb6af09424fd794641ce2ed8b0e766c5cc13eb9b760be4d45089b13322d9b13913e157274274d516934c9b16f2be45cbf916c59862d2142cd8bf8a309b2eeb4b1657830cd10690692345ccd295f284e7061a6a57cc93ad371470c2af636aaf8bb8f30bfb2a6d4c2be2a398613f5fc67d5f35c36a3cc0de388f351d7b2bd67)
(k 8 13 0x73a6e2b659c4dc146d88578d5aeac4ab675aee068474a8e61aceb1835d770d0aceb18d897919f1a362da144c4dc28c748ad96735d770684c359d631a11a156c63ca3a3210f4dd7b44dbd1f448ca389083121172cee08d24e97e09d1a43e946bb9ae0a328446874874b0a4dc9d09d1541e6518fa758116379ae11a1562bc7d17f1a626e5782fa2ddc15ec9d1a415a3a81548b0af04a4689d1a4a139c234508b49890aa1f4810af0698af56c34c249164686c4d6b824e8d261851d892f60b7342bd93a08b2344e9a209d1a4a1355136541ae3acbea8e0b7192284bf1d29b82fa4e9896ac2eec4817f73d9b57d7951c34c5ec5ec4e8f208b674356bd8d2509ce13e5942dd7b3553744d81)))
(br 78
(br 140
(k 8 12 0x1a5177624e10e12ce28c89b52113384d483858507085d4e144d9b0ba9c22ea75ae69b8bb81d6c3b3ab9a6aac8ac9372ea070b52899594d5e11240eb3244c8fa12a037c850ba90a2358b324a31244d411dab0ab54c46860c53b0a30630655a6a04e09414e578621771ecab5d4a305395605baa62d83b8bb946378428a72ac3125469385b1051cd76a444c30cdf09935c7d06918635c60c11a5984955c519be0da0d748d570bf84695ea3af673ab217f51cc58b092a1ab0b196ea98d26a406f30d571a95dca35d460cb18b1a7eb380c36156751c30a4d8ab17b1ed3706b8c314ea3b520bbb3e35246d9b704e88e689a9755fce8bc20b711c2a69a8f6d8af28989a89a91b7e461470c79bf24281be29d85216111757c55938479)
(br 190
(br 192
(k 7 10 0x2be2ae5186fdcf1bb6ac9ab829b81c29bb466ac3bdc53521cf66c4dd957055b13719b15f7ac66c39ef4b3ee2b9a1131337b5356a444cf686ac799ce26ecdb8a34e39e58cc31bb3070a9c5655c15cc28e6d98317b1ae14739c9b9c2e285d8ef65561)
(br 156
(k 6 7 0x17b1372ce2f6b19862e66146a4aface6b8565852f210f246c2ace708708619ce55cb3851d355e4316c29790d59c2d297b4dd13)
(br 216
(k 8 11 0xba89a9751a45d4f8857d130956141e5751134d4696a40b08924a9920c4f884c8c90997c44103d93234b2a1cd5d46149a8c95e41cd0f689956113204970491026483235628cdf8d59631ab44ce71573e42269a9850d5b171489a21e5845d4bb8e098544d377c435621e51a2612a4dd851134d407b6ace7137735751a4793846fcca975091895694baac603857373da530a0c79c23ad735d5330b799f36c0e166d730df5dd130e99ab146bb83859b5cd754dd31)
(k 8 12 0xd08709892bed485d489b529a819b4dc50ae6ac8898e16a44cc9ba62d284dda12c21ce3e2385a51754d5a901c261b7e39c4dcdf8b39cef2ab2e0b2a2ee30aca81cf695c15cd59044da95ccb0a6a0759d2bb9131772269a862e4843c6b9136a444cd48fa0d5b3ede8cf853b1621e29d636840e74cc7b14ed49c22f29885e44d0699be382738d2ac8268c90d26a410f1cead9676a4266c58bba6abc9c2073b4e17b7059b714d2ab235213766da126a266d2a62f08615130e0ae6ac93572479))))
(br 210
(k 8 14 0x2269b826e7998568531021e6d9c2b086257732a0db1d61c26759b0e174d7356537070a460db2460eb72c70992b9aae2e60e15cda14dd3101b67091343d5b2c22b210f6a55b2c2998bb8a132a1c15cd594dc3b2705730e121ed483cd73685317844900f6ca8fa2e66153126416107b214491b62c220b2a1b609990a24946584e113324632a1b63b8a35cd3132409b8e2899c22262fd31235b10bb9ae26e89839c91ab61333a5611a10c2b42898ba9615dd37384382b981ece11850e15cc5f0c290a674b7070573384a14dd591331a60e155c5ba461c1614615b11850f35cda14dd311e40d14dc704bdac66187c863887aeead9ae21e39c5645648d18b1a119f704db1c1564a14dce108d0bd0b70e2709420e12dc32ac79ce2eead869aaeb98ac8558f916e1be30c8d065577704a13853744d39)
(br 100
(br 240
(k 8 11 0x28cbc8bcb62708bcab20e10f33ac2e634ec5ab25b8ac9429bb02e286fd8135213e9883ad8104913e98bda17b5e457d810e12bed4afe2461791ec2aec09869b81241d69b96e59d315eca35d43026c53119d352708b393335e36291898ae6173604316bf973302aca6ee081d29b9d62ce5cc9bb8213338248c6fda11245ccb3b62605315ed950c192a21e6d8b9937384183183254eb1f470aee1831b61bf4dc413ac70b020cd8c0b2a5e5734dd59037ed4b2ab98bd8705955cd374c535)
(k 8 13 0x3823026c5790e117326ec08bfab2cea6a1b13840a330d37565c505fb6209fb82b9b02ca84fd732bed489b9b11b11ae1d270aee10ab18d08bcb620d48a330d751e53143c28cd4832a208758b232a262ba8624a8758e128db109bab24c439cac935384790b1b52565210baae61754cc5183d9d69b89babec096e26e6a47083ccc34c4908618d70655594dce1262c09422b221e9887395936219f0a32dd376046045e44dcc367cd88b197743d850adb922a62f5b10dfa6ec0aea03cb1637ec0a6e06da6e61979615c1384181774eb17f1596144dd7538411a54d854c4ef0ba838479564384092709d6c08604eb2dd3757dcd))
(br 230
(k 8 15 0x2663541b4a98f633e62ca707f18e4b889862d3767c2ea5ccab4cce7039d9b2ac54cdb1133762a66d95b60c2aca743c2b29b898a1e0538be0136d39cec5b8a2ee30c62ca7614b74dc33ee28bb9636150f385c10ad90f030d532ad373844dd313bc03d95670a6e2fe60c1cc70a6e89abe0bca1e48c4c4ef2be10f246adb12ba89c86909ca2670959302e280c367d391ce43ce10afab28f931614a10284c31aa1d256443c9ba26362564749aa70821ee0b926c5316148d)
(k 8 13 0x26eca9a93a20c4851d7f57da95d407ca269bb02e2839c89af61373ad89087b12d485b85b9ce037cdb124c32046ab82ca8aa062d592269bb0212326eac87385cd594dd811134e59507398756cb382269aaea272caae6d485d4eb0c0a6eac8704e2b0215f795a944d791a41b6a39670cab8232a5fda9099afebca262ce4cc5fc5fd5f0d5975095655335cd1339c60cb18b185ed8b2c69cace918c58618f96046acca851cafb86c0a2605765415d8107b1866d8b99a33160f35fc12573655597043e4ac97518104b0e71be30d7f44c315e5373844cc9b8d0a4626e48c0ba3cbba7784cdad0a36857b0249815ed950cd9dd0c3684caae630235a685731dd5e5374d5310ac9314d413545c226348e12b2998ab89c8fe484d35cc1867591308214728ce10739ae44c4e4691c2bf83a4690eb27228ce12bc4cd3143c56498859ca3385236548d))))))
(br 144
(k 7 11 0x59d69019d60ceb2546d2d2c085a45cce744c57cd70c09aa39c3ac89b4a302b482bcd70b183b95e4b85992a75992368b485842f5a9324eb2147d008d1e58f2bcab9ce1633246fa3e15e2d22f617b5a4af51ce7073822cc315ea3ad26faceac8739130bbab6584eb2be0ef2bcb1a460ef59c32a75ac2b48408990e70d31cee68f21ce1ceb18b397344c2f4739d62e6695950e7564a11732ceb4a72075ae6739234cc55)
(br 66
(k 7 10 0x690eb56410f14657ace594ca9c21d6073abe75ab22ee39c66d230baa26382aca6e1d645831c1eca34dc4694e709420ac83c8a12bce744c2044c8739421735648d3ac28c48c7388113456c615370491162046d2841d68991a70b4a0bd8ac9a673a262fe6ac5653f15e75844c705594dc316ce97918b6d56738569)
(br 54
(k 8 11 0x5d4691e41461c4bd0652044d428462d7d3acb18d2de856c6fa1e39c2341a4a13ac48c59ce758c1895f4690d29422ea34a1e89b520784a15e57517339c5d4c18c195e58c73851d7743d5b18b2ca38a352ba9420af51c87863857b1691afa316316daad2b38ba825d7d17d1023c88d1132ea50b160a15d5774dce102bd8f2ae73857d732468f8ce8e795f5f4316b48cd85f98639c30ccd8124c32fc58c5ecaf39ca15f5b5037ecf99b72523615670d2aee66c614285757ac36ace9a51a5615bf050b6a6157d4dd59)
(k 8 11 0x2dd5f11ad487d0c7186b1843cad08d0b99ce9a8d21be3822bce713726ade8fa8982cc5598e2bc24643ca316510f5dcaf2544cc44cbb9462ce5789b8af37ca113704daee638c589baee5186f9022e8bb853a4617d16ec59774dc5dcc71f44dc44ca705dd373a44fc3ccc2a4643d672bc2ee44d3728c8d38417b284e70e735c2ee39ca13840bb39c991f426e708708bf5dc2bce71344dc6784dcc33bc0af66d3706f30ab39ce18559c27e5197d4dce123559))))))))
(br 106
(br 157
(br 78
(br 170
(k 7 10 0x244de8799c208560d5759c08d6f5350e13cd6b1bd19d35c54cbd0f11821d259ca9b7ac7874995063dd16f55713543d875b417744d932ae6ac3b863c74b26a9af20ee26a4682444a9822ee7046bb0aca8748e08459ce3cc6da46b68c29c2c4815e35bd607d2bc709660e11e4211831b6316b39ae0bf0e7234912f561)
(br 120
(k 7 13 0xd585b88b05f936e2aa616e07134445b1e2a69a8688bb986c184d86ec9122c6f4d29951f4e90c32a665559199346186bb8c390f38a3562b246b4ade85baf689ada1a21571a222d8718f26acd97e1476546558708b0fad29d218f61cca84d83989f5dda544d5b074b1215967445844cacaa661b020fa11617b44c79b8ac08ab953565794dc2343c2ceaf260434461aee15e7983b8ccb463561dcf371417b3ccbbb361223cd8765567)
(k 8 14 0xaf1d22263a5a92b230644caca6a6541223cd8905fa46caace09115e5f8578579d287ac23562be48c2ae675236556719506db02ce8d59595e5372840db1b55310f10f245e916d0abaf29bab2161604b6857d8110f0ab1dce10585791a439e58579675a71b44dcf97142daaf9371771535850f6140bba1e0ee91b0aad94216d6a4352b6ab21223a58909992244c584e92b2c291ae68ac81e6585811b5c506d8e9155850ac9a92f23c89bb020af12c5182433a5e47930209b12c5115905b479755a903e8f22dab09a96741dd811b5e13246ac244ab8b585e8e95dcc48d18e084f976bbb320b5c06469952450f1950c4979244bf1b691ab62461ce1b691b5615f246d599514437cd586f8ee654c90804caa26d484595f0e11de91ab246ada07491a488bb8e49b691ac2356384ca824474aee1d236c70af6b08488899c2bc855c284775e5594dda5)))
(br 96
(k 8 13 0xaa8b6ad24289509992622c4a9ae10a2541424f91637c9b1332e415e7787793725c23c9f8ef2ac69c9a9650c382b96ecf8584b72dabd859856d872655769436c4aaaa1772c22f82dda52ca3cad27385584d9692bcf11f424426c22c1c49f244bf0d2b3a59d591572d2157565371571e2b3aca1225847c89aab21361ce9aa2616612618cdf1330e72448b2fcaf0e71591721c83e9590e72e5572548d0558fa06f9ce4f92217e16905cb4a5a59f36c2441be4daaeaca6e59d6503ccb0a4616d48c9bab23c85645ed3539d1301e649922b48b68594399266f8b689122c8d2fcaf06887d60c1f422cb955c27c912546d)
(br 120
(k 8 13 0xbf02da9f93e5f8b714c3e8569a222617ebb85f9e60f244c1265e97e508b48bf26c02297e5e87491a26a3a45b55961c6705faaa17eb6a364f98608d1e409f2444d8a69f86b89134413e48856427d87244e71ae3e82c60ee3c8ac91357c9b23c3a48993e619761375641865f8a99375653515904d46d30cbf26c9707995a12226aac84dc913a48991a09312abb9a219d48c4f80e2deada468cf0ac93548c3a49f1a20d23fb3e22607732abb9d28789a8b39718b43446a4acb0eec856479046ada749136f57b1775a47d2bc5b41f4664b891ade8bc97176416d564911662ac6d011a5b9227482dab4abe898b38c309f08d2844aa260bf1813a49f2445968c5acac8598b495eb39e615e2da664c49220d2244bf06795315e4cd6d56535048c5b5b454d7908d2c62262fd5b67c54d330b6ab22b56926c8b)
(k 8 12 0x2262b222cbf28426eac8aca262ca6d9720db1352fda727e568234778f308d1de59d591e41a43e8971424a889834e4692674a1e0791d244c7b0565691f49b15916159c8b39c22c619132b29b83cc7515521e4985dc799861e63a84d9650bd0bd5dcef1e649ad21be06d24c9993616d5846b53513539c8b03689714c339864697e578b287917e0acb4a2352309f8d15a4bf3cc27c1e4450aa93e07956427cdb5b42aa0a23c8ee0b24684a8565a51e5692dc7d1592645b41dc36d695e467c2fd5718157d371a558c8b39cbb))))
(br 159
(k 8 12 0x4f8e7245870bf91a9b8b38738bf5b5691690db2ce738316b49a6136aba6e16d5a42dc5a56739c2bc4cc9b0e70e927d8b4dc91036caf9ce1b69b89b8b28398d8acad29cecf873a1e48ac65c86f90f16509f2ca579ce0689e6b4822c6d93e594e73041421855b4ac91a7390f03989f39c87b4a1b630ede86d93e3cc6f9924e868c79ace0ac9164f83494203886922cb708b2a64981c4489164f93a5f859d812b215e3983e93e1162b268aca4a9e26b823456426c955a48784da6e5781bc9130a2840ab5b4e91875643a417c5bab29b85b4ab43c7913709107396e3c9d221e1d256537255a5274e1)
(br 155
(br 172
(br 109
(k 5 6 0x54c2d248aca1424f8c303e9be17613e6f92205b9ce2ac7d304b9)
(k 8 14 0x2bd770af5cc738cb890969714699820e15cc908c727457c5784d9352ee57cc30619e215f3c4913a47984c88b0bfb2622630d734d4382c3860b2a30ece985695bb2ec13a13abc9860508de579ce17513a3d869c4fb862fc9109f186ab9be1867985782bc790792849d38439c38418edf8be284284bd1d24e899836b8a609560f130c2be618e91cedf864813e61b3a78878abe1ce30a67495074aee39caf695932ec27427c67d653c43046f97203eb4a7382e673aca48dcf0e726c0da9e2cfae69a95e45b3615e39c2bc1e65c8af714699820d12bc619212664e8af89aaa62460f148c6f16f68c2a65fcf14d427cf330c2deb289a8f33046f97216509993ec78cd96369ce70b793539c4d4ef48caf22c2bc618789d20be26610a11a3c53522caf39c2e4f32ec32423c7908f1ac122b297e13e594df16513e7985947384693e6f97216308b2cab79ce57828423491274e126d8b))
(k 8 14 0x27c1e4608f15ec33ebf87391a3564f92226a3362f5770b8b3616ebb8304e763d7b02febc9695ed8f0f10c127c356d0a6a3565a57b5dc916f41e2705770db04e9d20fa78878ae25a58f5ed950608d31b60242559cec9b5604e956738db66c476f43822f4ab0af136cd8c31b64fa8e0c124c2e4c09b60932f6738b289f1975ecdb63d570bbb020c760565091342382cbb7a0df6f48d1a12f63425ec9132aaa82ee739820de6fad20bf16e4585ec9117b0bf6ad8102a9423059526cf154c6f42dd7b17b049aaa6d84996ea986da8e09137a6546f5c75ec604918ca9751b63a57b51c62cf38b297b65ca3aa6618c08af1a52446084d88d192a9972b1856c3d95e18e898aa8a10bf9531ecab8f234a0de4682dd1718b1bd553a4186a386848d734156a3b4a2ea244388f4b0a15311a6ac9b0c32ada10790bd2457955513274e1))
(br 163
(br 120
(k 8 11 0x34266cb4ace2d20d65a57b06f0e95dd9b5b466c08d95ebbb36b38468d09a71bc3aa37b465dc5ec2bc9f2aa57ce95b466c1ad6904eb46af866caface1e63584f95f3a56d564c309508b12a30ca108d0af8b225457d21274b70564911e424495095155275212bcd7056c476f42fe34cab1cc15e22c2be8d9226193e0af30c274488fa22ccb022c9f1a6558618d356c11a578a991615a2bc4f922658de032d6d2dd0f08b0ab32c7f02348b0cb2456d27c1565adbd05b89f24457cb4916658ded1832cb713e0658fecd827c43ccb66c2f4bcaaab683986189127c66c1fd0f32da5274608d35dd13)
(br 96
(k 7 10 0x35cac8b394207911ab681de36d6d564b90db1ce3ccd769444c2aeb691a0e744c35c89adad2abe2ee2bc3c2bf87395eb6836d6d0af3cc36c5b55b39cd70ac8deb460fa5657739d135a409356c4da461b6b6865422d6d0c797f4d45fd776f4e744d55)
(k 8 12 0x3a473ac630c15523ce909b0e673a2602e56959d5937c1cebb8136c184fb3673a2658c2eeb4ab2578cc85c9ce11326c44c47ab62b2bd835c9b11623d551631555b416326d83254908bd96923e0ef1f4468bd8d6b6ab291874869c8d08b254749c28795e1b63a448c2345e972b182be342b4ace12eb69722d257ab217a1cc1cce944cd32440795b57b1de12a7981671e56d3bcc30b19422b63ccb19596941f209b39caf1e56d35c1a51e4b3ab205b96169479254e101e4649b6b682ac469d216130c59cadaee4a9c232a5e45b48d0a111a2a6235777343845b59511ad2a26878565670d28f230a6948d05fd591e45fcdb30c234738c935d6d05589f66c10f78448ada46a26af86f82dc7d2b673809160dcd25439ce938460cbb842b3236c664d09d2b682f43985e93e4886856d3a413e65861956045b0ad88a10b7244e7385135549d)))
(br 153
(k 8 14 0x3049f12117e384b085fada918674ba8f930c3047c8e735c70ae60af59c39ce90cbb320d6896cc92a2c211acc8244e73a5bd2741e239d7b0e74d460cc7878afe2358b0e7063d8b3c57f0c798939c8d24439c5ecf102dd6963c5a56b039cb763cb5af616f39ccca6a48b7a1c103d956bf9791750bfb1ebc82d655afeccb7a4e9c21e20b75ecc107096e17b73ce72d61c2cc93acaa2618e0c76b45fdbd63c63d6904f86927437c4d4e72442f26243493a37a5a460c9a9de13a6f9226197e13a122619d206f56b6649d0b5b32558df0ab3a42d2488c7935304e70b706f13631d8f0c15acf144d6d5545a407912e1d25648b3c4246336788c4999554bf2756d30c39abb864969584aa80d693a789161e63c49b2fd6d35c5645549d38553)
(k 8 12 0x5f9131235b47088f891b3e5ec122908488df17ede84886788d2fd6d35c3a4e116d0910a15ece744d5b05f9751c2bb86dada2fe1e2b7ab22e6155244c31551922421f4f135d1f05dcb793a788db02756d22cd71c2878d495918e1ce43c639220b92b213e489ce608091675a12745fc5ec39c70b1f0082f5b10f619d2456f68430470835cdf1ce48b32de85ecc11c30f65e41be3850f6649d5b55544d5306f8a147c5cc2b24686d8e92b2488458f10c95d46d9592756d30c21e3241f4f147c05d8fa7382555b3c57706d8bf2756d48cd715538557))))))
(br 154
(br 120
(br 107
(br 144
(k 6 9 0x4a99e28430c751531472a6ca8999572a6b685648b13a5b8488caaaa1892443eada618ac89133c810ce96d5d4c9)
(k 8 12 0x2742742724e9865d89d95e2e62ae0d23a233c648fabbab622e5ac1925aaae988c082dd953024c4f31310e22dcc960c57c45c45ae630e66ccb9734c55925456c56c1d4be8fa08d1f4b53cc21e3884e469274c307132404699e3e84e986ab827523266a98b6a76ac822c9f1172dc1f450854c8b1c4cf09f1472dc1c4c31d448c1164e87d27c45cb703e88b17f27c9d30c6909d3257528c28c34828c458e24f8a98b292612a31c518b527cf302d53f2042fe408b605a9169fb1e73840845ab24c4cf08102d94228c1165bb1e1a82058f4e40c304a349420b7186349223889a09116a9f8bf8a324c27e54dbb13f0b554d8f39c4e4389862b215922c8133c648da02f93b1c47393e04593e3896e336133174609ce27617f22ce727c1bc22ce70b5916625172dc045afe998e604a4f93930c6904989f3cc272338ac899ada2e9ce09996e19d39099afe16d33299aa638986408c9274bf))
(br 117
(k 8 12 0xaa937051d2102356d2aaa3946619960ceb2a3e89fa621532b64c4933045ec6908d069d8b4dde51260609162a61cca74dc955644ec16a22c8105b45d2043493aca86248118232eac82755b5d5532fc56408ea9ada2a639a5b58927248a427385793f05189761c9f84b8c30fa17326e3e89bab2159164082ce8fa2d5bd13f2769891a579d207361c9f8518be898ada0b564cd89464695e3884c49516a3b24c4bd0c316a4e8ad9530973a4604ad9312547d5d4c9)
(k 8 15 0x24417f2e673b361a61765dc5bd951935fce762d3704e8ecae6ba815e748abaea738c59a69b866491069b523483125dd232aaad837e2f9553a547090b1217748c87aeaa9b7a30e2a6122c48aba721bd30eceab22fc61c4cc8b3a4e70518f217e5648b33c698da0cdaf62ea91aae3125646bd750cf43d530bd8d33a5476856d30c17f2e69f8336bf8bfb164daaeba86089f861aaeba9a617530c5655333c5ac61c61cc58be4d84d97347ca982ee5d85cc8b62ce7022d8b564af0b79531772ed8b175342bd9869b811a2ed8b39c1dc5cc316459222d48d2bc306598c90a9afe17f39d8b66c9b4fce94c41764d818646af60ad99d30c8d28c30cb52bc5f42284d84695e6481ac61dbb5b46543baaa59848837acfab633ebb8cfaf657a6e33e1550c16b49d6542f656c99b5aa997e0abae29b8af9bb187654a9adaac9ce0bd2442d63058715f0518af6fd875b55933d3b)))
(br 90
(br 112
(br 116
(k 8 15 0x9f8ab82b6898f2a386f88b0b92bd3b1570bfb82a9856da74ec0398fa4f8ab26c6fcc596e9fb0e2ae2da62d3f5cce70df2ae1cd2c2d09791cd2c25e5870c5b9a5e5990b718b0df4ec9318b2ac7d0ab9262e84a84ed7924c6d1e41d6c5a7e27615ac58276499b15e46d2bd3717f2ea5cc09db32c59c10850dabc8f24fd3719909fb262aef0b421f209f186d48da3523c23e5991360d027cdf18ef090ab6abe0720e7664c912a07f27c478e2244254186cc889b623889122c18628e4dd7f2bc25425449afe2ee08f114c31dc6f0911a12557304987b37c619463c838813728ed5953685d50c72147917555)
(br 137
(k 8 13 0x26e57c6b97318f2be35cb9a32a98479b1055439664d890a3621551bcb9b3217939c2eea9aaad0a720ab30c1ce1359921428e378cc90ad882cd993429c830261a8e051735535d47d03d979179382f6b321c4284b695517921e2b62eea9aaad0a7228e39aa9aea2e89c89cb0e0c316d39d470bcb62336465a954d751b47909f26e332aa8be875481555b10b68738ba5f5475d45b454dc11be28e54cc32b42da9d83684086d284e713b2a6aaa724e8a38a395b2e628ee08965fc17c5b8211bb2f2275c10ccaeab9aa62be0bf89accaaa1bf316aab6221e57ca9aea2762be1ac51aa65686850f4e4c3064cad896a38af8bc90a4e44657554ceb1812fe153555b108caa6ba856c555536853935c8b)
(k 8 15 0xf2275a9181584d083e2c0ac218b56c28ec0ac2d48da0510baf08175e155d311232aa604654d6ac209d17748d61161272aab420d8afa38ac0ac23685d5990eb6c53160c4fc51c7355343c39aa98618618cf5ec5dd5b55d2315717d5847857918b735370bf8a7332a98b098b11715ae296509d5dd574641b43ad0f075b161f25cd8146462c1f42aa3891e6180ae3d90a24c2e8618fa18610f4ec931dc5988c8da6f8f216d2c22ac30ceb43c918332c5981175190755a15849caaa4e8bf8a393b43c4ed2309f1991c49c9611992c24e49d554af60ca3)))
(br 152
(k 7 13 0x316ab826cc588f55c9f93b18b2e64fd752fc5dc9d8609551556c55344ce70186b5a7615530c73aa6899be2a65d45d49504097e2a6899ce2ea619d62ae54c5c4cb8ccada9d8cbafa2ea66415e73bde1ce325530c30b339c092d4992abae60e3b16f7808b66d8b39d570a334e62d3b0b9b3213f5cda154d37045986332a98be99934208454c66c55d952e2bd8618e762c6f05799251a6e3326843426655766d3b554e9)
(br 72
(k 7 11 0x44da107711a274d70579531530e450a2667813a276469ae5f9e60d70d395a1d4624b091a27ecfa765f8698ad27215a1d446bb6272304d7153272b9a2673854c2667391a5f84089c8609ae5cc8d44ceb0c313b2b406f6f4c311304915f69c5b53f4ece7234e9)
(br 92
(k 7 11 0xf30409ce302649d61d6c18ba82c25d581324eb04faea13a619be5189c8df0c31ce6ba4208b0f27548d0c93ac2f25b5871ad57c2c2d38a30d0b4e28c7d4dd3b3a426434d391d233c7c8142a9b8205d73454c9d87635206d4e460aa6e089d9aebc86093b0579261ae4784992ec3ab60ab54d7339d13)
(k 8 15 0x1b4429d217e3a4af01e4f93a41d46083990227626c210ad073174608c58af205c109cab654d7339d1303aa4589704593e25c6d0bf2748139c13b27481146799ae036a8e54c5f84e9827385d46d1d2649d627208d1e4e08a337c2be4683699274806490ab6b0e0c921461abe11632a57a6e74a761757c45d56502a64596e15362cab1262e8d891a3c8578cf08b0840ea2348b2b6e081b4ab5ccc1040ab61bc0f228d3b0468f23055333c09d95e37902619be2be02eb326856d08d304e73a5130908ad87c56d48416554d7527289902226609ce13a324df35c0ab54c468c58930aa96d30224a26739821952ca739830595535d49ca264084e8124c093a085302a985cc42bb2caa7eba85ccaf3a4c93ac7d)))))
(br 78
(br 190
(k 8 14 0x75ab6b0a8e0adb52362685613845ec584e13ad570d71de1470c3584c93ac2722e855c9db363d88c8c927c5d41b4d0ac24e4c3385830585773ca0c92ee61b16119284649ae19275aae17315762ce12620c355ca39d610f30c758df4ed8328c1ce9d87593b60455cd488b9824e4c08739d60af37c32acf9ce9d8d217b6c49da625f8a384e426edeb62aa957137604e10e082ecc5b2aaaa6e33639cc0a8e75866d7b4c43842725c8878df28cd698615a4e43256139c254c084a972c4a766d8384264ca89c9c299832a7398232a31670b629baaa1ae0690f2d890f2661b656dd91bd0b96a4c08da07f2665c9427386a43b38212e5e8a70a62b67046c5791b45d49c9427086d8bc9d90c11b4e73ad471391b61992aa9c9c21c13040a15dd794e4e74ed13)
(br 170
(br 137
(k 8 15 0xbf16e13287aa61317044c89c84891a264c337c024b62ce8850fa1532669c8d217f1aed887d1b134234b7e33217b215b162d9506659d272df8ceb16b686647317318b0656d0732da46862d952da349822843424f8469824e49139c4ec5e8a994e1bd664cea320ce8a28782feccb7a8c8d89390d27386745112e1bd6751914dbf04f885664244744175bd6659d1a11532ad390950bf8de28c790389316acdeb5ad8b16332214092d69bd0d6879125a16744eca98cc9776f539284e1)
(k 8 14 0x4c421e658cc9927582763ad0f24427687932324df1991a109f6648502eb7a1220f607b144490ba3cb42ce810f6f577685390878ab685613843bc75871498b3207967466dc509d9770bace9616b5a13849509d89d8eb1a59506f8eb30c1d64ecc139c910609ae1826859d1236256d05ed536c53109d85ed3b1d634b2a11739c9d8739d648837d3913316e3364cce71be6b8eb5b427cd085eccda6ed8a62cf8988ad8b72626b8ef1d60518934ec911395b4649bec197e13939c37a3247d0bd2442724085e922b69ae0b09923e8584e7244eb4842dc47d9309533287865537199048c9bb56d086189f17f306a9b7a26848d5b17f17b76c51a6e2c26c5536b4e162c2fe272cc9c21d62442ace122c1cecb8c31d61562a6919c25bada1d638416d685bd8045ecb592a2f26487096b1470c633a3e86f587724385ad5b5994ec3dacc87589f132608d69a1099655b14c4db))
(br 140
(br 172
(k 7 10 0x1ce192758c11c90f21e16fd7f6a41e4488c116f23ea9837dd112215739cc15fc1be38448be21c231630eb997772439cc1705376743ac1a9bd1825d447ca98385d30cdbe2cbafe1ce37c264649d61872ee64c6d37a70a6eceb0204fce71be3cb523026a4192175d16746d09930579)
(k 8 12 0x29cbd8ab9921a91572eecc82f8b90bac08a2352369c2177664c08d8999302302649d6c1830d57316316a98619c330e2c2805575dc1793027086928424c3d9926b843d533ac584b986754717533b009ad5dc32c61b161920a138577173192c09ae186316a98604e14fceb60ca30bf81cecd96b5fd3f0e754d8101fcc954c34861862d5339c913acbf16b1d62f2186568de87b1370f95cd990d711630d7f6742fec08ad9bb6a4bc9dd0bbabf00aea7085d42459d80414eba92a0911d643d8b142cc8245b121e5ed7f39c048afede85e55b27ce717730238a6f4c0856b52036ba2214790a13022eb3abf95b0855e4e151d13))
(br 100
(k 8 13 0x36c1ce9faea1953ac5dcca9c22ae2ae205754c426242862d88585772765642b26b45644ecdb6a5c95b41b46c5315e46f44dd590d4aae98aea3c826e75aee0ef6a56d0cea6eaca421d613e6f4e71312842aeb98bd8e12769bac20733ac0f6758a226e989320da1be9895ac085e41bc850eb265730ba9c2146758bb8ba848dd1674491811c2568da2ea1232e6caaee565d91771ae3ac3847590a265bd0acb2a6046c4d4aea98aae2c21b6b695f17517706d5eceb4dd4716d26248c584919460fa1e457c379ce0992c2e493e6d9594ede1)
(k 7 11 0x66c4e4cea768785fc36b364ed5f2e62e68f89d839d775cc39c5d4e10db4ed2356c244276898bbb3215f28e89975604e1113070b3a9d8d0ab2bc8538df0538ba5e844cc11a4674e1705370b986f8db70c63aea30448ccb8246ba9b6186798e15cd570879b637c60a769887c82767c9ae37d0f03ad77262ab891a760c324657cd715b2c273b5a5f845c22c7b39c39ceb4842bea3856cdf06d2b673a76898655395648d)))))
(br 96
(br 70
(k 8 13 0x12a06b1d61d6cf8ea31e09f554716b44c4d32fc749e607d2320518e23497e1464cd1335cf905992212226ecf95e2ae245310bba660b6b3232922045b3248a6208b27c2458f35c1332cd3b0b7b4e5953f04595e11655b3e7597e17b5549994748456c8b93315b2bcaf83ac4595e1164f8420d22b6478b903e8b96f49c876e081164f8b62a656d8f35c5ec555531534e57344c5cc6f4bd9393aa2762766f87591642ada2a64c40d2d099915707d144248bb8bbb365fc91675370d09391a56d7342e65fdd10eb55ccaa32ac9ce022dad4ec912421be89855d8b2f64ec778df564cf)
(br 86
(k 5 7 0xad873a32a387396d0e7465530750d21be2ae739425f53104895f39c9b837c73a6250839d315f53b)
(br 54
(k 8 11 0xe7784a10e71ae3ad191790eb4640eb46581254410850d70f326ca14c42acb90931a613b2cc4648b0eb2da2441e4554eb4c4930b92ace70559ce11e28c4649f22c4ec284d708c946758de0732e449848813756491284b927cdf36c7506994217e3a5550af113554be8899420915545093e08516d4e5132ace70a315609f2443eaaa0f21f57d18115516c9b85ec23c915e42b248a6e7381369ba624ec5651337ca136c690db0af076302b99ce14215eaaa761161725087d35cf9)
(k 8 13 0x748b6854d8b564bd832aaa8a16644aa667387388b0df2643a44cce7214690e09b61571466da761e626e55c519b6989362ae5e4232739162663062b2ab8d324c6926230208b63c232acaf2798df264262508509ce4a9ae15946425422c9906f155264ab095464db09314e46424c0825396e4a9ce75834c0e69f8cf39c930559ce4b89d898b5a0995cc36c9992139c0224c89704c8b63a88f8e691b9a508264950951312847704f9b61424983cc739424a8ea12e19e498f2be875829d53075625130df0a75cc0f2265cd4dd59464b90b29b62ac44c44c5d05d594349ce1b625c36d230b70f2276748559b61394ccbda2673afa12e153047a267c9b6558147124753ac17424434a725ed130ab36ce755439c578bd8bd9ce37d130e735c02b96e27e55aa66d85389304fca72dc9518122636c7539ceb4647d))))
(br 72
(br 170
(br 94
(k 5 7 0x21444d3934c19e89846a42578c19de10f60c5ed8715e0e74e465916758c19530a128ce1)
(k 8 14 0x7087095e2dca98759790e9132cc8898e10bf15339ceb684665315cc132cc85b87719ed093135c13b1c2eb9861860cf1b6878bf2659906186193b2624c9be23248c21ed0b0e1be126618288f6cc9c23c870870a4611e5f834942226226bf8878bf5b5bd0a14c48b02fcdf30c34845c87b06284e12bca30e1057890b2a6c41e4388810db1131e499665bd262878214408996f519030d9d38428c898384a336c3ac51986338af25c1536853910a10a3429c86bac2908b09b6738fa13b2ee1d2ca8899956c416d37c7597e07328c699d2cc87586b8459370e6519be14634ce96843ac74a6261844ca31de67890913100a261372bd3b3a42425796f0af226214c48e95b5a10e94c4226d093132eb989c8bf35ce723401e4df60d3b2ee7446d8cf08991a1d30082728991ae8b62ce86184293936c4e46909c84090a1a639c696d56d5e428c6b833c35ce74e51309db0e34cdb0619d248c276c38af4e56d6246d))
(br 140
(k 7 13 0xcc9790d68bd60444c75af24c860d8158428c8995a1732ca268c093222656814ca9a26f6827e3adad605610758d3264b084c8af2c23e88995b168a22263cc75830c2b2618a393f5fcad872186ab9be1b62caad9d64c844da90256642eeccb9216f2eece97f564850c08f208d3acbf0269c22f49b8759be6dac2de836ceb01e4a30c09466d9c21e636ceb5840416c5790a3a262ee15eb98bf8d315efcab2ce90a0e4b026d9132b46d)
(br 230
(k 8 13 0x5e4bf9862622fe6f9b61610e95e46d384179594df06faa66d86d8cf57cbf0e92260c35cc4ca621d23682e66d8cf4c40ee3186909a6195a6985180dac38c38d213155c9928cc30ab932678518d33bc0ea1a4a30164c328c06fb06b094626b7a2c21a4578da70a1e1596843a85649b25c15955d3b2cc0f64b8b334c5fc5c8cf2bc2cc7d057af21a7204470af384226bc8268753aa2fe348cf9b55e56d4e46d18b0bf2269c85f85cda944d650bf089b429c8d2569ce0ef2f456422c909373a475828d0f09d9462feaca6e6f9861be6787489b97e7989c8b69d60fb8da9cab213e62414c61cb98da9c8b295a8983c856d870c395b37c2bc671b42b2b9b429c8b996d0a24c44c4652b4bf15926211366c9b09b62c5b457a76749ce4683a2d0b121312f4369891c412367c89af2113384acae62fede8b98bfb12226bc8da9c848d3b17344c6644eca98bd5e5312b4a1)
(k 7 12 0x2da19627eb99a616d1ae116519be33d0f0ef48c3ac9885ecc4ada56cb0a762c2624a3a4226217b2bd3b3a466cad93b44c27657d6d2e6ac9ce0db0af05ea6e9da26d082269bb3a5e435ad0892c4826889b3a4281e53106da629f8ad8738db1e53b2b4a1))))
(br 144
(k 8 13 0x15515a3521be39d9d3424681ce3a59d342468fa2a609a3e8d68e0b7a6848d2e451c1ce3e84e474b425cb9a04d0e92356d5551306183255336d371de0898bae68e68c95d45b53939d591572b23521575b489b3a5c84e513047da95d5592840e905e55343d3944cb904d05eb5246ada1d62725c836d371de0baa6ede9ce3c88f942acb9a1465d46985d4df1a6a986f9ae0a35d426e57a8e758c383b20859d4dd75564c90b8b7a0e90810faceae217abcadaaa8da1371926f866d371be578564a1028e579ce5c43eb2a0811b56d5551302cc559651b418724d5304d8ab54c675d45542e5472bcc93ac85)
(br 66
(k 6 10 0x9d95e2265c85c8eb0e744c5b1610eb0e92e4336d4b7a0eb32eac8cf1b56d2cc1c22d94215e0db1a674856d8f1a673a2613275828c116a9a26bf8caaee18f6656d195173664f90758af0af1771e4a3135a138555)
(k 8 14 0xb91c22b22da898b9332468898b91613857d13b0fa0c3226d49992aab684cc7395e17412328c26b32509c27c8043d792e6e69ce5ca261ab5f4ad8a99732b62e6234b944da91771be1615f4b902f25cd0f44dcd2843e817344d0f7341ab4ed615f437c4ecaf1c51532ac8783d9531835dca128d55134e12b2d08b08ac8e8b3ab68ad94227619b5b50f7342ee1be9dac2be8186898fa1be6656d05d04ed7d6640c728d770a36644d284e1555bd08997256414743d131bd3aaac844ce71022e59d113172c4ada37a2e45d4e12760af0af51d0f44cac9421860c337c1a466c519726d81b65cada70a1e15e2a6c39731572e6ad8bc8cd95f30e31e67c8795e09b0ee2e4692eda95b4e70e70e71e420d5656d073a26c48d21d221e89972468b99750ad972c481c139d132e470af250b9a28e47c15e9d9235857d02fadea263e81ce2fc816256d5546d))))))))
(br 157
(br 176
(k 8 13 0x578ef07943c2546f57b32e5a8678c19c21822bc30460dd12345ddad3361836d42bdad63d7b0cf1ab3846b5a50d5969344254c1626291bc63c5a860d8f19565d0f19b2462fc3ac6da1ee986d9632fa38415e878ab80c67c624f3057a1e2d455b1ef58d61e618212d950f30e11e6d68f91af356c783cc790841243845ecc79de3c8c11bc8d0d59c2b4966ed87482dce962c3c2688c1046982c4afa15e09d234913843441e668b9221e1d65f9220f32bcc165ca3031ed798b5ddad0468f948c5ab1217e3e43e49b65cd7)
(br 66
(k 7 11 0x3b22ee182b8b3a3063063a4ce9995c42e25ddbb1710f35ddcf19d59da12341f2b483c83cb429883bc6f8cf1e47b0af8f238433c7c95365d990878b538415e5a9e63ab8a1461bedd8cc8dd99716d664385690ec2dc6db820f32bc4e946c98bd8798db0db7045a4bd8de3c8cc8d0b823d25eca365c0de15e51bc22443e59919930e5ec6ad775a4e1675ad0c7ada182b89990cf1b60887c9530e95dc3a460ae2cb87499958d95)
(br 96
(k 6 11 0x1466786d9360ab33d7704a99e0a122c9f19f2ae16635caf0b3863c58d67625ad0b32c63a8de12a6897e06f27d37234f3)
(br 116
(k 7 11 0x2344f82fc789020b728c8d08d5f411a3c8c4afa37827c810a32349b09112a1222559503b902be82e23c97e26ead91abb9860f2244c48beb323325e4245891bc11a519360f2244d697d3122fabcaee708cc86246912a0d254c618cf9971955f49f204f109f06f27430c2f63c8de4697e0c9971234792d4f3)
(k 8 14 0x65cf10db19e23411d0f1e43563cae230e07b6ac285871e5690e10df0791bc7c8b69c2e78b888d16d6b4f366437c5a4cc9c224665c7087c8f09c2b68d6b321be3e57173c2746f95f2b63e40a3785ad2d270aee2482d55b1b63e458c5f446b3270816a378684a15f4df17d3bc7c8d682bd5b1de0de6f91a332be8f9385cf0235a165cbe85797e2462d55b1f22031ab28c7cbc215eb49c2bb8b18186508d213a4082bcb51d5ad0b519f34a0ded6942059caf48c7b0f9664b49c24685796306b9027c96965418b0e63794211a4082d5993857d3cc36c50818d993843bc22cf11f211a28c7780df19e1ed7d2845f4cf98335a46b423e599385cf06339e11b6b6010e11ed7717589)))))
(br 155
(br 190
(k 7 12 0x2b666d991820d6b08af8ba8db17763c0db305b16557b1611de57c30430563626291bc0f63e4e117765c6c55f0205d9182d88cfac2ca85849b1772accb8665630e4b62c5abebf817e316adaeebd8e78de30458d990bdaee58d61235db0665d90e48e173d776241d6798799b660b821775846ac53b122c22847483b250b1224b920693841a4249a2d884c4c4942cc87c83a5773cc4c4db304a3)
(br 202
(k 7 11 0x1890bd8e96c4c4b5a1b1312bf8d8ad2dd865cf30f3186a3862461a8e392116d6aa65b8a98349532ac1ec30469284db3ac384608b8836d8f5ec304458bdb1e4dbf60af1be31e70afe5bdcf0b70ab09d284db31d13091afe30e39ebfb12b18c59631631824a8af0c58619d240870922f485786ec4a8af70cad9863cd470d31de1616f4b18af3852317b1d239ece8384cbb3ab4816acb9cf3cc1de579c2d896163d77)
(br 70
(k 7 10 0x5dc3ccb0b3a182cc8cc8cc9d215eb0bd23321d2585e90748f26c5711636246f07093618954cc792362c988c49611821d1675db0c13a57728c55c749611e91132422ee60ae2ce85bd8f1315c59904d83cd8f246c5860aee518608b1a46e0b130686985dcc33bc5dc2bcef15b30ce10b09d62ee584799de17b73c5dde93a4b7079aeea38585770d5aeeb48798274b315e708de1773cc3324e8af384a363dad)
(k 8 13 0x1792e2bd85ed71332142c4b3e39e1e67587c95f31270b161535c454c54dcf665311711cf18ec4873d7917b5c5bd1cf0c49e67584f9792d257cc49c2c58c7860ae298867577060a622ea585770bb982ceae231e2eed58b8b3e2e25dda55e41c2c59772c61be186bb963091385cf0244e11363cd8b4cd8983475051d972ac3bc6245a57731c2d4508810599d631cab63ce10b489993a348748638ef2143164cdbd2624e8f21c1384812dc31c62428cf362c988ba95f312b19b613107d1a2bb9e61531022c6349e63e4b70af8f4aeebd8408e651c919860d218f31d13262312b19b60a83c8f10f16241e440b6215e0b51ec539712f2ba83b2788af1c2bb8918db58d891241c23c84d87893e408ba3360b71de48ce15ec326a986f58d611611771775a45ed530ec38458cdb70415627daf0e129c488de28c851d5ad))))
(br 153
(k 8 12 0x136034956639d21563124685083493a17e17ec4982ca80ea608be9424f81debe9713047491a988a983447b0e91a4ab0ca90210a6093e31215eb482d98246ada798989f239e1423bc7987593ac483ac490790eb1257d5d45e4254af08115eca85ac8b15e469d232a1bd2748d584c30c79662c25a8a107f2ac3cc38ab4855b62428e90b58a362d610ef13e07b2cc32c811563fb56458c496117d32ad593102ac6965474874af20378d20559e6378f22458b585bd274102234f90b3afa5e479042afe23430c4f88d76c11ac7946d8879816a2adc53cc852c2b48b4a621891c5215695b4af0d69461ad5e4791311315f5b15d4e1)
(br 163
(br 182
(k 8 14 0x1992d21de332708cca1e169384ab12479c376e79d55c45c4ccba2608755713a419f664e10cc9c2ce8609cd75589033ca9b1e2a6c1b9e1be3e5710cf085136a9af21e67882ade70bc9892ad7f3046ac6084d8f238569054c9b069902b48ba2a6244385692141e6559823ab8a1bb5ecaf99b19b2d45ed0f0bd9e63bd2305a90f664675691e217b674c495b3445d42344eb1234c321d20baaee77bb635c788f21c76ac6fc91b32199166bfae21d25d478d7f5e5cb0ccb3a62454c5e57b1fc43c5597f17b54c674cc8304cb6248d27466432d896ad976b430410a488579825c4785696743c2bb85a8e1664b89d23a206fb56f0ad20cb65cc162595)
(br 187
(k 8 14 0x68956798cb8ba848ac23c986171304306eaac2182182d8b3a62434c46d7f06bbaa284ce863c795840f2ce9d257bf213a14e3a4af384744d28908de9821d1304b0b4ab88d2834c7f65da10c11cd65d898348d09189f35c2743b6b08e970c27457891b123a55b0f12deba98605d3c456cef1be6781de46a462ac28432e6b8f25a82f63f9566886998679b5a0eb06958474b861be3a55b0778f15ec30434cef1bead99e055b62de8950d8ab6579c20b548c0c3384af2ac2d4619a679b2a3c23a456cef0789d23059706f9976841decbbc232e60ac23361d2adaf21821c21c2cd8cdab6e78384e90cf3057b6c41be3cca11e23c26844a9820e96c4e16257d)
(k 7 11 0x8d0e1285890429973125a8599532ac8b0509564e8458ab30429c63cbc845996708538eb08d385a52be0e128c385192be0c19c2694cf87097d655db043cc3384a37ec9b016ac4986748558ba8a326c6546f0baab66783e84e94e1bc4597532ce173d13)))
(k 6 10 0xef31e3166f81de468e11221be40b5ad88142518eb6643ac1d6e28df5c437d696b40df6b5692e23a87991a60830c2eb5a234e9))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 279 (0x10000b00000000040040000000000000000000, 0x4006c401444400004004400000000000000000000) :=
  (br 158
(br 112
(br 156
(br 170
(k 7 11 0x2ae56c35d8f1435f42f450d756cc1616e48115d28595063567684234a998d61425455cb38abb7259868479284c30284816b46855d15b614d704d91a19b26d530b38a1102d08a9b0a6b8508c293607122c4d8326197ac580bf97d655b925461cbd76432a50895031e57dad48d832eaae8c38c19cd0cfb06d2aba5eb421e77a42b65ebb215325e5eb621ad2f5c104b8c36c5b961563)
(k 8 14 0x56c24662d7d06bb72b6abe1ad58c57c91adae089b8beac216635d6d2045842f618626ed6b16afafa4a868cc3ac60c48b11ae0e261b16afafa0be1ae24856d230618e2af8dab682f6598d71247485f445d6d57dad584bd0888d09421d5ad06b89a2c630d1123412450830c711423684d8c706396158d7b684bd57454caf8c48ad8af92f26cc70b1abe61b462fa76415f694d4b3e635f5342c38409532be1b957da30c6aa657d878440c5b12685f51d46a45b5891372c6d097aaeaea1616b424663856cb0b5a6981a628a6e2c65f4b08b0b5a919724a8b191117f17b18e30ca14dc186186b1a222a658ca148d5d654336b1826c59cbab72a98b1afa738ad8254c351c59cc68adb4a5f461cd31532b663b1e2ce0a126c56c6f35d7f063da558c57426c8dac6a3835da5372ad95e918c58c584da8eb185eca117562d5b0d79b1195336e0ac60c7122284bd6955d4dd85))
(br 174
(br 106
(k 8 14 0x1f50aa8192443cb420aa0743c80f63c91e2cc351550af9750517d45d54123c7495526c6046855f1bd5d426e48c491231e5f5111554b31c46545d4970d08ba248c58e91a10c780c4924448c7d5376041811bc6048726c246c098e15518b4d5a113707b48d812cc792842503cb4216331c20c342ea8f2184d707d581342554792cc3518b1be6040f618e1ee031244dd812440b1bc2ba8c9b5a16b555cd68479284450a38c5b42af847838966122122249429b82840af18e389662844913c2bc4d86b8923582bec59660d416d51caf684285811e523050b822d617562dcf12efc817a2760c8c22ce3c86a0748924d84b8c5ace598e2d8a8238204693638b623825e8a155585)
(br 99
(k 7 12 0x1411861355d40ab17c5bb623425fd6155418524c55b1ea0aa622616e4d96b0aaad61552bebd936ab85b5412aaada2e15363c17ab58ca95719505eb62c2aa6c7a828d8d0961091624504445534c42ce54d8f0bd9c3186b395ec082f5a530a1a1554b3a221932ce2ce504af63c654b687bb4ab7ac21412a609b504af63c2ced8ade342afaeab1a4617b31e0bd5d55344c336bd8bab122f656c4fb1e1423a55360454c5d55f58d37)
(br 107
(k 8 13 0x6f16e1476546a417a30b62c2a8227617ac2abe1852f432a234911ad1e5a1554e91bd1671ad62d55079b1e48cb7879ad64eda504d122284246b396d73c0922689507b0d63364645d12a3a49104912250936119244f36158915b1950fa0921e4a17942543c817449123232c081b4751e4a126c09283475123654f30c08ba181284494d57507907905ac35694915043421b457b1e32613639aad96ebfa460920643c84edad31216f2ced6baa2f49155561)
(br 97
(k 7 12 0x2ea38b025081ac5bc6fa620a32f48f1c40c28889509109f204351232320312aa91b5a13e09e3797a0e7b62d2a6a389660c811a478e20af8de9a92a13b4d44ecb3866d3b2ced091a16b2ceaa981444ba8695ad0454d5612cc1144d575284790b6b2a4d47d41e5a55840d323d23444b9)
(k 8 15 0x3887492213114e3a45f16e0c84d5532820e96148d1e448c1c5b10e924426ef0859aaa15e2cc6b5ec0f258ca10e92e55b0b0a468d85c874836972d88748b918444462c229856c4b08f2f485e1851a56c4710e92443125852318957c1ec36b620e9362ea8c25c824465cc5b622224d45eb7e09b54c2f54164c5f0478b31c475091b3e55c1c5b107110e254749224583215e06d1024693517c0f6598ea22227eba9423cb3617a44454ca0aea045504444c29752f62b96d6251905caea2be7484686c523505310c48b3172918afa7e11a8db160f32c2918cda8eb1ace05090efa8bd11765411766d3f18f057b86b3a464dc7b1cd13518b4dd3f1bea982ce47b3e2bc35a3c82f9721f55d4c49429b82298561ce7604d3)))))
(br 192
(br 171
(k 8 12 0x8b88bb123d8b103788f5bc21c3c9be618c6830d8d6c43425e8618b59668885eb12d2818e8b89f2a630d355d405d1e438ba20c31e5f5038adad08186d096d1c4bd18d524d546409a986d88316ba9862f669a2e368b399513e2926fb4208f18635c584b90d1aea50a6a13b30c95031eba8dad197ac880eb4d575684de8d28be94926a11723cbd5d46d17f1976cd6d61ce71952760c7ab6699ce2ea61ce08bd9535258906f9aa31c970369be26a5c84ec3a8da26a5c91e1355d42f4d52840ea478f317b17d5bd831354ecb330d37)
(k 8 11 0x32a2a662d6111156c31262d6116154c09b1165b9ae16d17a4d9aa312306cf9a6adb0e07b135136a99a61535d4d70a3966292154a394216b524a39be09754cd73551915b2c29b830a6aa3232a31ebe89db0e7385fd9506f61d2304ecd546434c6ba461495d46abc235825e9b8ada4663850c61c5d39c654bfa466b8d094913b2920e9654c3aa6c29aa4b817a4d88b09b54c0ee748ba8e9114b134c246588e735c16b464c88744d8b22346308af1158535547059a8e1854ec1aa5095ebf8738a9a4628e9bade28e18e2fa36a6e6f92f30d63))
(br 177
(k 8 14 0x6180d7064b726c610cdb465047907517d784184e4b2a0578d730d7d01ac1acab62408c88e49531841a128459abe25e142afbc215f25e4d8c2d18194710710e72bed18922f60710d1b1e0ebb20497646539a0ca1c46d26c616c41a157c644d0ad650416b6a55f185e11a5036892508c68c212f63c1d666df5342afb4618d2012faecb36b5b9214e3a41860d46f0beb364d832036a824d8920248ca1c5d90d71363696206f0642cc538924085f45b93609b1246f167036a82c795e4fc616c5fd2f412f7255f1191197256b0e90d718706826e71df51676e47135412e59c611232be5897ad8b0a141654f08282248c29426a99572549)
(k 8 14 0x13730eea9892b6c5854d8b0b5a6acf8ea9ae18567cd5161262fc8f215315b644156a9a321aa56d3762c98b622b605e9497845245fc9718517a525677256d18562d23054d852923a8509532926aa3214758430ac786f98f2deb6aa6a0a363224646449a9620de57c44cc704fad6654d7204346cf8d4abe0bd26dd515f2629a8be96d524610c89a12541f4599432629a8f21861843164d87163c322684192daaf862d7d0f2098b426e47518b5f4ca90212e5b4c5857c9b184bd75416b1668b8afa86b693113709f63c4dd6f62d3506cd7d32a8996d525c90491310645f4c5931049262ec8c22be40865426eca8c5afa40862c490c25ec1a0698e762d7d05984085228e38c0a16230c6b8ca5e8daea89886f46446d39c30d190be8d31b53762d356c557)))))
(br 106
(br 62
(k 8 13 0x2ba302e082bed48e2464464d71190e27c5135d4484ae995554136ca95502dc9b58c10f246caada6b86f8f744d75195246465810a3a6e48c4dcb718d57c30c342c09be8c8b195f0baad68c89d9953c56d524186b680c31ae8cadaabb0208caae2d6b69ae44d754d448c50c2dcaf986b18738588f71ce2ca2690bca1873c448d3509aaae8c85d55f2320a126c554baabe2ea8c986b189a9550abba2af84d575137604df18d14926a6557513530ec09ce18150c5d55f3c51318d13514958d814ee05)
(br 72
(br 157
(k 7 11 0x17ab189aaae16311b63458cc688ab685eaaa7885ec136c3ada918bda6e26eabb0211e28416e26d8f2d6336605352fc604604caada31aaf8225814d4d718f0930932dda315f16e4d8aaac216e5844d9ae7482c84d81573c4d5811552beb39be04f15e15ea396748ca09373cd5d)
(k 8 13 0x4dcf30f31ee11e0e62c8f72dd9707b96e2341d40de2a8aa8e250936bd862c50b0a142aa8aa8cb3dc6fabe0d61e24d8c081bc3ab366049b196c583c4591e632d675b416422ce905bb0a1855745509b0b246abe50c48c0b2c2891891b0ecc854ca4a36c69e20afa8ed4850611342225950594d42d651c91b2a1e657c919364d44503cd411e21a8d09411493c4596155d5b430e5b8aea6a03fad69a89ab22a39431670c3adab181644dada4d40b2c29353c55d48d8135c2d6aa85255757c584644c2987555210a160458c30cc788d18b1e5284aa96ebd862c6bb0a3162aec68d09d16155d01758d14238aaaaf943044b1e51c1fc4514379402896e2c9ae62d855b4f109a8d72aa22e2362845549b54cafb9eae98137d13))
(br 42
(br 157
(k 7 9 0xbd292b195709a98732a58d993c4754744f2878b2acc8c686f8f11ceb6a6a18775468c745d532acc8e89955245b4c8919615636046a45b4e8b02089604fa8d49e29a823c6f9122f62dca16546540f6449363326a535114604665416155d)
(k 8 16 0x51c35966166608438f722421c2cc590359663783792f10e24621c6b26c4bcb585754126ea39e61371ac0d62c9360d6599be059284f758c57457c271750baa8eaf9431bc2867496e0508ea2c8a0a86ca8468b70738df1231ac7488716ecc85244388aae80b2eab2a574a48c395d4d4f12240b391e2c9e25885ad8d2ba0c22680d65991a44982b68a189a93f286c38292b5a6a6445b45acc89874d53f18750cf116b1e61355acdf4642eaa995b2ce2fe63d63059c7f16e4484db124d55d48d8135c1643785b9420a12dc9b0b718115f2646f07b2c4d709b21e16e0ba2dd6d57ccb08b08b2cc2b6358699165080b2484b70b750cb10b32245745d4aeb2a05f11247b025093673846d491195d430a4d4b69951255d0479362aec88aba321832a6bd8a997b26d37604df1411350de5b55f05b4d757ccb13605eabeba95d15d65416e2c937604a13dd13))
(k 8 14 0x18561d8118f32a7891b0cab1e51c5e83c5a330e9aaae0abb325f8df0798e2224b31412be48c3c53562c2bec79d2ae8b1869c791d2ae95e11b136302a385747f136919123422920f621c3dc6f1fc2f4a09230b094722c6f26c895d42d6574358f70c098d35ae883c55d7546f10e44a6a2ba35215d48d810593c4891821491342c8c114905f1142488702ddd112446422c9b11408c3dcbd1646f225751048f31ee0b2789129a84a2be19957c8da2e16e0f726abaabe2ea4d479a32b5bca079134184574790d42ea342ae8f231251cb19622cb0a6b82be8caea16b55d8115f5740d651c51d9b5d4c08604c29a116460857c490b204d91e3788a44aba7385d435d5d57cf7026c592c4114438228de4482fc9f16e0de57823cb726c713c513))))
(br 94
(k 8 14 0x30aba2ba4e55f0c394109b1123f8b70b38f63a427cc13dcd748c57422c7f0810899411ec892dc2dc438369d20da5893608f5d49c84790e0872248116230428e6153908916611e4daea899a6738585472a609957490abe3c426c22c5d55b35ce70f11d213630c27e51d5d35ce758c2be39d5d4ec1826b887996758788eb15f0505851842ea4e49b2c52315f2463acc73a405d26cb11021362ccd339d6d0b189a975575231e207f16e6b9d2021c8f2851309aaba1361363684d826ca123c7509922d8735ce7604551213020c7b02b192148c78855421cc332ceb2440aeaaa1474d4c332ceb0b6a461235d42f66249b554c73a531)
(br 96
(k 8 14 0x988989be13b1534c432c4ec988248da4d9626fa2223209f57c9906f2ba4681553503ea6a3a8b1089262469e23ac119574032388614d475135264091524aeb521c48d09901555d4d47531c09a1c4b308caba0ea9a9724f8af84cafa1723a8448b9234265351b4df30c16330cd300aac0a7e9a94315728e50c2c6b79a6be82769aad61855ad63037a8eaea3215d2342342355d2fc11a2dd5b27d230a10faaa9ae7987582cceb2760b93ac474d41622243e9d6166618e213b1d65989d8eb2e48d012c6195b1551308f2e4d30b70755741860955849a9462d8b68479a64d46b0a19b35b40a31248d5744d4ae83b852225953ac15b61d352c62beaea762a84d44596e0a34d45b9623e85849a8b626a2353b08d3acb935ce7)
(br 120
(k 8 14 0x2fa504b11875d4136be95d4e4234276e796d65426a408b6981282654b15d45b4caa722864c8aa081052108ca8753a432a58a723e8ba93902e8994d40b15d5a911926a3a42c5756056b16d5044ec2d84da466945d5350abbaa162ba9395b5951542045d4b11f4272b6826ab5932c089c89a9192655d244f31472ce2c4be91917d0508aa3a81f4b126c0bf0fab69022da58a6a108c684ed5d4d41162cd3503a91e5b88d2442c4b18574c0a6af68aa4c8ca8912be0ad957655b95b53930c26a22d5f0afa4687813257a463369f9e6040962ba85f4810b713508b1d4715d4c33accb)
(k 7 12 0x15d09b2e4e718533e09b484ba82349b6154705d1672641ec8d574614cf8c2a8e574f30be9750da45cb10a9aba5ba62698698575114c416e799d663856d2116d2622e899098aba46854cafa725885c84e4b1ab691826446abaa09553cc2462b6a38a396e50d951750bb2c47d0bb2e42dd3b00b2bf87d2dd951955f426c0de4c9a61536543e96ec3b0209f2e41723c8ea17246835a5f587604165392c56d39cd7))))))
(br 154
(br 182
(br 156
(k 8 12 0xb1011c3e912235b930c1744683088d304f335c1914ec35628cb156c4d0ad94615b4ccbf6e42fe8982dc7111aad98211356c56c8992104903258b5616244c8d13b5fcbd1211622be618ad88744cd339c44c6182ccbf11f166619f26f8af8ad9ae6540a26b8fa15f604b905c98612356cd704f9ae30d8328c0c1afeaf98628e194d30910e22fe2be0eebfb0217f57c62cc1afa388ad9831344935cb1073a8628eae8b9ab633222e31a14b7231d5544ce1)
(br 186
(br 171
(k 8 18 0x10e43c48cbf8af92354cf71be6a86090f04fad632cf710f37cc90b985f0eaa989f0c92fe6a9e626628654c9b054d3322d8b0a31725d866595172ad9ce1ae37d310f90df20464854c738f22680f16a4879ae23854cd526c654d3224116a98a30df1e247864887102448a997b1472460df4653317632aad9ae22e43d8b0df47c9b0799ae37ccb1662a8588c90b7992798f10c939c35c43cc137c32c459e50f11ee795533547d0d71be988084c90df3e4b930c43c798cb05885c9be73858986608738a32f427c124cb07726c54cb11311861d4a3324eb0618a71bd061604d754c2be309ee2c40840f6408920210926b986518698588790926186488f97354c7b94e0124c593630aa60c0892309ee302124b135c650b5abe18e2d66b8c348c2fe4649b2c40cc9816e4e735c2e6464d730ca31c46e46f47cb020c08c2136369a62e856cd702130ca32e4e1)
(br 159
(k 7 14 0x324798e70ea1ce4590f0c5b6608921c4f8c91cea98f37fc3dc58b9615b39c6f862cb5aa6788b595b2fe182168b92fc3cca3064b222d6af9ee2f8c198b0f156d972620c115b17621c5f1be73839c17c9f65417a4d8cb54c19626d532c435ca18751195e4a3324eb0b91aa30e19154d1915d2a6b995f60434c6485cc8729c08783b8923090e2c55335c124648d51f42d62a6c59ae35471664e1)
(k 8 16 0x17f0e70c93ac70b5e3065bc3057735c0d5246598714dca3248c30d0f35dab0dc982caad61ae39c2fe19f6056b1ad1ab172d0b06afaba2f26ac14e70b2a32a0df4cc9b0df2e4870bcaba51a1ea38316b78b798756ce715f0e72b61e239d5f35d2150c10e324619363ac0c31924d8ab37c2e46acd70a7136899ce19935c316cc8e67081b45f812460a261824d90ed783245f936e398b3ad790eb0c30c337cb91ab23e6b86ba260f11d68c97eb581af089c2684172709f22921923e87397260b2a1ce0b93041822e5d5654d748435c708755af1d566d0f17f23eb98cc8d7b42af871d6f0e170cf28dd8dda4638e6a55f5e48f830431161352ea8758e12f5af7841e66b8eb0302129ae389c28c8c58eb16f11621e22857dab2de3cae18be6b9e2ae839d6f0df5fc43c1f4a7172708eb0df1ce0c9464eb1990d51623e9c2d788799131e0c33857f62c0d79e6b787b8e15fd1917f48c28c6f8e743cd74cd53)))
(br 96
(br 144
(k 4 5 0x73830ccb1ce286834325d53ccd7)
(k 8 13 0x35c07127cd713310e2c4e71ad0a9b5a4493b354bf055c9fa766b9ee2a617e30c7582a6738a99aa5f84f9873dc589ae99b7a2a60d50c7a260aa244250bd1ce244651755505fd5521ec1aa6998afa7e1163e41864d96219617a6256b0cb17c988798b1065724c30df4ecf755d8d06bb3e37cc387bafe0eb6bc5fcd706fa3239d47286b085fcd718303dd7f35dad46491aa62e61736b56118319f3065f827cd73dd5f4fc1ae738d50771465fcb10598cb30c1d457c5f2fa1196ed531bf5fcd73dd576041966480b679b2e6b86f9310d31be2cc659860bd0ba32857d81794336186af9962f87241f5bf604186389963a8c781c49f61c27d2303893e37d550c357d3b35cf70911d64c439c6a8f91eeab86b5871ad5ccafa7e15566498a7607c8ea328afbcb0683ae010d71d62e461262ea88f9231ee35aa98354328b91743adad4fc37c6aa76c097e07511a388df022abe37cd51f227630eb082fd535fce744d5d))
(br 106
(k 8 12 0xc693f30e4cc61c27d7f27e4589f86115527e55d7f1572d6a997e1491649f9622aa4fcab89993613f2ae6b96232e634ab84cd9914960d7f2fd3b09f057d3b635570a9a6655c554ab81c53354c912fcc31871877042fc48cf75fc50ca386f8f711951d7f5841ee91809b5bcc32fd9b54c2e6a985acf757c322a9835cf757d3b0d71ee70a7e1ae16b54d910bf98616b54d912fc61c6193b03b97f26c27c2f93b35d2306b86b8eeb58bfb0eaf9eeabb022aa0f23b88d047c3eb5a4483e8f2618c08ab95f2aa389c214757ccb03022e9e23885907d1890b4c09120c08324488a0e2352664065ad2242535c2a62e82505d2a62a6128bf953164910bb35a4483c47b9122ae35aa9922618554ccaa69d97e0ee17f57d471795546043023e873922f095554c21e57d3b10f2bea98a3c1255425024504b023c8554f70c0b5a1e4e72244544d5d)
(k 8 13 0x28e31c2cc8c9867baae2fe302cd8604f717f44c9f027d573dcc70598f261aba122276918eb12139c7242aedc87b97f1468cb027097a15d4ec0f6a98be2427381ce458912fc9096e2ba2ba5f92120435c61996788574df0aa8e23ac604588a9a4234ce72f4122194e713311e244908266c59172fc9096e0d69bd39c9897e4848111a388618389d6659e2c48c58b916631c51ca98e72466b854c919c214654ce72f42c4c58368870b1524a99ae50cc906b8bf67c35caf9ee1ae57c5f8af86b9ce54cb111918b39ca36453f0e11ae2fc54c62cb10f323230e73946c881f26f9862a6276649ae28e31626c59986709eeab8ab8649530c92a6619ce2a6136738659ee2ae54c7397a6ba420c334c1e4df0c09ae0878e26ba260175bd1c581061b023166bc7948cf73841ee485d51211ee125813243ac44ce7071384bd57561)))))
(br 174
(br 170
(k 8 17 0x284d7039c5d284889823240a13553b2420e29426aa2610222264889850b4a6ab7a1ae0ea608c96547d1791232fc9d89c8d305d1a6608448bd17f284164d0851ca9afeccb7a6aa2618d1ce17f2f2684a10d76f4d544cdf0a9b426249d9e20c117a5f8738bd44ceb244192788649d637d310c92622c24e4045285390c3444796843242a60df1f5774e4d713b2c20e21243cb424c4c328c54c332509aa1116b4444a98ba2724a84b88f0c31aa5989c826b626b8e22c20e2d882eead953285390a42224e4268ba3622de5cd613823aa382fc82728b92261cccbe21289c88ad68921a630c1661f44aa221dd35634cc9a2215b30d392842d1e5a11950b7b766c417d2de8885a3cb4202684a09f186bfb8a3880de169426ab320e2316694910711e5616f404d1022f4716c53144c31c332509aa09a5f4d8818b5fc4d04d6c4710a1355996f409d862634716c46c462cd56644ec2545085a3cb420716c5313dce1)
(br 74
(k 7 11 0x989611612e458454c5cb164c57501f561276c59ce1ce698788b09ce262304b70b71ce408248a1302244604f71d65e839c9f8924c41eec083ac7bb02989820922f561324d70664c09b11c4192ada222b69cb820da06d18e3c8e22b69cb520b308f07b2ccd302dc35b02c59922885dc9db5e35c1a6c58d77f5a10dab08ab93f26e21e8884f8bb89f0d28421c4c355d754c4e1)
(br 62
(k 8 14 0x385196045853b16107509a724d70d52f2246b0a767b85e53b0bfaf25858113b8248c8605617247043543ea0df1cefaaa66ab02bc8f2898156238b730416e0d712447305ad0ab1962887587b8421ee6083adad5843dd11324650cb0389ae408f904906bb02b09113244646b8248988c09ae51aea0717045d5790afb426b8a998e89870498afe5e435d613dce1094272708f718121e3824c435cc584d585131610c11c2355373ddc903029b93118b584e13dc13e2cc639c22a66aa263c84fd310709463169b8c5ab62ae98b520a9b5e57db1131694d4af22f22624fdf117928462c9f9111eb604d48c5854d13352c0af2e28124e10942d0124eb0d727c7b99226aea06535d217f4060af2182325614ecdf0c10cb324519133ac30c2ae4ecc315b2c2739820ad986389020f7304c935c4646483c8e20f731c510b318e4e4f9385e5)
(k 8 12 0xf730202ccc30a2708e211e2cc994dc35c2eac5a6e132beab62763ac1ee6bc5c91e09da6e898698713dcb338561028cb9089a7218e325f5384513b205c97e6f8e13e5790649ee37c6c4e11130a99be9b830cd73c597037c6bb629daf29885f87599623c8f8604d2972bc8324df0c935d310bcb02244025265792e42a643cdf1ae0a9a6e6fafe3c2664d2af298c1a1d644c3ac5091f05d062324d72e5ad1732f20bac68b0975242648f9037cf95e4917f465))))
(br 198
(k 8 13 0x7b91309ca265c8e10b127226e7b8fa1ee44d850c090f5bd490a1b520648fa60af20dfae69f82550f47c4dceb62c196a4807d6bd4943ceb043c3adad78549385770bc9c22e61c2a492a1793841840c2dc9825cb0a3fa192a48fa179384614e74e5135d55305e5135d4a482fc35cf7604baa7e0e12eaa1a72af8645752920f7524192384786056a440ad48bba921c298830ce128c384385313ddfd5d47d062ce10e16443843249b8713ada90d30c335c18687923385315d40c09cecd9ae2ea70839cc1306192ba9d61221d6988ba9c30aa924aaae1ce1421f41be9d8e8a2648a660eb276739310489310c3654eb60c65435c324df4ec1be61a627baae1aa3124ec354caaae48835d574c4f10899220df44c78b2a17a6e45dca30c328621e30d530c30d754d7344ce14e555)
(br 190
(br 156
(k 6 9 0x1ae0e15dc384650b99c24a9a60b12267388982f5770d76048734d4713b0d70772ea70a86af87089099150c1ce2f4d71c2b0aae1e218b0c367c5dd4318b4ed1338555)
(k 8 14 0x48c3ac738cf9af52439d475841ee708c88bf1c21c21c226bca32819635cb160c186708d73dc7d026cc93ac60c7b9c235c950649ae3854955c55c658324950c91f4c1195262aa9e20b9887654af834c65a92b5a8e1d63ca1943249538435c1c2598d75dc39d4310f17739d475843842545dde535c37cb7a86ada660ca0c9654950609ce149654c91f45c828cca92a1622c2ca8fa1925cb020da22cb58584b5873ab63d836936bb8f28878d7192b0b1630218b835e5047b1618b834f77f4650e71a62de47c9b2d623e5ac0aae599f08fab6618f60a20d730c6d26d7708bac2644644d4b021f2d8b164a9c20471c2172385e519409f32440b2a444584f29112c4196788e128c7d06545c9ce6b828cb90aa21e4d99217757c0da1e4b930c50cc9384953ad575d457c655550a398639c26c3e8b91ee0fa78aee2860b9322a1aae14306d55c7d5858135d21))
(br 214
(br 170
(k 6 8 0x4ed330911b161c1226a86486a92273a269083a8f10c311339c789223721a608a614c31e42ee50861d7735ca31111a128463d7b0cfb1e2a6bfac21954445e4a15dd1338539)
(br 176
(k 8 13 0x6f8eb0618d51923e9ae2ee2ee60d492a6708d78a3ade738254d72861d639d475cc54d230c115f354324eb0b12a63545c87d35c254b986b9622be2becf9ee70a7e1b10c1655530eb51c1d61e43ac6bb020d7604d5073a263acc11f41432a63e8a992ac09c29985c843db109997967c5cd8b604e1017c5ccb76046c42dd81194c90a7304eb4fd750bf07d57c0faa195339c5bc1f58135d21057cc337c6e41f491b027381866f8fa7c8ba95300f24ab72a9a1e04ab02ba8618d72c55f38539)
(k 8 13 0x1ce89875947186c0839d215cc19b6056f5245e43eabc94938444c324709951f5376232efb02bc866c759c21c9606056a41955cc655436a46046051909f9a9604c95e461cca8bb9814cd497f47d0999c242aa48172758249ae648ca8a4a6670b524a8324b91c91b96c462d3f27270b0aba85f82c4e10bfa26304e7242bc8d48324651954fceb0bc9ce8984a889b0a5c84e57929227e4e45de151f40f20f29f9396a47654925418b48d39614e15d55b07b9370d717e4ddb10d51d635c35427cd73dd4307d0d539c6ba421ce302284e14e5790a186f98356c75b521865c89c9c2179306708bc9472425ca261d6814fe83ad3f2543e41d66489f9c213f384324b7352fe8fabc85c93f615815d55f)))
(k 5 8 0x389812621370ba7093119430227e70aa6c2890891b021c232828e9fb02c2ac20eb4cc16139d1348555))))))
(br 174
(br 182
(br 157
(br 202
(k 6 11 0x6a4695e12460616a4625c95045842c291b5a0aaace5f8555993041fcd1725f1167021e2a922184449d2d484d8b728e0af2fd23624b0baa312312e282cba20bb97e91b5a37e0c1554df724724b08c93a549)
(k 8 14 0xd70cda8e3247f0d39d25b8d48d487b8b39d2c4b8a1d2c2b4616b44c35cf763457c1ecc915f2dc4fce712315f51cf715f44c9b0b3b92624312a3b5255439c724f71890f2725af1a931e4cce92cec283c58918951c918cc94955415e91837d6b44c5ac665231225f8b58c93a5a580c8d0b71412aa28262caa91ac78aaa8e3442666355507f0f32bc2bc46b1e9195f35c21c2be6f8e72cc554af9aeb38c99871ce2d663d4118d18d2cc64c9b555130b395f1fc1fc30cf709b39cb709b11a06b1e64883c9364987896ec78488488f702b2bc5b86b5cf1fd772be9186bd811550f2998aaaceb597e28e63c2dc324e761c7247258918517a31eeab52a08724c48da0c4b1e4d8c4aee5eaaa0aab0e59c715ad70d5f3a5ab0bf057c592fc9b08d13625c2ac4d9be11a26cbf009e0f26f8b24d97e49b1e1ee6b4aa8af8d4a82c281eec7a825543a47babee296e1ae16e35ce932553))
(br 137
(k 8 14 0x469831360bf2dc4db320b3b560c75fd992f2c782ced598e17531d995acbd08d1c52d6e08bb98f22ead8b38bb9261d2654c19772dc654c9874b52c78705771617c4342d5874b825ead699863dc52d65d465c7a4b71af63dd51752d63520cb1eda163cbd54d410b59c5704468bb8931672ee5b8b39775ad330554c71955dd6b55d490ab17f234755772ce0f760c2dd770d70d18d73826bd8323d9f0b5b0a175136d7b065783dcd706bac2478ba89b197584af63d410d2aae3361a6ad8cb7542ae469532f50f18302bcb760c9b2ee0709ae2cc710bfb32448658b230611a54d8f0c10114896b5995fc9b0d597f695772f5550b7a3658c5d46057f66c5fcb1870d7f66c9b17f1575ada357d47)
(br 97
(k 7 10 0x3c8b719626c1366f8bd22402bd47282599c211a15528270850585234b337c7959c48c2d6d1a8e0871e40943c8e27083c83c8252248d05ba3e2be918afa8214137d3316f28217aaa855d7f57d4726c46c47d412662be2bd4732cf7059c8d087b8234ae4c1aa085fc47cd291a7b8499bea483509b16e3423c541046ad608b3dd230731165ba9244848dad2aa07545937c79b9216b3aa6f8f2a081262c9be3c549244bf)
(br 112
(k 8 12 0x35c2bc2bc6b892184d104b8c20c22ac39caf34411b15668cbba8e4fca09663cace0ba1f41ec7909190627e2828d8f604b27c8b1c42dc18e5bb8a15f2dc5554714128e28251c770792341aea39495fd231c49b061149266638a494128e579a27b8a39410d71665e89fb0213f1ec1f48f0d72cc3110f10f2821a8afb0206a28ed483ea82604311e42be754c0a8e3aa2e657d814fc35c3e8638baa492208dabea483cd3f2820d34fc6f63c3029f94117713331d495ac04335c57c9b4fc1166ba665b8c490f05b936af8d08bd555471c4e9)
(br 164
(k 7 10 0x5b85b89159c60c1fc5b9755acbf059c8d0bf26d9b39c28e8d84694116757d6b37c0c1a365adaf0bb89b6bd55183043996b5abea38b3863bd62fe0fe41a3611a5d89b48cf70a3aaa19316ec1abe11f57c57dab2ec8d8e29ab19251d9b0c70488ba4f8639571bc22c45d671fc654d29852342bed18b09335ccb75ace9)
(k 8 14 0x6841b426c5d08913622b121233dc5ace92f422c4d90f246555530c48cfb522d6d79d22467b85b8b59665f848d950ba8f7684d4aa6c78c99750af8fe1d25bb8a079704d4b0ab9848cd11752246844685acdf1233ddc11e5f10ba9121642487485b9763084ccc9246184312ba85b9d2a98320b7246c186552359c917540e22485b8c21d259ca99ce246392a99ee5ea820b73c45dc6f8f31552be39c7959c20c2cd671af31e2b646c0cbaa0711243097aa08136cc9121c5550cf9575ad5f3a427c378788bd05f6047485784593e2c8890831963c8fe24657c32cbd02cb0a3122f45f2c62a91a0f20e22255518357c919367ba8e0a9a8257c9b0489416148d0790791fc28257c7f11a2ead638a624e08e08e1b12ea8bd065b0613e2f56b57d470890cb1e44689b3241635d4309122fc1365f9ce0b5b4acc8c2b122c25e4c4baa038b0a695992f42a6b995f604e92dd3f))))))
(br 62
(br 210
(k 7 12 0x4ec898898aa9365fc35c3a53b6a55f05084d8f273847c508cb5242aa998aa95f51d130a14ecf70a4ac62c2525130d4b56292caa767496e0a12ee3b8a4b2a2921362f2524c724435c292638d7244290d6b825542aad089d9c10d0aeaaab3250827d755244913b14170435c9d8b0a82f88e08870931663e46f2847944c05b9f2664a10c40c46b83b9423c9ee0c59770546f0a498e4984d9f107718e508d09fd524b73a4e1)
(k 8 12 0x4ec4ed7b1671d270975088bba1be292184889ee388d698d5ec226bdb2a1ad664d09c2aa87380aa739d23dd3b026cc73a47b87f45939d1309b8de26e5b89b9552263a43dc7496e9daf618d4fc3a4fea9228e09316ea98cda8e39aa4b028985e5a90388f23a44dca4936635814ed5f0285373dc605491811221835fc516b414239248a26148368e6b0215562c39a28537604f70e0a82554c08799612aa9dace1794ec51ca0bfa1814edcd0cc816b4218aaa898f22822be3824dcafa7ec0843ccb95f3c2bca7610f13765c62cc0abe5842be4dd81705f5282fe860547038b02a493b734e9385c5))
(br 170
(br 112
(k 8 13 0x2bc750a218416e248bb8f2508688a10998cca76444b3099b42276cc89db5a508f2b381169993b07b13b22cbd13b5247105e86228e4ec9997f13b125990f24d89d8c713b2bcd10c585106fa76c289d8e2cc84dd630ee3c9427b8a48309662762c24582fe1eaea174bd0b70ba245490c706f4cc6f43a93b23c9b04ec5d6646c4291ad0c75d44909b1e4b31c43420ab8ca9c14cca38bad08ba8638ba28b32248638bc818b32de8698d71660de9b82d66fb5699b423c94289862c9db3226e4ec175ed028599174664bc8c21681bc31122332388cc8f21284ed990c593b66471695bd016631c45664490508ba48851ca4b3226e22c6648d12411aa492238851ca11e5a11532920e25246f4e69b15dd4703cc9316151d9b1ab59d3b614e9)
(k 7 9 0x2eb121ad694c496e2c651c3086b8eeaf8a38a4ac61a657cbda2628e2dd3b39c4ec6b89d97e1495ec52424d3b57d1337c17e738e90a3a26698508e913b39c69b2e17a2664ec5e839d131d2d2ac20c7a668985ea76bcaf6de84d8df0a38c4a92292b196e6b826c1167396e5f84d8b38492dce94ed95))
(br 194
(br 112
(k 8 13 0xaf1ae28e524a1051c9da6e47873d492be6b8af9373442766055f2fe509ee147276af8704af91e4d8a39491474dcb31490b351c35c3929b8bfabe59b3668a26276122b082fe4eca139c1812446047175c19b68491234bfabea49d20a15d4142cd87ba462261565e5754dc26e4d91b57d470c59ee21e3dc316598598f3285671e42be58c26cd595362cb728e74a7e21e362af8af9373dc2ceaf8f22be74a76fa823c524191c44dca113b08f147285371e42444dc713aa4eca489b826d3775466d3b1e5131492ee292d5889afeba8b180e21e4b758d3f27674b4a3821c44885e8a11ee1675ac38a26cc8c58d89991a289aea22659c3e2755672cc09b73d132ce2261aee796719b7e5f11b17547107993b0e29a96ace085ab39423c8af95b15b050ab6e09610b3b83088f208359c2cc1d0b396620c790f88bd56c1e5671c5b13a541)
(k 8 11 0x624af835d47292b184d9490d1a8e5255f34a2be2be78a82898694e94ec1d226c504a11a6cb83a54104dca11e2cdac62829db12226bdb2a13b26e22669b2e2263a57b17507487b8e95fd4935c3a53b14928e4ed1357c2ea2dc4da8e0aaa483c45906a8989b97b07495326d5f4ec2d604242a3878a9212148c15c2fc909ce312694e92dc1d1525630918e95fc3a4b3a8e4fd8157cd718f2462665b873b061b13025dd5f15f505670d296143caf9d29d8738791d228e698748bc97e26c51cd30d36059713b0b5a9278af61674ec525470cb2fe3c41c5416a427651c4edd71dc336e7afe18b4dd536055f44c91))
(k 0 0 0x0)))))
(br 182
(br 120
(k 7 11 0x312998ab94307f0b254d3366414322430ca193b1659907ba8616b665330a1b32898624abb329d862f881264d83886144c1909d8e238a26630da11643089993b1961a85f89b18651c2fd3b5fc2826593b186a99225e85d48b06f59c64cbbad6136648224912dc1262dc2365b8de19332457cb726da50a38de26d991956351304d84db4a366c6a66136635634ec14722519089059244b702c96e3249b30d49)
(k 8 15 0xbacc8a18234914ecd16e40ba488899ce5e826c6184da769188db4215646cdf0d71a144ce75240f2748524791731676244394328e09a0de4d8b728607bb42f2a8e5e848ca396b3dd4966489048c59d6b28ecca662323087359905f9a2dc84d83f9ee3a4bd16731a19626d335255315309b09b3dd47074a4633226d475257f06409b37c7390e07f3441123f891936a49ee3e810e2e651c6f22451ca9863d332fef89b90646e44ccf70b5a666f8b2cc854c6f1820cc8de449ce0af1bc3f87393674879406f51d333dc739121697a0df5ac5dcb59471d237dab2a6a4a2602fc4da66cc91217f26c7d1993cc1362cea3b3219308959c79182a49be6180c268bc216b16626c0c8e2063ad6a48193445fc071345e56e41c4bd6859938575))
(k 8 13 0x4cc69473a9209b44c50cd71a2de836858d5f32aa49e21990f2f2a4229223259c7b9ae0f31e28c8b1a5e0b70e2609ee9d837cbd8a18b76954944d8d05e5771c45e4468bc9991476f47144c50cb182eede8e20a5133dc51cb98a18a18a3bca389ae738185bd14728616e2651339cbd0de9991c4228a381e98505206f144892dd4900de2c96e2865fca99368985dc4db7a9d97a78850c48c9b35c4dc998af9a1525130b726615713d994ec222a49be0ab44c2dd3b39c06f1642dce8b4a14312c32c350af8322e8e28993b02e9851642860a5132765e9421132c62c6ca96ea49e2c692202e94234489a6609228428468a860cfbb2cca92b1862d33133684c284448734405b8e2b1b32a4b1a06b1d41991ec490ea508a382fe89a662fe09b09b22d3362cb1b9a1ae17f286d087ac6b323881e82907135c1ec148418e2598c298d344612f4e1)))))

set_option maxHeartbeats 1600000 in
theorem result : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro c h132 h146 h128 hc ho ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · have h129 : c 129 = true := hq (129, true) (by decide)
    have h130 : c 130 = false := hq (130, false) (by decide)
    have h131 : c 131 = true := hq (131, true) (by decide)
    have h150 : c 150 = !c 128 := opposite (ho 0 (by decide))
    rw [h128] at h150
    have h149 : c 149 = !c 129 := opposite (ho 1 (by decide))
    rw [h129] at h149
    have h148 : c 148 = !c 130 := opposite (ho 2 (by decide))
    rw [h130] at h148
    have h147 : c 147 = !c 131 := opposite (ho 3 (by decide))
    rw [h131] at h147
    let l : List (ℕ × Bool) := [(132, false), (146, false), (128, true), (150, false), (149, false), (148, true), (147, false)] ++
      [(129, true), (130, false), (131, true), (162, false), (142, false), (126, false), (122, false), (118, false), (98, true), (174, true)]
    have hm : (mask true l, mask false l) = (0x40000010000b00000004000000000000000000000000, 0x4006c401444400000000000000000000000000000) := by unfold l; decide +kernel
    refine close_prescribed (l := l) ?_ (not_goal ha) (hm.symm ▸ closed0)
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [h132, h146, h128, h150, h149, h148, h147]
    · exact hq p hp
  · have h129 : c 129 = true := hq (129, true) (by decide)
    have h130 : c 130 = false := hq (130, false) (by decide)
    have h131 : c 131 = true := hq (131, true) (by decide)
    have h150 : c 150 = !c 128 := opposite (ho 0 (by decide))
    rw [h128] at h150
    have h149 : c 149 = !c 129 := opposite (ho 1 (by decide))
    rw [h129] at h149
    have h148 : c 148 = !c 130 := opposite (ho 2 (by decide))
    rw [h130] at h148
    have h147 : c 147 = !c 131 := opposite (ho 3 (by decide))
    rw [h131] at h147
    let l : List (ℕ × Bool) := [(132, false), (146, false), (128, true), (150, false), (149, false), (148, true), (147, false)] ++
      [(129, true), (130, false), (131, true), (162, false), (142, false), (126, false), (122, false), (118, false), (98, false), (86, false), (82, false), (78, true), (90, true)]
    have hm : (mask true l, mask false l) = (0x10000b00000000040040000000000000000000, 0x4006c401444400004004400000000000000000000) := by unfold l; decide +kernel
    refine close_prescribed (l := l) ?_ (not_goal ha) (hm.symm ▸ closed1)
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [h132, h146, h128, h150, h149, h148, h147]
    · exact hq p hp

end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 :=
  OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2.result
