import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-
Green 14, W(3,17). Exclude 3 prescribed colorings on cells 0..278.
Recover the other four central colors by opposition, without a global symmetry.
New branching certificate: 22408 leaves before the three automatic splits.
A leaf consumes one zero bit. A node consumes a one, a nine-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 256 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1.lean
at f52030a916d7656d2509e415742eed565a74b1ee, based on the Green14.W_3_15
propagation checker by Michael Siebert. Use direct codes, not a prefix table.
-/

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2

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
theorem closed0 : ClosedState 279 (0x4010000b00000000040000000000000000000000, 0x440000004016c401444400004004444000000000000000000) :=
  (br 112
(br 180
(br 94
(br 177
(k 8 11 0xaaafe28e3349d8b0966bd86bace27619b4fd4706cce74fd8f0a39362ca9c822dad2ca09b62cbdbaa6a89f865ceb336a1aeaafb4606108b78448cc357c1a11c46b48b17b6c55f6d40d6b6697b061aa4bd8f5544ec978d6b6663d6561c31c2bc978c5b4ab08d516731a6c4362c7bfaba831ec5b4a3542ce63c2ce61bfa38aea0c8695611b10195b163dfd5d4a950412f2cd3f14168c62da518f554316d295518b1436d425ec7aaab082dc618de634638b2962babfa14e2aa594d57056b)
(br 182
(k 8 12 0x1471c459b8208daae438244350e23861c966b08d69a10dbb5a6848f0a90d312434c711c629d8b0cd94734c2bae18725984086d141194574a08b77fcd71471c157c46c23651cb334da3060df53d2e08915753969451c316478a3a864d86b90e16738c6bb761231e951c712cc2c448823c18651c8f26c651c5d500e5c11c6388e08e30489626bb1e13f62cd591b0c259828e0e48f0b7181312a3a86388625473761472363e8c48c4a8e47b1e7189f8c7aae09e21d470c259b460236c782cc9b51c191c589505e535451c77ca09a36942463e81a9023722be3928bb42389663421417dcd715f2ae306a3b5e2aec5b1e0c5b1ec4863d910c5b1ec4b9218f725a51a3016650d9b2cef2b4638b42fe851de131a04bd8f1948106b98b63ca916218b2cec78236c7bca0c8e2dc99175575)
(br 157
(k 8 11 0x6f0f715f48c3dd4726c51c5959f1870a13dd5f0d08ae28e38af631a1a3685b559c2826b8c691918d61d5563c63c1bc1360c8811c4c36b466c3461a92e5941b163cf70712bc1c40e2579664d98d5555d62435c0e4b30712bc2dc6182458f35cf71a546d610da94231e59868d8f0a10e25980e24f82dc7159ca108d94230e389660bb1a26e0adb5a6d5a3166508c391b057cb768cf71c49b013e1c89e5782dc9b3dc22c5ac1c9ee48ac213e2bc738d72c4d5)
(br 192
(k 7 12 0x6844fd8305793f45d8f117584342316b5aaec68c6838abaea89f9571575ac5ec0c368da15ad4714713f2ae2aeb586ad833ba0f713f7b5e5685471c5b106e5ab60c6e56b5842d6ab8d792f1832d622c5ad2f27efea8ec4b6a1a60d368d3917b2d6c48b58c49ee18945c51c8bb06312b5a7eab8c593909fbfac4ab622e2f66bc6258b68c624dcad6b0b4a0fa306488c18e26cc1ce0c3b82c4a2ead8d8abac784fc4fcb7a864658918f166464d55ad65)
(k 8 15 0x15f3462d61ee4fd5f794aa88d89b0b30c795f6849193669b4a0fa0de6b82493726c63c34624c52508d18478a10453ca598de36a60c2aeaab1e4d8e2155285910e0b0616e342388b5b7616b1f46bc2e942246156b58e259c52c69aa27e5ec36eb5aae1cd3629f8bd88d89363ccdab627e38c1c51755da517b06ad1763db917b26d550e6b1e3466dd6b59407f2ae6985b9eeaf837268c811621a8c796b16e38acae08d28d2ad63625941221a8716958f1c107163c57c3dc6995563c9fbf64d8705650490b71c4e6b4ad1abac487358931a0d3735650918b735c594f489f84f66c589a6d2a722ca30e6949f9a35ac392abb1e30648c4bcc68b127e2aed1ad609b376abb1efe8abbaaba861c918b5a8631e97aaa1663226e58f5d44fc4bce313f13619b1c4b334c1945b9ae0fa16e2465887126c538d70a46e4ee84792f1b430c978b724419b2ccc31c43905396e19b34c4fcd723ca969561)))))
(br 174
(br 106
(k 7 12 0x754c08d68b58bda8ed0827691b5a17b604c5b42508c48c5b4218d316d08e6b1250aaa30213b302c78b6a46d683364d9831cd63d8b19b2f6c0b421426347985093604baa12828ed091e1e627c6b44fda11c4b309f89b1e4b902ae66b42c587b57b604635552842842cc362684b327c488c0942668302c7b5a1cd62da1175d511435c1e631d8118b302e6b1e5ad65)
(k 8 13 0xb59470c0b3662c22c8db463789d9e626e57c4ecc0a8e302918b726c136cf83a8cd9d534246b160b35958134c3164689daca2766046058f31635a276b2b463799e047b3eb284dd65604c7026c59b163883cd8b0ea6b4a10c59a62760b33cc66c8c936c589a35a12462d19285550705570abb162ae3469fb0269ad619b6f42aedeb163f26f427e598d76c58163d656242aec3812360dad1c1695d55b4186fa815e48d831a163dd523435cc7acac5a722fe5b41a63a89f91ac583c845cc7aaec5aaa0c1bd2b68bda7618f39d8b7542ceee9ad60561))
(br 84
(k 8 13 0x8d0651422e868c37d674ec4fc6855762c77417557605fd35ac486ccfe810da160d5706fb1635ab1834d8b1ad58dd50751ad58ca157c58cb682e875605474e460c58d870b1b0e625fd0c1ac648dad1a13ba15f60dad75431227e59c45774d6b02b08102468b90cac581b4b30eac0822e48c5fd3b35d8f302d682e4269662f66bcc5bba06535c62df51d43166989d9ae13425cb9235d501ab16316c08a10ea06a4682853b05fcd756d816b58906f15f2ccd78599af7742c6af8598a17d4750d709a2c25c82f87d6e48d4e5a5066d8f0509ee9d87b863cd734d8b38228656c4b9b30c39ee9db5ac4855db30c691ac59634e468425ec7bba2c64edad06256719b25e51cc4b1eee89db5adcac2aa82c637858cbdb222e82e8ea50837d47066c6f55ca3b1e2820b395762d1730ec78ba30663c4bcb1b423462da62d677d47575575)
(k 8 12 0x20523427246b4a31231231249b1e11638c1c48cb12b5aca14233c6185851b13b15f2858912615f4e56563c2cc57cd709dabedaa46d681d661d396e4d289c8abb12312aac1a0c762418ec4bba18e58d55174312379551b50cfb0662da51b5625b923414e638c798b4e418ec78b71bd3663888b9b90b314ed1b16c4aca3165540de3cd8b1f518b59500b46d286958f34230eee868d8b7d56116d18763c30e738ba1a17d4751b32c618f55d8b5957513b31e18b5d462df51d431637861ac20c5b4a9c97234a2c662cd31863891a0a1b46d986cc46d8f68d63276b2b62ea8b196503e966aa8598b081ee46abe59baa31250858cc4abe246306eaac2da8b18b32864e56568c2c648d5f2ca2be5946f0b1abe272b2b46046d6363d6531d876b481))))
(br 156
(br 170
(k 7 10 0x594bdb1e69b2a31a15eca8aec5a2ea372c58aec5a6781bd953166b8a217563c2aeb28a9aead985fdb10164c7705872c25d5630698f08bfb6230631e4457b7056320417b18f2f6e0a2234a5fdb958ca9655d917f1b35d4ca855cd3054cbd35ab0afe2a639e34d230c698697acec580c795e91aba18f2a4aeb2ac18d89ad32abf97558da1)
(br 175
(k 8 11 0x1f517b6841a68b97f69430e34d7b58435c5fc8b0d2b0626ebd9a661d650eb3165ec6c49f8d1a5e2f6d4aca0a91b93425eb460bd6a55d5d5631a308128ed48d69652eadc8558718a193f2cc931a52fe6245d4bd51c166c595b48df50ba86b461b46ea8c3835dc163d652045d55d14435663c48c1ae58db963dd56b40eab721a8618e215b35c652f57504719e27e6b8638ea13f63c58c45a46d6851c9f97510c1c46b9165eb4a1260d5b52ea9a563d651b56d)
(k 8 13 0x28654c458618b1861926d08624ae9a635d8f16e4d844d5328655863cdcb8235c16e6b84d9a60d763d6d4fc5b4baa86ad85ec60cad839cdf5ed63056df51632b6d095215b1532b6bab425eb021535742c4a9aea1172bc2bd8f5958b34c51c24ca38be2dc34c6045bac625e5d45d4b28f234d8b26c22224d8b2e44bc2c6ab8b086fac6a38ea5986556315b0bd54d7519f0ada8eba8c4afeae942618b28d32ea2ba34c57b2a1a65d4ab8d0857b1eadb0212f68460ca996eb198e9b866d810bd8cf8d368d6d59c1a12a59558c61cca8c5ace17f655610c5b2a18b654a917abaaa6054b5a31e5eb020c795ec3ada19e2f57502bcc7adad686797f2a59556c6bc6b869b060b37057b06958731e6bab659c31e5fc35cbf99523461ab63065d5671752fea9b163aa3065eda11a15d435ed0860da17d5950bfb061665fc22c7b33639d8f6956357523)))
(br 174
(br 208
(br 210
(k 8 13 0x26e57cba8c5866aea3a8aa89fabe316c491a2ea50862d8920418e9b87397531217a4085e8e2028ce73122c95e46a461161d2b1865d6d5d55f0c3839cbd63d2326e18b2be38a2218b17ab5b122daba862e4875426acd89a36a136c59232aa5e8e210244439ac58ba9232be34c62c2bec596661be22be09b62cb19a65e8e218857c9f1ce16b2f4268ba823c7b48caf99a3a848cafad65ec8d06b56331c29caf99e3883e8bdbaa18f58cc58baaaa316af97a40892d88c197b0c197b65c5ed8b4441149a9d20cbb36bdac20a14d47d07533460c3cd7b0f33e27541bc453a448cb6830d371af48d7b5845ec26cb088a8891a3c831c31e5e9576356b0d7ac218b2f5890c33a53718b06f17ab186783db1eb085ed3b07b58d110af17b2d6c5b12918b597b0cb98b66d1118b6244fc9b93516d6b4e957c91)
(br 34
(k 8 15 0x8b9a72ea0eac08719a72c25d47907b059cf76bc31d170d8b6a4d5cd63c26a488316508de2051733c035966b38a11ec888c0812456d813349b17228448856ca393607f1bca11e4d50b193b28e5b45b57526afa8e257a4609f9aab5831d6b244316da96b6c41aac59672ea30e057355832ea3c862db104edb562d672da48bea30e4d41021e5755b45ec2842d6e689d9c6d189b6d58b17b05aca13542f6a39d2da848c7b1c6baac6f0abe1b16d4ca8362b19ad6d4cabc236a654134625af784354d8ac6c081e4b1bc2baa6e11a3162eab184387b37ca110211a17a17a188e2205b109d95e246b18624ad8624af48d8b1ad0b2312b08468bd1891758d4ed670eeb2e2c66389d95f6356b244354c184ed836b41112c2d6b0626816135d3b60c8d1e555)
(k 8 14 0x3122041d5811752ae3c8c58f58a38354b359daf2bc316678b395efa9cd48c1367b9891c318eb5832e3d8719aab1aeaaf86257b06d4d56041eaea9b8ba8ba8ea2042d6c39751e415e62d890c71896356b2455506d43ddaf63c16d63d9526a444af48c6546b4da995195195354af5ed37059a2e0a133c306625670c9ace60c5845d5cf66c302b1835b06d7a8e57a460cb9af835754dc36ab68b68c5b62362188b196d246010d8b062daba8f619b5b4312b6b168babefa82bed8ac632e26e64d8b6043262c291ada9a8b68b593724419eaf8316b1abec1b6216d48c65d37605b573460cba832e6bb069d848c8bace39a57d6b62c2d6c38c996b2c2c19757e4276c7869a8e55c61cc5ace32eb582be9193b58c186c9961312b38da9bd5adf92446b4444caad65d5b155425)))
(br 54
(br 178
(k 7 11 0x1371810b330c4ed5f4d460d6b0c589fb466c5811cd0f212430c60467a3257c716a46bcb1854d371b54658163c784c09415ad750c58d7b6239a12438b02c7b1213f1ae39a5cb022a63122a656cd69fd39ac0a2e8c8c49b157d11)
(br 210
(k 8 12 0x26a444504faaea04ed9b7d411ac7b5a9182f4595056106bb3e3465ad3b1fd2c226eddb16c48888d4aea16b4ec11a48c5916b2858b6242764dce90af2c60cf1ae46a4605991a6783a87131d415845ac35eb5a760bd2bd8b62448c6a5350e30a0ada58cc715f2466b97abab92248584810b08712f4590918e2306ba826e9196b62d896ec2eacf8bda7635a17a1654158c8318b1614d45c82f42cdad0d48106383dd5f30d350e90e323c4ecb32f4710642364fc24d632f418e35d2326a13609e4797a3a8669d517a468504af89d9632cccf1c419e4ecb19662be6b90224b620508c5b623a8d4a6aba8cd84ed9b13b63cd7ba26b434c35c7b18b34e5acc309d8678d72358f6b523063dad7c416f6b58f7554158479)
(k 7 12 0xc0ac2da8c09355d409b2cd2308f13718659b020c7a6ec09d21662e45b5f50598e29b941584316246c0b6209191963c4656b6041232858162419751cc7baa1720d348c618e2c0b62ee809b48d81141246d88e2123604a12f5750b0900aead482ccc58e2635b10b0b5a0c31192cc716c5814d445)))
(br 222
(br 210
(k 7 11 0x2cc698a11891a6388ea3343a426e9a9ad5847d1ad18b6248891a2ea09d97f4dd652ead48445d10bd9872349ab923a2b58445dd18b222e8b4e0bdb92cdb5ab08f21d20246bfb5ea4891a22e8873d23282e4ac2165035c4f39e0c8ea268268753345048d62491)
(br 178
(k 7 12 0x18909f8d51d234663d571f581054d5715709b56d176042ae0fa8bb02ba848855c716058946411e1aa49b5e29c45c9d9d21531f462c18b69daf336bd8c5afed4866cc32ea0d398b35b048fa6ab029a83a42458962c17b6bcc59aa2b60de3cd8b3a48c856db17358163d371832ea0b1b2ed8b1e04ece962da95ad41)
(k 8 14 0xbf8d56b4584d489a8fa87a0fab1691941835b15d408d3a5c10c5935584910e92ea0c7ade74975505c906111a2aa4083e8751610f8afe3e8b20fa234611112043a448d112458b0136668ea2c83e88d184444810d51d20b348caaa2248ac6d8b2a1412447d5c912328223288b6207358b2dae48babab121cf26ad689abea312e68ca8da8b0b2aa38da99563c5840a16b45d355350d794232a7481633a4cd654122669aaa38ba8a998e1426aa6afa86254718963dcd4dc174d69b50bf9aa0a9afed6ac29a8c78c3be260c625af65461ca396737e1661225799e09b6bc3e25b5d126ee186259526af3afefa87d475183091382e8989355cd48c1362ccba83c89138288a6a0b94445081758922248b2a8cb021dd09ba320c366c5fd2358488a6ac098913718148c6383d2220c7b36c08ba2016c427e48df5605355d5e5)))
(br 40
(k 8 13 0xca855d953a4ba851cb59d2e08c68e887491134a2eaa0b92caa923aa32a5fc5fc62d954dc6944dc9dacaaf9d215f5941bf48c184b9785955d5a90d68621cf13b775a50a0adad68f21a56b4306ca833cb3091b2a2cbaae88ca9236a49158435a2e81572cd112eab28fa4120a9b5a6799558428454d3504db2678595354baa4626a5950a8654d69cd2cd611955d5376046546a5650f8b2a794585a50309365ac88aca6189a9cd0caaeaf28bab4a1c95d54117557ccf0408c21611d2d485091b31ac49220d34dd810f41ec65575028448b2aa09a62e8d29953122ca654625cd1896958f0a72dc1d43e854d8b29c5d4c48750d28f6ca84d9aa598229429182858957c625553362d055dc160456d892a62c65b9350d2aea1752c2cab022de5d5891952c233e25d8902a8fa23c5d46a942c096e3029aa6e31a0b29a562c9da22276a3b12af8654698d560cba89dace7a45d4584bab2a62547505f5)
(k 8 12 0xca85bd57354655750a0b2aa48ca8d5030b2aa4b8231e4dcaf8ca9650b2a6f049aa2d626ecaaead487b8d2b524ec62d751552820b2e784098ecab6217f1ad1b1655a54dc35a5d4cab62aa834db11a50c7adad68f218b30ed29b12454158435a65463d651d50f365435ac7aca6a8d6995584654b29e928ef0a6e0a9b1eda9ad111595196042b66b8ba9c11870bfaa69bb020b646c75b125089d94e195794d2bd23626546942459560c1c446c916243762ccd2b128c858d812fe17a655754dc1c15b47593b6255f51c68cb0851cb3048b1250a320d2b164ed8957d1115f1635fc3cc5fd6128c189316b396346c2ce6198115f2fec59564ecb30e4b2a2fe5d581195624a10c59564eca748df5)))))
(br 192
(br 177
(k 7 13 0xb0b2a548bd0d1aea6c46d08b0d54ec4ec2dc3f6d431e6b92e30d8706d5b1008a38baad09aa5e804528438b426aa928c87593b06392e12f26c12f5eca99366693b30d110deb6618e4b826d491526196e0f316e355491752a45eb421c11a55bda30a9654175655490b3382549bea3a6e17b51ca98da9495ac52431ed894969433ca9b6ac3830c4897519e5fd490eaaea2fe35e56df5584a965523)
(br 171
(k 8 16 0x18959427cc68a9ade08b61ca1aca6c405922c61c710c31e417462c51cb31c422e336a39164fc7d5b4b7b7a18b1e5a13543eac58b59534fc336cf89750d754d436a3a9751f50da99b4fcc3b426aa920d1b4ac4811e4d9a6594d50d51f4684c68da9a5624a11111117d49109f18e13e61cc306a9420ba07f68c8726cd31c4bd0a3ada2845d41ae584656f4a90b2a2214319f186c5a6aba8da1420d1942ba8da5e8c78a9a6a276b38ba9891c144565143116306ad8eb08b1d656d610d1a222f49aacaf681aab2a6a2b6c7adac39ce18b26c24ceb075b1656cca9e609b09b5d4d504daf618323c49ab6699ce1be26ac3a760b2b664985ea22222354b78478b35841d660d8b5d53530d37)
(k 7 10 0x2a69a8a116108732a6b9522ca6c4ba8ad9ae36850868d751b4bd024cab1163120bd1d49726cd505d02e93605d26d5b24c56c8b34c26a316b091616e4d9aec386bcd50d09aad181955acd551d670698d5524694bd56c36a5e8590bd26c61cb5a6aa9a320369363a426ac5aea585530888d3594595ad0a99a65483125bbce3acbd56d37)))
(br 186
(br 177
(br 164
(k 6 8 0x1f459601123282dc8caba21416945ada90fa8ea282b28c2f087d4750c6a825ac764fa8626a8b38509be5fd957247d42ce5fd2306f97f7c4fab9216148dd9654a9)
(br 234
(k 8 12 0xf08d086119119ae4b2a1861d41662bea1b46b2835c53c1a335956c40da644c6b9206d63c6112f0d0b5eaf8352fa9a157de10d48e49a91c49b185a3038c4994326c1c4b357c13636a82165164408713420dcb46af9230715046d0640490cd16474bb21b4764368e24d8c2d897a24632210248c26c65172d88da68437265cc8a822e868465cc5b62fa8ea0684a109b50d5f68c05926c644a11b5412f419e5086b8a71425b851d4126e6f87c435c6564448cc8bb232226e979536845d14715348ccd654a9)
(k 7 12 0x2f6af8afb46504346c88c2f08644d0abe04d8e218e28e2494236a823b248c6855f5adc9019a4d85ac492c4650c1bea2bee88b2ec8aa8a389757da102dc9195e29c48c9b764695a11c46848106cda33a2af8b5a4609b2c426c715046d6c463c63cbdb221d9644d08ba066cc5a22d89a17d47516719a7344dca09a183448c335374441cede83222e9ced0942ca81af284a19b1061942d0abed1830da15ac13618f644a11b5412f4a9)))
(br 141
(k 7 10 0x1e40d555d6b2daa48ab86cc30b5ea385bd535b42daa385d065cc1adaa38ea28e28e63c63e0d55c63cb6aa6ca95228e54c14323d8f67c51c5bd535b431eabb165ea822a60c7b5e18f51d61754a9054c40871685c90479ae5497a2a633e166bfacea482f55b62d23)
(k 8 13 0x2823429b8668c31d618e32abd8d98fa8ea17473c5ec97655fd2a42d6d198f0b78d0abeb5830d5f5edb31870508b35ed5f26ed497a06b8923a8d519572435eca952a4a260cdaa618f17a47af6d78408408f20ca31e66dd517a54a8631ec385ec5256b6bc2cd670b5a9289a320b30a963c2cc3c8a922d431533ac22e63cbd1174d56b57d6d1531c91556c58f1d614126f0683ad8905d32ac89422aa4dd1113730663dd52a43acad9f5061a8231e9b8da5e8618a130e097645430e49b145d190a11c96a41a636b629ba6ac581661f469a6a2b661c0d754d352928c86a4d0a6a0b36843e8b10b32045ac612f55f78435c5e8adb0e0dc96b35d3509b16b35cbd57ca95b44d432a6b95226a35c6d05d18f68cbd06f469a6aca95361c54c64456ca9b629aa3213556c3226c53554d3762d3f)))
(k 6 9 0x57cbd3a411a245a13541a568cc3826ca94fcbd246b08142249aa2222c6163245111632dcd557c166b386a854b2ab1a46a4846859da109131eb580d6d8b1e09163cc39a5685632f555))))))
(br 102
(br 117
(k 8 11 0x3c96306faa62a69f83a5475ec9b0caac213f6558117a2aca914714727e1494fd8921c29cae8cb136b196e1535d4574a99562c64eca996e8c82455d15d23427d6508b2ea1a54fcae91a594ab18d2ea5882cd5d010245922aeb4a1521362a5635d4bd57c2f6468469756445d427e5b8b193f234bf5a411a1af23c1e58b16110a459362fcb74dc0f246aaa798b59110224b358446511088947664ae9633a48d1471475d432c234b35842c687a2254811a27c790748ea4597e08d554cb2dcc3)
(br 157
(br 174
(k 8 13 0x1951e62f451c1e2b3a466a8678788e31d25e8a3827cf748c1ee91b462221ee91b1a6aabe31e1873a4f106fa8e878c487987b90a6aa461692e4166919e63c4166aa8c3147354889be18f5542aaa39aa718a39871474dc87862547554e95ec30c0d52cc718e91e41867491617e2040b26a972186749ee4f85e8f10f117a2c85cb1a17a42956af91a1550bd57ce91e663c15f3a4c3020d7b554106755b10c9ae2cc98957cd551c2f43165557b063d8b6655f17b19957cf118f3120bb63d7b3ccd548c48c35434a7baf6afa224d869c9b15517e2465548f22422c5f85b46526c2fcaf8af916449e208d1026b9e602c84dc59224c323463c184af09b93ed18624bda6e555611550b1acaaf9366a81711955f224bd3a4b7)
(br 180
(k 7 11 0x2bc6f8f733c798798e30d417e167172469c637ccf1e60579c637ccf1e6ec90a08d2a438cbd5842be618f31ee0bf3dcb70c4b62346b68bd96d754aaa8e0b6afe60cee9896d43cc7ba4622816b6d58717e30ca10b1ad67186b8bf07d26c61c17e5bb464484d9427b97a30e56caa86c5191b16242f6d8baa1e2154112d89630743dc4597ada8b5879362aaa8e09b2242be448bf3dcb75c4d5)
(br 171
(k 7 11 0x7b99e04699e08d3dc6543ab02619be2c2719521aa31e71819eb19c63dd8108d1d2302302b59aa7897a0850e930c7991a08d3a430d872f46a826e88b2a34a5e8232b1a8e6ab0214730c5e8cab1202ccf121ecd95f68c43d953556d08559599)
(k 8 13 0x469d2918748e316637d5515515537c71b1a0a389b30ce90cf17e63c33c5f9666a9e236217b6c43a5a52daa48232235470592dcd508c87491a57874846c3a48b224d526db15c42345e8ca83c49b17a5b9aa1862f4654bd8ca8f71d25b813644b2a919aab682be51da35b46c42c5877546c47481125e96e6ab6a0719aa8cb2ab88718ca98748c1623dcd516d14907d1648d17a7496eb2b321861365e82c454b2a2f5610bd171152caa221222842885b8c319551c2dc798b107926c51ca15c5bd14316e2441be8c94230e3a47b94714948c9b224d56040df444b1035b623cc3cd612224687197a0f72dc2dd6d1110f72dd711d90a13dc7197a19e3dc7986fa221ae3dcb7524d563563))))
(br 177
(br 121
(k 7 12 0x2460c334c7b11616b5a4aa8b08d52d617b1e45ecb6972aea464695e1ae17b286469664885881fcb16541ec28e439166a85a45c56b354caa8650897947069a6e28e28e6aad2d189b955035c578f628e379aa0af17c3a46a91246a460a39a69b9550b69aa919160919d2468509471492f6919aa59b2a08f16e9b82de69965234172b68c797f1472cd7b355235749b)
(br 116
(k 7 11 0x46815b23c9b63cb5857c9b10f26e5784d9a32d659a8e3d888859a8e43835d47050a22439232f411a4d83c80b23d8c2468aa84482cacf91ec3a4630e5755f26cd50bd0ea2345747908d15f57491444b70a11372dc22c5f856d3712f2d651c892bc8d0b896e17b6d4baa8e1535fc5c45bade1475ecc5abe16e04516d484285715bc8f0604b88eab797eca831d5f02b96f2b63a8d495b2348f61d2326cc3)
(br 111
(k 6 10 0x1672a54705ad3f15e2be31e5d4d726c2342ba5ad5f2842f69b8346d0af6af93659a8e6a81715ad430b3162a38d62a61aa43cafa8e3d91b33c46c2cc06c9b2a68896b11101bd5f26cd517b26e57c4dcafbca5996751cc3)
(br 113
(k 7 10 0x1ae04d9426982696647857c2c4bd154a3a5e15232a1a62a4bd28434c5484bca9942408af9624785383e95208d5548f58431a588bd0509023f82456b0de172408408b97641724086f5848d2142865084694363c2b611ebd9a6235470baa8e1a6aa82c4598f628651c8b57d6b354cf)
(k 8 15 0xc784d8de136204508508875ac7b48c1eccf05c91a17e1a157c63d6968c1bc5bb0e0c71f448c5f8aab1e2caba25e2be5b8bd8ae8fa2bac7a462baa385b82f6ae8de57d231a32baa397a07b48cc72240a3abed18378b296ec38b20a38f630da30b7246c397a524910872e49b0439961ec1ed430978de50c51c51cc30bfb92342ccaba0dec3abe4d819b51c9b21c05f5ac8f18614351c919363d9a6509aa14e12229c8d05ed712d614e5b99eba89798f15f286574a48c711b30215f68cc39955c457c30e8d9aea4824981574592dc594c3831e47ab6ca8c397f2bea48c097b1492caafaba918a385502a8f61d4b706543a96e48cd726cb116d0c30b68ca15d124c08b1164b70665872bab285b48f6552326c9105d4cf1bc43865465a8e07b35c63a4624651c51d6b30d1902531e0bd8deca83295f5752326ca1354f1)))))
(br 182
(br 106
(br 145
(k 7 10 0x2ba5a44f823cd32441d2ad95326c684ca84faea28eb4827cb91e23cd5d0f72ea5bc26c4485589f2e4788f3575d116c3a4c381a626d1b3a5950b49362285a49b0893dc7497a1ae1e469836ac5abe4d823462c9b2e4f308908926cf15758f0f115d3ccb3)
(k 8 15 0x11e0fe4f86a0b2575750bfabe302a48c0ae2f282499515f0bd5a5e52242be45c57cdf16457c8b97a2aea48cc94915f575b532a4884881c68c86a3c833c57c6b55c54c57c3cd6945cba9656248d8b215633c978244cf25ec3874a2e5e856c624c6abe9fae211221457cb49a630e5a4352eaabe4dabac786447f0c3aba468a484fcbaa926f8f14645c445c9faae2aeba88b827c6f2ea9fabaafad608f1ee346ae8fe06f5745ed9923435c4694364468c2ae6558f2c42ccab8b960416770d9937c78a32167166718b39be05748d2bc5d4ab34ce943c08766d570df3129f8c19d557409b13ead9be5741ee4497abaabe1b31ee1666f8f22447c44282c4df5d40b35ecdf754590b10e31ee65da32f42f6daabab4a8e2360bd2ba4885c4ae93644b1e2922f48715330e14763d690bf14326d5f3dc0bd21d0f0870ba8c3b329f95d63d5f3a4b7))
(k 8 12 0x2465e8588b594730cdf10f0c3ad2af9c62d2798b483508111aee816923451ca91221a9c65e8ae90f0f348d950b59be38c48d811991256562427c428650478851fc619e20598b23f8d33cc1be54845d8f246cc9622d22d27981c640baa07930c79aba108ea152054cd72dcf1204332524f12c5950a90a38b4b1eaf857d472a42a6694a904790a32902718146679027897aba85955f1233cc5ac225470b2ade19b59413eadb0e2cab7a42918a4891acaaf9862a656c1a55952157c7984d85bd532b6908246b2a42af9863a842816e90b525d5f515f11b48c48c28eaf92326d751b428e30d5f1470ad95346c9b48c892f4e9))
(br 137
(k 8 12 0xb58b585756b28eaa83165ad5757dd116c51c55d551991a9316aeabec78c7834cafabaa3a6e15d2f416b31eaf9aa4f854d5d15d554b495f33cd70ab92f15d242a985992157c57c5592f63c2ea2355f149464a1ad60cb5bcb487b8aeaeaaf94351c30261c8b0c3b025a4b118717a2beae8594b496290b1e2be176aa862c8b2fd372dcd53c434c2055d15d0d4204850afaaeba851c35169214b11532be11954c5755f63c2bac7869a42b584782848f050aaa4db1218f5a5190ccaea352aeabea39aa0d363c465532be2a657c8115315d2d2229215ac0af625690479a6c086a8ca8bd2a57551ccf38c57c2bebd88c95f56d1706346b55ca981acc595b3555f30c54caf99e31215d55462d5f09b31650c31d5b45cd515308f0d52855b33d8f034ca48afaba378598af1ec4641ecbaabe4f9aa0d356c2ead7aa657ccf0bf08f13eab95330d6b09f0cc97527d4909b13e588c185d5832d68c9860cf57d5d444df)
(k 6 9 0x3c86d5941e66788a24650c3c47996e3a87185a5233cc7896216b244695892d211957523048a2e0914647b38c48ce92f40af1d2ad95348c09b16422c911127896e50c51c26c89051c9b1e451ca138c5acdf464d5))))))
(br 92
(br 106
(br 174
(br 70
(k 7 10 0x22c718593aa4440f4654594ec1649191158c1e43cd231a93421446845d4d44d41e5f10c4634b09354442517b2d263431a2f62f6e8b422c81712cc5d0c5b50919e15ec3056d655630910b330448c5b5b55a53b2146a42458916b5a426ebd95f2d602e982c49a94d53b17b1115c448da958d65)
(k 8 11 0x834ec24d6368c4458d03dd23604166498872156d1233e25b4724b8b1a26e1e139a9db52b286bc63ce31be878d4abe2e235ac086bce31be89a6e2386bc6f8e744c6a4458af4ec7f4d46bc62cf72761265fc4589db52b1862c8f02c8aa634a107719515f24c5958cd30499af2842bcb297b16557d3b0af0755ec2fe3b83a4776a55f58c9b0f423c154c69420f310e31a3d9420390748f6b68b249ac6122126b18c58634f74ec126b883db42b1abe13e13e3c89106ba8e1ee918ca282122d093b2156d1fc0933dc7186349f6bca10df2cc5a4ca8b29b51d9182cab4e0f64458d4ec28457ca09d23421235ecb6b022c89d8e313b1e437ca10b6b023a966b193612360430250835c7f37c1a11e49f38d1318709b3053b4d45d))
(br 144
(k 7 15 0x1874d42b69a96b050d475a436ab4827c61075142d48558936cd752caaf9ee1814d413569c9f5ece30af85a5470ecab0a18b30ec18150c598ea2845526ce744c09b39c3b0479e609b1423a4b38c7bb6268b291a2c8739662a8a382bd470ec33c4d8cb2d62ab6609913448c9b11a12330c5d4b4a8e2cddb16569d7b04d94235c5d4591f53425947d5713a424ca398739d5f1471755ac09b51d9530e738b884996b5d55f50d63)
(k 8 13 0x8906f8f21f4c315344d750c3aa60bb39d3f0f305ad8d3053b0df21e39cd755d814d411ab196d26a1a61121a630b620a134cc10d1abe5045049b1a6fc84982e9661e44dc68cb5abee48c115438c798d08f21be3cdb14657515f28604f57ca09ee28e8d8d6851dad465f90b3034c5d2856b069a86286794b38b209b1dc635af38c2becf89739c1416d5433cc930f334616b112f2846b6a42a8eb1ad210f1435a4d70daa8e9d850c9b13f1126982643a8164f71e62685d34c550a38d368cc3ada0c337c28eb782bd472ccf34656360571)))
(br 96
(br 154
(k 7 11 0x2383023085111c342604c31547502466b87588739c9f0510e70e4ab0448aa1ad181695650e4c31d44ec186c09be38c991b41667586b9ad05fb024dd5305752335c9f3cc2467988795f38ccf042ada32ab084989d942c489db021955d4ae82855d624575818242ba5d561049aea27650b12e69ce2e8739952da2e2c68578e31235b435c3688ca22276b2b120ea2769b873a46b089b842ada2464dc719654ed715748d)
(k 8 16 0x1a6234afa4611911ab4834c756054712318116d302b4a8eda8888798e748d6506f9861ae79879830d630f335d950da4c87983ccd733c5d039ce32ca4c8618558930242846b8798121e8738a392330c6d1d433c738ba69848cb29321e62e9361a944cb181f4317941ce75873ac642848d7b1894640729b9d50678e71dc317943a459831215950a3a262d632ed0869ac2b18a3923071a8ed6ada1d226c7987188b0278aa35c770da18be21692da1d58f0e70f335d237541d227638cb339c851230e757d116940da17b48d9516b0e748da958c9daca46aba2d22d2af8798c326c0ae9863aada0bf264594cf1ce08b2ca4c87530d6334c3cc42848de57d41362155f6d458c9d891beab28758a9a1e4dc2da58d5f6d58d163093246b2ad246ae209f1744686f9861a673824646986b684c88d069932234cf09911a618e758d21))
(k 8 11 0x8d28226a6380a3ae2e79814dc5754158cd33cc0a3b02b88136a387618732a4d8aa9084993727e11a5d426446b2aa3aba69813e2d84e56d3023dab607f264bb2766b9ce13b4dc5d44cabe1370b795f48d211d44c8aa0ee11e2de57d6328e3a83a8d693512358cc71b49b12317517e5bc5d55f049b9e0931d42fc996053715f15f5c4d6847b2aa3ac614723c54caf97128e28e4d42a8da4d88d8bf12157c935b4d3121091aca246b68a3a723a85f89c92123c4845f95f58c93234c3)))
(br 72
(br 117
(k 7 11 0x2ba29211aae8b109f8792ccab3042762dd5d0b184f8b72fee8abaaf89c862d8913b7455d55428eae862d5d57c5755532cbd1370b3316304cb0b498209fa6a749393c4d73cc1632dc3aa6e2be11a5242cd35304df0aa9391821025ea5e08d26a21ee99665554732cc3)
(br 157
(br 106
(br 174
(k 8 12 0x3f81748b2dc5916d3022bd3515f16b11a2dd8d0c09162bd3535c60432ad198d5ec664c6abe4d4a11351160359169a93e09e15445abe0a11162bd8f0af4d4bf1810b62da57d6335c9b15f2d62aa2846ba6a15615f26c931555ac2846ba8e1991e457a6a2c89b98b18b69c4d43f89b95f24d8d0bd95f26c605351351f4a116d26a182af9ae4f9be2ca0c5936918c7ad2bd86b85a58f26d6d02bd6b2f6919374d4f318f26a31e31e5b93561c2345b85b9ae878c084d4a3986bda6e08d655551652daaf9d208f15526e4f93657c2be4d9262be2be3b2da860aaa5e89b869c7957c9f2dc5ec26cbdaaa34e5ecc4abea38b686bd7b55458c428b1b1a5555f5ace3)
(k 7 12 0x2be5b5f532a2aa2be554e32f56316d1551c65eaae28e3320b7555d11c4c780715542c5651659909b3ea5e861c5fd7b5b42da5b8468d896ecab1aa4ac60b6b1a7b85b58d2f426ab2851c9a8a22256d665573c41ae0bf595370f73c5350f12f403a4b743c918891659909b1230e94dcb752438cbd58d8104f97b31217e23651c468b26d56d6645eca18f11c61572fc17e26d630c797e229ee38c10a5b9476d56d2f569))
(br 111
(k 5 8 0x1352aa57d5d30c654c08ab0930a127ccf08c95f166b182649b11aae82f69b95f5753530cc1)
(k 8 14 0xbd2d65a45944f8204931fc2eca955c16e2a44d4b5aba4c9162da2daca8aeb16232aaa3611b554b48ae9810bd1ac57455d8108c26aaeb520461a957d5d7649918104368c236aa95d246c68ae9654d40af5ed5d2d25940391a11a2bc8500862788a3889a81ad7b5748d08b08b13c438438f61dc554b28e7981694258d626932d896628413e618c08b6ad25e81ac5789f5742d6aba322dab49e60269860c3b32b1aca0c32a44d43ddb155d81045883136cb93518757d5d264f1065461d651659906196e5b54903dd3530d5712321e21eabb0205faaa57cc31e6ae9d26b8aa846ad232a574174644c0acaf693211e2cc2c51b05988515d0d638b5a57b623022beae85555d6240716b55d2bc5945b55d2d28d8575a91a13b24c85ed5d15d6a451cae8af605b116d2aab0ac65e82355d1692ca11e07d234932caaf82355d554bd304e3)))
(br 137
(br 120
(k 7 12 0x594588c714715328e5ba721162d2574a10a9947164d715331e1964682ed371532b62ba2baa9b5e508a9b162a6aa96ebd8658d71871545bc2dc5ac8758cc39160bd3323422ddd155455d6518b2826c5693dd5f04793617a17a65b1616e0b2469aeb6831ca1054d212dcd750cd5)
(k 8 13 0x13530c09f55c6b2422aec097a16b2f49b835c4d94955d5f1871b52c25955f0072edb7ac89875552109b142c080deaf850c9b1892854730e17eb5a420cda86af836ac4b46a3b32b49aa22e1622342849f33c1263a88d15526e0ea43d534d4c307b13530c1262c97e2ba12624863b6a1351a673c4936a1a6c08ba2862ba9a8fa50856c9f07f1432aa30250926a982ae50d7b1ac1aca195556d170750af8fa509864d9aa6f8978b10aa8ba15d5548d33c12c1bcd70d722c0feaf9a62ba4bc57c8f3044bc5fcb6887b02a38504af91e15d57c7d189285b50d32362d66cdf516b1aeecaca2ba1895756b2f60a9b1ebd857d5d5add1554cf2f42ae5e9210b2abe0d097a755af316b6aba0ba0b5aaabda42604316aa8a0ada2aabd82dd7b09355c3ea378d751d5f575d11812ba15d2dc5549b1745548d08f0bd62d6d12c55c24d810b59a626ebda420af8af8fa6f45966451d215a5b3354e3))
(br 107
(br 192
(k 8 12 0xdf15d4fc4d456cb193626a26cf748c8784fd950ea32a2e92321e13f2467b8df4d451c27c59d6548c1d46aad20c35a4df0cf38d5d3042d6a389aa7e28eb492306cd6918b1875accf464879c65e854cb706199566416ebfa92022b3258a7207b09930cd30c31aa4d861d5b2dd2148ce913515d48c5ad470458c31942bab18b235a59413f575bd3429a89ad882465b98674856c7b14722c5745d05bb0e5743eada10f54c15d5ad9b51c33661d5d2d69fa6a0cf61d43354f1)
(k 8 13 0xd2be2ae8c39910ae9436f5b1594990cc99530eb28d2851cc357d5d4e42467982fd2312334c51d5f30ce907b9862aaca8ca8ca95f19548d8d524232798af99e1e661aba60854c9b19502a962b28b224643c459d22ca63462c90ad22de16b575a10e91c65bba22ca28e754b2abad4abe16966416ec3a42a19aa31e584908a096b5a42dc50ccf38cbd18f24657448ca3b2a28e48cae9e61872be9194730c1875a56116516915f3661aac228e9c9c65e89a8246b1a92c689194916312363d8766427c5b8798df16427c8d17a06a2f4450de8ba32aba0df45c37dd50a398f31aeaaba1d563cc38b18b1b667197ab49aa0b5a3651cc304fd3511b1230fa1bd6b2f58d091b0eb49ee17a162679c61660b313eaea4624651d693ccc10a1841a8e6a8a3986186c384f8b115d3542baa3986af90f15b2be2dc16532acc9493c490ac61950c3ab6b290888acc9214e5233a56d))
(k 8 14 0x26ca109196ecb850897936bd8c685fca10d097ac5ad2af859cd49662ba28e598a39552ca4c88d57c3024c9521211815745911a0592844685092305911a5b936bd8aa85b97e15d684b48b72840f71bda116e4bc91936af9aa788698699aa7989b856d956044dca3aba1a6167234bf15f23651c9b354df07511a2464dc26c9b91613725e2bc775ec1366956f0bb2b62bd3725e6396e24608d6655509796e30e91aca0c72dca3abaaf818e165832a657cb72221816649084849913422cbf48c26c578c08af32a2ca8e699d225e57c3882dc6f58c332b4b162be2365face169354f314711a0b1a464d815e358b19369183ea36c58448bf59cd53c451c26cd537c51c28e22c8f0b193922cbf15b13e5bc16e47962638b19aa9189a8aea8e18748461d3904597e8b94734c45c9c86f9632c4c715d3555f3a56d)))))
(br 62
(br 117
(k 8 11 0x1954e432a5481bc8168432a54a8e0872c420449047162376548ba9aaea0a1aea4e4d71967982bc205390a91474d57532cc315f0b6943504f302c4b74dcc709a88d57c1354dc7531cc33a411a598aa83a88d22cb708c89b08735c6d2c44dc4642355535c554cb3cc26a1c4a701255d26a4696610e2ba2c53516e30e4d42bd5d234d739c2842321269a8ea0f24696616e1353a4978ea638469966198228e26c20460a6a0a1136b196e0b76042ea305b35b5871612eaa082bae8abe0c69a157d5d5542ba5d55f12f554cb44414725ccb30cbd)
(br 157
(br 180
(k 7 12 0x1712343a8aeb4a1c639d6530455451c589c637c62d4304daaabd8b096557415563c60cbfa8e6f8c58aab0ea1839c891e2bdae26a8548d596339c1412bccf38c2f4c10cdb463d2724cc82c5e16b4bd06f8e321413639c891625eb6a6aada07199e5e8738e35842f468c2ddb1594c100f751c61b46d68d6b6a35ab297a2f61476bd435c45ed5d35581)
(br 174
(k 8 13 0x468b72bc2245084698208d3046b4af38c26a578e30a1304f133c26e57c8d0af99e2aa11aaf9860a3966469ce609be044ac222209b225613dc7197a1411ce4f8b716d13e136448a12f45b426d5f19518f13ede8c21861dc5e912469d2186174284bd13615f17439cbd2dc30ed28386f2ae2595351230f10af48da55b41bc2f45b4c326d5f234c135c2824dce918d1e2654aaaf616e2aed4abe1716a4c0a6a0d75b45546c4c0855654106b8abe1236f4449955b49b1812be32abd86058d32a2a839c8932ab696e2f631e326cc8c5b1ab89bd0225992f56d1f518222439d8b1c63165083c49198210e449aec0a6a328584e307196e1a95b4de8d3b5a635352bc2be4d57109a9a9634caaf60df22457d3532ab6936428654d189b3a45ac4dcb75ec48d5f0c08d4bc2de860444c12d6862da973535594d5)
(k 8 14 0xe31be0b8abe5e8c196d5242dca18b68b696e23437d19525950bd0c191aa4b4a16b2f55558c0738e36956d16b554bd0d0afe5ac2145e9a15b53555c09f30cd50b315e678195304d708cb2a6aa461a363c68d470d7035d8f26c31a4491a6ab6a0c699935519655710d704d949654c11710dca465c58d1b5119136cab326aada17a6547441aa8cb2accaaab186c4bd0d097a505991356546849a86e4c39ae30463c5fccaa8e30e9a9aaccadaab9e208c92323c9788c8bda6e6f9aa0b117a678ca8a3ae21195c428bea14925c65547304d52bc1aa8c96b0970e96d58705ba461aa8cb62232c68cb8748e761c6fa1e6b8878cf1191d26f848d7b1371ee5b85c5951e62e2524df464d530c1c639c595871ee2ca1d2305a57a4bd06196208c912498d199551cd5152165354684d296561cbd6642da26e6f98735437c6bc3cc78966284d530c584788c39aa32e444b0830d0f26cc135d3555d81)))
(br 137
(br 120
(k 7 13 0x1751522341630de1756e458a8e1952358f56cd739c5546582a657d57242f2b7e37e448a108914216616650b6649861d8115f48446c592ba1360d61d4588896fc2350f0bd2ba508de10f2cc31ca124d8f05a51930c1bc589ae1ae2be464c32cc57ccb51c0c322c215932cc2accb1492be50ca15acd5)
(br 96
(k 7 11 0x15319e11a61846c4d46b28457c9b35421c57c9303690e24cb10a71966784651103a94223443c9b24c554af93710f54d3530cdf12f11a2be234979812f45a4b10afaba15f26eaea6a12611e55846c9309326cb72f426a4984d48f2ac8b3541350a31265e8baa9824cbd3540964796215d2f48d33ce3029d534d40bab329a94216324c4d45b38d5b03896630654c5b4c5abe7195631656c2429a8e204d58b5b4e313535c8d05855b35cb722ce7)
(br 94
(k 7 10 0x2aeb6abaaf9363025085744d5752842a56d3026b8049685752844e4678ba850575272679022c56d05499e1633551902dca135537604e304d4a15d45785bc285754d4194b722c2ba4e425c44856c8b2a57535c1c62bd5b33c2c4d55b468c2855d05b82255d4d4d54dc24263d532ae16e35c6789630d87604e7)
(k 8 16 0x57d931624f80af90f1bc9aaf64f8931ac8d8892cc087574588ea64c9b1432be2beae85ad192bea48ae84dd53605352841164f8cb05ba8e2daaf9361561752da22d5f26c891951695ec2a6aea6a4dc50d410d0aba5d55f284f704491611a21e06b62c8b1e4b308b09f05509cb70909692dc4596210e1d416e3c8b215b2dc8b2249b09b0578f604e2b6218218f22ba56caf26c9f1350f628e684c39365982a6c595b4d48b284e71471656046057505b9362ae4dc9f484664d08c09a15ec5d56d5743425d44dd814843422feccb7a5b451c9bb02aea6a3024d426c9aa425885b85b8d0abeae82a64dd8157535284e3))))
(br 107
(br 192
(k 8 15 0xb65b85859b2a69aa7e13654c4ba8627234ab0822cb730450cd55a40892bcb1ac216228426c5d952ba82dc2c65885b8f24dada4d4d518216e354f309b1524d4f70cfaea2b6c38b58fe242136bf89f2dce948c59c65cb6ab60ca96ead9d20b196e2ba9a9ce9f8ae861d8b136336718df4d55343c08b30c750c11c65e89a8b18b18ba5082c8f228651c30d8b09f5acdf16b2ae799aa8c81524f9ce1d226a6098615d054aea4f9ce09a9422ae54aea678ba1d21366084856d18750c186ab8cd98754d355d4b1056ca9a464d8b8860891912a4a320c3a7eae85ad3f55c1161792119b21e43aa69a84d8cf1355ad43354f1)
(br 177
(br 202
(k 7 11 0x111464a495d0cca925749b0a4a32242a194211966443d212c40b10cf0ba33258952ba9395b415330d751751475c427e44a926aa327880c479ae25849c887879a464d839c8b2dca182844698616b13cb6a928c9821472464b8af1231fc21e9193628e48cb714150ce9)
(k 8 13 0x609ce16526c459d21d2d296e08d30418728454d8b5c4d546475c7383cc73a8231ab58678e761db30e9081152788df19b5ac8750c21e48c9b1163cc48cb29ce2923a45eb4a0f732c5882845897a2466a8fe07717a5096e2224fc1bebaa8e17135ec5a464dabe34a5941823a8b89aabaa32282090b6ab89652ead98a090ea1b520d0aeaae8588e92eaa08c68af91eb583541626aad21aabaa820cf1cea188d82dc8f19e5da46c38354f15adb30798e71aa12339c51cd525d5d1750599361e4589aa08b17a4d8973a5410bb152b590e0df1022dcb5a361392346a8584bd182738af9ee0b761caf9d29186a87497a2de57c6fb06a3986b685881bc1bcbd22497035460aba112a092e28e1a5575232bc8d031ec990f48d5d065d2343d4126c25c3a46a9420e32ec2242c92e4684453f0c316d3554707baba91936af826c50aba0a12f5411e613f57ce304dabe5aca09d25b834a594c1574354f1465d1))
(br 96
(k 7 9 0x2cc6585991614730c31c5ea361ce5791e21e16e4e5231494641d41e4d28b32355d08d19e30c5bb0e51821cad9aa0754d4c311930e5e87989a9862385e84d4b0ab67383793530c22cf3234970f70df2a62be5b8ad8f748cd51232321232346aaba7985b90f30c9b)
(k 8 13 0x34210e65c211a92c42a68c8739520a90d4b16542c429211d351212c4342ca952738524a933c5d091873b1ec3818f6645956d954e42ec61d5b187594112595a90a92dd6109704db2e4484796207526c5d89088b90e45952ba84849c86858f0d6485752a41524789b2c24e4b138c1eca38a095213614121c90952b09ee5e8232a49355d43dd690bd194b28798df0378b628e598df1ac2ca5990e1e25a42465e891b2e329ee4d827c439361be5756909f2ba1bea4aea3c839c1e637c8f2259904f10e7886f84d8e32f5692c4d512328230e26c9f8af2dc292ba846c9f234c31352ca6a827c351751b4bd026cc316e908272dc9651648d1651b92ca4d9aa09c8922d863a422ae51c63b8223651c1d45b164246b0861a8e4b828e479ce5797a44826cb70d2aca1496955d23412352575354791230a09b963c524b390e788234cab7231eb286d1872f5392c4e9))))
(k 8 14 0x5541c97a2be4682f5752a42cc48c9b10f1420d8aeaf2b4216628446891936d4abe0baa92918caa8e1ac2bea490e8c8508a382845b9a957c6f15f4bc9b3dc5548c9e66a85485e96673843c9b04da6e166a3abe2ba8c851d192be0c6975525192841ac3c91b0d0abea39366a9be1be2462849b04da464dc48c8b2f605897616523d5b4dc32aad96f48cc72dc18d6d5712ca09b5c4bfaea16e2ca31d231712eaa3b52af9d21be1be16348caf8f11473cc6fb5e11616325eaf9ee3cc6fb166a83888717a11a9c89c8bd39c232a387537c2be1ad2308751c51c8795f37c79965354b3054aea4e428eaf8f304f28211a26c893c4d510f37ccb14905bc8f58d232be32622cf12ca15648c5b89a858c5da465b91e09f48c6a8979410610e258c4fa463a9366384d45d54757cdf3a56d)))))
(br 42
(br 192
(br 157
(k 8 14 0xcf61c26e7b80997c5bd59435c4dadac39aa0df3541b4c30a10d28da2f8c3b2e6b9822a4304ca8738c319e3558709a9861e258837c78a6a6a89a0388a13549b09ab0e6b8bacc81d23dcd530cb582cc4d4d530c1654d4e735d872f425e2fe4bd9530e1ce6f9aa1be17a6782d6a3ae2182a4873d872d61e86097a6a95e06a8b752450d71152ca891ad61762ca16e6a85b9cee7b0e6b8a39231955ec1d20e94dc87ae2524d52dc548d189b1e635c6fa3261ac610f2466a848cd5091b2a5958909b9233557b26c354748e70c4b5e59d230ddaca376326b1b2e36ab6b0e0c332658439d973126aa6e5b871830e6ba4660813e4daae0a123c6fa1e0b08c355cbdb5e62d3716b48cd50598af33c6b8c1050bda6a9e29aaba1ce58434a625653040af2cc1823dcb1b464d8e236a508d195b1af50d7103caf65b55d35569)
(br 137
(k 8 14 0xb5a92ab84d55343c1172857b1af26d371570ab8af23d8b0791326b89b9690478de1283589b96926c9f04f89626a37916509c60a39429b9ee0619429b823c5900f61991923c5926422c136498b2509c60e216423c4d9320b2509ce1e8908d0a920b327c242d9859a6e1ceb491926c710b4bba2924d5a10e68b18e3465a12d2248163655bd2d2909490f7634392845d0d518643c1864da6e2920caae9ee0933544d43699e7189a8a48b156ce730455c2655d0619429b858c1366aaae8c825a6e718ad88715b1b49a937087058c6d163684d31a13549b68c26c4589904d9320b1b424d9429baba061936478c5861ab645b0e7397a2ba304ba85d4d739c1425b855dd515328ecc9494645ad4312f3ca1536cc930b325e54d8f0a989baf6509432dc9b354f1)
(br 107
(k 8 15 0xb5a8e28ea49352ca2d66f85247938c878ad93529226a7ba4629228648c8c93e0ee11955da12d2149464a18f219626c232379161c9422e826a918a19ce464990f42467b82dc7557423256c751193554909a8ea0973ccc70f40836548c9322b632c3cc6a936508ba24608c93e798b656c2ba79936369822b61362dd3f09b50c136c38c396e0c39ce4d8b754d0f058c9934c1874849cab62fe43d53087b0eb19362d60b19321e8b25ba467484649a9420508a954d1926a1e82fe1b535174354608ea0cd97f7b535061bda8c932ae89a85b8a99ce9f86789a9cea185d9672a61a55d55b48d87054ada50c0d551d1917150cf318e13f2aef689f89faaebaa6ab59e216e1361325ba46022c5d284548b19328c90f38c03ab12508b593f15d51c9946411926a4c85d89b2855d48cf71432b64d463d6924612326434c9a942ae81ac9b03a8919351b49b23c2a41bca122d8739cbd)
(k 7 12 0x1be35451daf0918e23cc6f85e9aac58cb0224f13541473c4712f4b30ad9392fe5bd233a43c426c2dc21eb8a321a67b8165473cca135425eb884789b1a6b28508b79a626cd53a4091932699d20b8912748246699d24caca0d33a4750df1d218754c1362c85f51d710b29a69085fd2326ea49aa2680d33a5b534a3a81be60936b28da1361961422464d9aa78828e509a6738e92f563))))
(br 202
(br 120
(k 8 12 0x58912608226aebaa4c8354a11212922a443d1935c39c6aa2618639ceb06b8c122406f35c5383b9521a902b6aea2ba2b6575751a959444c7589b5ec0d71fc815b5390eb1ae1ae4c87582c4a935c9c8899321a88c83549b4ec2ea8c8e73ac0b7232ba9aa899422e85c439255c49524c10d73a45b45b5654e435426c9a875ae21aa2ae9cadaea82ccd713f2ba6aa920589029caca4482e244dd557416558c6955d26a1992ca44ada6b9d2112044adaccaca058ada6b99e9c8b286b89b224276bd96d3a4d51648d)
(br 96
(k 8 12 0x6b91303993234a264752841cc1cc990df1ae3ac7522406f8eb30c11e6b9ce448ea3b824c1ce3a4772c48904dceb11334c27d195240d727d190d72dd5d0d72262aaa1a423a86181be4daba9d8555210c30b739d5d44c9913413b20c89932136794136a495709b5753b0d50d53dc19e3b9c62761ace744c13e798e73aca11743ac618730c30722646b0eb1213542aa6b9e606fa421c89930c4d039d5d2723a821cc31cc39c9f92f1ac8905706192e1ae5886a0621130b735d492ba2489a1d61864b98d121292b08585d52929a8738e92c4891dc30c44cd515d057524d70899aa1be4d865c3dc2ccf313618aba1195754935c4d27c8d)
(k 7 11 0x33230c684a4a2650844c6fb3244846813673aca448cc830824a821145d2855d1431860d31be1369b82cc1349b1bc499ce4c8ae865aea50a269083324e4b12240df1424d4c34849c8ea18618415e61a424c82862dc9d942264d71d62e84486a8921862245b439c504c31aa088b23089189b96f15eb1a4216530c2ca2c95d35d39234e9)))
(br 212
(br 157
(k 7 13 0x14358cab9612f42aeb0879563524d50cf0286ccb6ab88de8c11993a56558c0e92f459c7486ccc7bbac3b32b6aae7889a835d357b430e468469e60df5942be6b91a619d20d72d63125baca60846815f1364698226a4c89a2ca2044c86a1d26949a9426b81826255f38c20457c991427389a89a9422bcf133cbd0bd08a3a25c45e8457542245e8454d426a26c710712f40d44d489235653555d)
(br 137
(k 8 12 0x2a666413549161066ce7794144a15d52102cc892355d0a10991892ea509ae1752845784e4991062d65d4a135ce30479474e42cc538598a71c48115d2641b4d084586d342ba942738eb2f418eba8a48b5a42fa83a8738b5bea38873ac21ceae850b6a0da08f124508ea10e38aea5e8b09492725740b5aaf00ada2921d639cbd5842c21ac1ab1213626eb0bbaaeb4a4689082844dabe7b85d4bd3127182f5758142bec68c6ac2093134a48508712f575794d53045945b88d04c8b29626b9ce15f03892157da11a161c31d6b5d45b4095b52ea19b5ec63d5f5955d354f1)
(br 117
(k 7 11 0x1410b31411b361cd739c0469be59a8e618ae8b59712ba0b72d644861902b2aea1e630ce91712ba2ea15f5d5717d4574575a52345c44445bb465ac2dd5d594c115f0a139c6197ab186b8df15f0b0b665746f9ce9f83cc504e735d430c34dd8b)
(br 177
(k 8 13 0x3cc5b9235955d0992baa08c6ad604698212357cd29321aa44839cbd1aa50aba1aa089132269e2a0857ca4aea1e6ae8baaae17a1aaaeb1ab5ba22822e209b4859b0379362dc3c4cf46d8718d5adb302f48116e336a38b28b69e22a65947397a91aba2c23a42dca39aa1d2264f15045845895715d6356b21c5945953906b84d59575175057c4d5d60d0b319604a448635492bad291a3465ac1ce91abab298215f484484baae22be5b42bebaae30688d17116b575653a45945ad7518d16b5d5491e5069ad6baa420b895d2847502ba7891e4d8a10870c723c23caf936748e209b5c45955d2643d0791612244582bac597b4dca3966469aa1662840d69193611a6785088d09b06855f26ca135426c408991426b9ee26e1a626d23059ac22c54739c1472de4793616b48c26d4757ce92f4c3)
(k 8 11 0xea1e49b015b23ce72f4810aeab62bab58791021e217a9c9624686a05e93e594594d291a6082423a88d694b108d1d23547913415d234e716e2c42c4ba9393c41651b48d0ea608439651572ba469aa4486a85e8a385eab6e68e21ce37daf2ce1020d62043c8b123434a468b10f226809b1b48d1231d4c109b3548935c4643c55f078a36ab81e48d079134388234c10df1e26a912a396615b4d4a084d55b57c2a6a0a361574d4a085eabea3851cbf96f26c17aafa424e5233a4c3)))))
(br 94
(k 8 14 0xe32c5691826a8478574c10599ce38d693542cc5399e57815e479c61e55d4cc88d3c422c53838833c8121cb30549a64d9ce89826c8d08d07523cb103786523c810b706d09a2723291e0b60d6af99e5482cc8d02cc6b2358706956911a1b49b2c409b1b48f2a412eb08b11750b14e46507b1645990273827c34a3789a468b084786cc8f48d752a4f7025c4daea3a8ae8d2a72469d26b86b8a903896613601ad23664d0936389aa7884ecb10a90e24d8b339c1d411e6b91a0c723c24663936389d26184688113630ceb)
(br 106
(k 8 12 0xe91ecaf13e1be0de7893604ec9b22ef2ad23c837c0f2738df1ec9b037c9b44c37c2c6479873a4c324c89030c24d87664f15c41235acc10594b330e4481be618d72257566416660860912c6a920749863c866487986448162c39ae30c30cd08e278a6a0b485d8e73c5990a18b33058d1c41e4d7023c5993e1e25a45942908cb321eeb48f16bca18789664d8e2898ba0c118d2ba44a9211263466491a92ea81862764d96644a6a049112a4813621c74986cc9e222eb4bca07498615f2ae5996361d995948d)
(k 8 12 0xea8c89a11629a8388ba1917542e82baa3b4a468c78d190201624496e6b8c361d995953904e5232820f2187078a6aae912469ce04da423a845879ac628c2c61245926c8d2dc2e2664a08f33c42ca44a72589ae02dd99272b29352243682de918498d09b534a91abe908e0a723a8b395f2ae5bc11e448615749c8774adabe36aa09be15e1cc2724d947236479a64698674839871149242268b8891a424e46d05258d1b5350710d72242ca448da149694b289a1ae798448e909709735cc709a91236835ca4b4a5944d30c750e70b28f21a8898e22e8a48618ee113186a4857444d2175470c79879525a51391d607735c658b330d650d4694a486f8d759418658848cc3135594e91963b81184d4eb276738f32cc890b086252452448d215944d234c1))))))
(br 117
(k 5 8 0x1632f5750b705e9123053557417a305b361c1c4df040aba13f27d6b18e32cf3)
(br 107
(k 8 13 0x40a2c8504f3372329020b59a11747f112102224372c39ce5488a112352684108328ba40a6a1ad204165224b761d3906049b39c07f27ce71872ea15b61d212dc75045d6526a2c8594b726a268c08ea2723c434ad6b0236962748174790aea3204596eae9ce3a9821620b20e346463cb727c10e2dc5749f1941173aaccad228e575812ea2c9363c85947190f246117795690af9be525751e41ec5a4739410f761c51cdf26c1d44384d8de4b912269aa1162cc16926c752c40da195752a44e4116478655d48109c8f626a458b112e08b176ba95205f8b1125750b74e41d4378b110e6a9364481b4b11020da1949a80ca4086d23c0da2e936ba95271810e4b82d2a0a8e1823552326c890659235d4a93dc26c45ca09e303dc6f0da4db5e13b22e4d923282a391221e48c08926d8748430e5049b5d4753a4bd)
(k 8 14 0xb250c48ca39660bf3c51b14726aab82242c8c79a3795995a40a0b7a3c8c15746d5690b3059923232608e2c688d8870aeb1e4d49f08b0b25b9e22e8b195d0752c438cc10a385f9167385a55f1761265ecbf3dc892f4d50df0e32c2304cf0788cc8b216660ac6332b482cd5d065162b497a6a95e0e304787709a3a82cc87174e73040af33c14710e448a39662ea6254326cd339cbd07381c48f38c28e4d4878e25993e08f2fc9307387897e4f90e2762ba69c1646f1e426a2c9622d22c42d2f28c0aca38b8206f2ba7384ecf11c4b3037c61cf11c43c8b24d54326c0a3ad2744d08f213624c8905796616e4ec3c4b30cd8b15a478a864d8b2cc851cab9361ce3c4b35249a89a1ce3c41666095e1811ee448c108970451c789661ce3c54326cbd35513)))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 279 (0x400000000010000b00000000040000000000000000000000, 0x400000004006c401444400004004444000000000000000000) :=
  (br 158
(br 112
(br 180
(br 94
(k 8 12 0x14e186346439362c42c6af9671472bebdc0a0e22ced797f17f55c3a6698f71c15b49dabec4850c5797f17f2a5631633fa2a5b91372c6186408618e21cac231646c2bee09af316b188d96318b052dc8598d19ce1ae54868c2bcb330c710e56108d8f768c346adb022b657c2be8bb72c581eeafa76d6b121ab2368b8a3b469cb4a16f50cbf8a1ab607160415f2045886a23638b1606d20415726cd32be3883885230231c497f5890d1a869caca18f55c5fd5b0d8a8e988b38d18b595ecf98f2be31e57dd558d75)
(br 84
(k 7 12 0x2ae57de12116e461c37cd32aec58abb022ce30e68c8b58d39034c5d26e328a11812ae57dfd35ac4837cf723614165cc38cbbd2b686fac62c66bc70d4313b59c45ce1b5adc85ecf79be67c78dd535ac0ac206a78c35dad19f31e6b5810b198b6c434c2cdaf316d1831ed8ac6a0baa0c797b1b4d59a63dc8d8c0b5ac482daa3b5646c68d634e5a50cf07a1c645cad8336678bab18f0a6250859c50da358c39c61c63db155d8b75575)
(k 8 13 0x16230c9b0c0ac6d2825aca0a116232826c598e2b2b120d7ac2b1858d7b1af4ed5f1c118935d5b0b1abe6242c64edaf13b57c15f8159332ee4846d3b13758dd9033da34edb9302b0b6a1434e5656b4053ac6d1aca2ae2841c414b721576cc14ed19b962d656240b32c6dc8a130eaf82cc50b46d282b6b1b8250c9cacad686956d15762c0c758d5f68c346b18cd8c362c31c19e31c492cc31c6994e38b621474c42bed1ac618f55d8b5d40d357db50cf28e73823c6b83d8710aa0f2234352cd5f30d6175481)))
(br 156
(k 8 14 0xb318b59c372b6855c8b236c5a2e16d57c2c6af98e03fb16af9a6d181ce66d4758c31e69aaeca82bcb1aca18622c34a50d8b61c61c9b8679a92caa1ac6af84dd5f0638d357da31550dcb161b962d4357d87205ad1b532a069a8646d6d0a1abec5b720d7146c5b620e728eb09576042041e44d1633123aab091afa8c0860cc386b48d0df30cd357c34cabacec58bd9ad1fd1436b4ba84a35ad2ac6d08342ba8bda4631e57c5eccf50c8dac6ec8a19570ba986328ab86c56318f62d5f6946d2a457c18b58d5f5ecb38555751a62ce55d8115f15f5956d15f1572be61826d5f34d8b45c5ec48d5f15f5d422cafaca3621636c5d9342aab0e28e1a61a6c58a194758d5f68cbd)
(br 192
(k 8 11 0xd889a94965415b5bcc315b33d171753ea684b683a66f98613e6b8ad93b33c6d61c316524c30f32767b9874dc62cb58595172f622eb5b6a31e22e549c11872d6a4b1233661c23d131951e69b83d8b5867b1645a2e2a83166f93614923d130df11e9b9862f632aad856cc35ad4734c1661864d848da53a42864dd6544416f30db12ca1cea1b5a36861d8f17528651c444babeab797a1be44468d750c7ac231e445a51471a339c6798f1a3755751b45d42e8618e737da12a563)
(k 8 13 0xc315566d6308d1612a4276548749162264ecf72c6af845c4932a2842f5b115269aae26e0af8afb66bd97a35274c5adc9525131171d626e06f2851706d3eaea952282334fa86196b0d345c6d2f445c61cd30c19869ba6ac58a3819ec7b16ab8cd9670eab165484793118f62cbd049392a49a648d1b1a32be282e4828e738af67c0e20831b4af5058f2bed88b38d88ecb2a15f50da31677d4e718f055db16ec205a133d9b0d89c963d412a41cea182f6c8b92ca87385994359462c5c8d730db10afb4606d63c23c57c9b0b31cf23d6730c0e757d4368db12f407586a2e5b10c7a862ced0b2a2cefa9ce32a6841fc6788f6c59b063d43362988195b1046d4363d911b5412a5d558d75))))
(br 102
(k 8 14 0x1a65088d33cdf1d61995a4f301b48f13b51ce31d601c99e718eb2340da11e1ed1738c759422be3ac798698eb1e6da9621a8678142408b733cf1034ca10b886d2c49b58cf30b73ac1c64bc3fa8607b38cd306e54738c51ceb2a419915234ce333c618759633ccb10d40b73ac1472860aab893658ac679813654857ca3936589be0a12a4eb30c15f1463023d9422a4e31d65e842ba85c423c7f1521521024f88d0b10f20b24091e059204a30b10d4e305b4a91724696537ccf0b695259417e2cca93acc30b19d61575b418f48d9b58cd33cd61034cb1a427984849b02c669b024d8f26181ee34d571a315eb19e6003b5956316498b324846130c8d0908afb825d42be91aca4d85d427d8712130c46d1726c751990c358c368cca62468372369365097a74875875ade2f619b2ca79a8625e5955f58c1994ecdf0cca768787486f99e2761366f962af850d630c344cd355d11)
(br 120
(k 8 17 0x1ae1ae5b9021c53906797a60806f2f4390b89990e44d23409f10e0c361c8f664bd1c432cc3a720ab9132c65e8186ccac626817a4d8b758ded6942be264f6850d630a1ac62da7655761c31cd1ad65e949694c10186ab95f695874e41865ad630c344d756a430eab8c382865eb4ab18da8dab0f0a98222616b1d4d75d581044d57754524ec9820538a11521a9021d41d644ca1175750484b758caba72ca8aa1ae0c398651d5f0234cf35d4358c3a4524c14ec1860eb5d4a9074a9246af62ae4ed35654182ca8ba9520b58c13ac9daae9a87382d6589ae67a86c08638292d29626b8ab9950b16940712f430da3694ca9d21a52c4193042be19955cafb0ed29954e56d1f45b418f58cd70f70a08d63dc3bed1839ca963463c6f21c664504a935d6333d430b1a76aa85ed6f2ce2eab48b4819ebdb46d885accf0c35ed751b106c48733da36956351d31)
(br 96
(br 152
(k 5 8 0x5a439d63175073b46694baac61ce5c439cbd5a5471672de17a665630c384bdb158cbd5d555)
(br 92
(k 7 10 0xc0a8e1942645a4b19a61692356d6940a1b5246a725a56502343a9be618e70e92b650d6d04699e39c2840da6993228e5948d30d634841473ad690c0a8e1cea1ac60d3286b198d242ca858c9b01d4c358cd35d5710c6834ccf09b8d31d4c30751d673b02ab8b096d48535)
(br 62
(k 7 11 0x2be50c39ceb02cc8d0df26d7b0e90df4dca3abe61ac61ce5253b0bd1860c337cb10739472f4a496e0da1ae5ea860c30c343c3ac6b9ceaba6ac08718e91660e930c589362422b646c90a925b89785992139d4312113b0c31ce75aae9ab2a0e735c09b2c4d71d210f37c588f26182dc0e2c3aae7383a8ad8abb0e5ea1ec081869099968cdaad2157157665651ad1b418661c71187594bd4e56d)
(k 8 19 0x75839d2126a5887597a2420eb26a738ba3c81d6389ce28635d2107597a9c8ea26e023cbf8721b439c7155cbd2924e415b08f57cc337c15723c8d38c73a4208d142ab949242da839ca48ea08f10e7397abaa2631a4842d6908bd04aba8f183ada32d65eb4a595631570b5aae58de92929d856c4d9a6069aae618e315b39d130739c637d3b1491492dc61d430ad85e9964c858828e369be6193669826450aae9a9aec081ae3ac9f09313521ce71742421a6485a51347516322614339cb311309aa4639cd71492422693e4c844d212922920e744d211348d65414629c39c5d1e41c6898719875a44845ea72468136525a50da5880e4a48a1a42d28605a5352b28ea0eb1bc9c81ced2a269091a2684e47919426c1626f85e8479624d4e744c0ea6f9863ac715b455))))
(br 94
(k 8 15 0xa12420588e24d8ad94208726c61ac61422b68993b33c09923c35175272509ae7382849b2760990d44e4a135ce319927275814757c50473a866b839c31ce957cc358c9d8fa1d238c7582ae50d8722e6b850935152679ce2461874ec50d13011e4c9362b650a26698ad81523e826ca90ec4c89d91eab8b0ab6c39ae7384c855cad9365093b0a19ce5ac51cada2e6b9c62ab021c634615722d8739c1a31b561ce71f436836962c083ac2c6738b2a08618eb68c3ac3ac149621521c8758d71f5b55a41ceab873a42187152e0ad20458d32c5570e70b11ce45cd7484b4832c486b86b8b159430e6b9c63ad3901c44d986638d70d7064e95b40991d2a3ac628e46c5ec3966ccd19cea1ac6ba851d750b1a861b15d54739c51ceb5a531)
(k 7 11 0x738710738b706d604d71d41b4b1058d4727626a9b89d9632daaf8b187648f2c4c730c0da485632762864d59505b8c31441b5395b426ca1839da12dd8135c7d011a51d6334cf313b0af9236d408d7d43b51cd304c97656c9d9ae73816d484750a393b1d458cc71b49b0ab9321751d42646d34ab188b8d286d6049cada6980ed630934e48d30cb9058cb16640c358d4760531))))))
(br 154
(br 182
(br 156
(k 8 11 0xc99871876acd30609613a489aca1ce2f21c24d8cf9ae5884684b9736acc998708b182cf9d2af8d78e70876044ec75860cc167c21cc08c1b3e58abea3839d9f3120c31ce60b32177484384e908bb1e17ac38624c130ebba26a1861cd719e326113625871b419e388bd073a262a8898fa60a7633230c3845e523276748cf9872fd5f5543847c8288f922c22c30dbb07c986908dd99b316cfb0e32211a749a63721876e4cab9213330d2118b1333ad9f30557)
(k 8 12 0x6b8c31f44ccabb1207597a0cf4ec9897e3881ae30d573dc31c5e9d23e98205f8648fa814c14cdbd0c9ab61ae186999822be5840678e2ea9826f839caf2be5ecb79d21bf09b67c56d8961c304af8c4ab6b79aea181cec397a0e72f589073a8648ce90678e259433c9997a60859435c6d17a0fa7cac218e34c0c5b36499a68f8cc88b1a68b9d207d3a47386fa6660986aba421ce17a6b831daf1ae35e649431af10ea3a6626624267d8755c043a8eb0a661eeab98226650c2c299a8e0bd07130d2118b1d61822f4d767d5762581))
(br 170
(k 8 14 0x2ba0c16c4b0a423ac3c44cc444332f2982ae9ee9d806130d335bc30eb08cc873b0e1cebd982908718e71421ce7c8cc83a8bd194c15751313b0e744c3244d04d23448428664832460aba9d9ee2421ce50d3918732437c08b6345d192738f90f290e62c4e4f2b0646982898faca87885dce92fe1823160e22689911a74b62038c790c911a66ce96c5770d5aeeb5a76aea621991871ae30d3b0cf2ee61d4344c1a6898579d2045a7689830c7115e74b425e86c5131b13321a1444f71f40c76847905e4c5946d59991c41c43d3a4226116748e204edcd4449cb4237a13b7353966418b23ce922213664b623c8585a10ea9cd685391cd050b7a74b322e8444791ae0de9ae458705fd1e51313b2c26c4f71f4250c5b567545dc9db5a13b6b5392f27042764c44d1311c467c9d9422ae4ed39665e5574e1)
(br 62
(br 242
(br 157
(k 6 10 0x1472ae99ac2c082aed48c9af23325e4c14dc44c39cc79d2ad81822dce744c2f40f2de8c11bd1825b9ce74827c41af60c135d233dd615745742bc44c748ca96260ac22ee594ab8f10bc9c63a55f50d39)
(k 8 15 0x286584e709f14326cc90adb52524f1008e3dab64f86a55b2925082c4e91921df584a4b7a17a3242baab9d2d4936218738789392c45849ca4215b39ce92bc2b650830874b2a4d9820cf55c50d5f05756155d233dc2ea4e5a90a19476f4608a1b5ab0835e60ac2a4b022866ac51c9c9d23dc50cad8bd899ab6b08e48bf86785b946d48b0b2aec854b7aa48a48ab8b28f2143664f76a42d091b32266d48d4b7ae6aea1ee21e50c10f26eabb92d4aea4e58b0abaea1575d54310f1a955d4918311631631616aea2ba7bac2c09c22c2524bb82aea495b5dc52456d776ac771494443241ce24982ca81ceada8e50c30d37306518c086ad614e44e58318114644430428b2aba9620a3abaad83591f316af815e5e957575373a4eb0384738b0b0299a922ea5745d4c0abe1795755b06097a57c29c5acbd2cc5757910f21d6151c56c57c37c73ac29093950d13))
(br 254
(k 8 15 0x1b9382139575790a10d59bb67c9b1ee15d1ec484bd1d25781724457555c3a421c7489b95e1923caeabb9d61d21620c9574e92bc2c2ae9ee9db520a4aeaec8a18af2467484689b304306588575373a404d992ab878ab6d48878e7222b083c430ccf961305d9525753ac0d2a8e13329273a86baac22c2ae8aeab689839cc10ad961574e91392c53b65450c5d44453702ae64aea758192baaae6ba86d481ee9d855cc59435d4eb03d9476b4d71447c8ab8710abb16226a185a1ae1cea1b5a60ac20a31c935d5706ba6655d61525811390ad96151d5d074aba2869cb0e27213b3a55d0ae93944c2beae9d2c39160bb8c328eb0aae0619d29b891ac2ae9ee29235a725610bb98b7245dde115b2af089a51cd143785656a444c65ce3aee2be5841e55b04ad4b420afa72a18204adaee2d66c58b0f7585570678f75dccaa92ecaea70844cbaa920c91827497957531)
(br 266
(br 258
(k 6 9 0x35273bc230e4b97317512106fa1e43b02a38ba9211a91752c2c0a8eaf890ab60c68cc94360456c51ce5a86bbaead48908cd9810c10c13ac6c4e15dd7558557)
(br 50
(k 7 9 0xe94c44c579195302b0890860a721c26055f50c4dcbc8c0abe2ba32a17abbaea35a29c6b86f46d0649d6d690ec0ac2a38bb889874a76ae92156c6c46f53b03ad75664b8b2a1215dcc0b8237a4ec35ed88eb9af1af64c5d4c1b2edeb020e91eec192103b9771af39ceb5d59558557)
(k 8 13 0xae9613dc186ae93944c1954e513161272c19621611e226e35e4dd612f2d88bc88b1eedd9835742be458b095e9c9d21613dcc0874861d435845853944d210ad8c730215f2ae9b88fab6192a19d64c5a90a1843b2a758a1a262ee44ce906d385615d40e91eebbaf20e92bc7bac21815cc2766053957d430e69c14dc6a5790fab02af90081c2d8aba1e76c5817d4654bb95d064b5ac0be25c56151c07495ebb8d8a26ae890a861131d2aea76ad8c18ec86e5d909b305cd5d450cd89c115d362b086a54303855d6f5617c58116128619927c4dab62b6608b09ee1ee2b6585753842b628eb0aea75aee2c26ec584f716160d3b55c25)))
(br 178
(k 5 9 0x157063db11b16a475aaeba83ada907495f2b6d8a76ae9210372baa86708749756a539)
(k 8 17 0x2bc6f47093944c7b8709612222c29c8f202845e9c2af9612269c9622c24e5211750b0aae2ba1c958447ca39436c5750b0aea75aee12158428474aba89856c19274ac2aea76de83c46faea15e748ae8f13dc2eaab83244389b146ba830d573a5773ac0c917a584e95749ca76d4843d75074d4328ebaac22eaad87b872c61bb213660aea2729d8609831d21a9724192619966f428c4d982ba9d6abb2a2b65842c2a3a1e175342afa722c21426645e8e95dc56cb0a7617751c57c5087ba469db42ae9c20d89973a4b5aba9884a2661c26a5750dca6628e1495dd336a4908dca72b083ac9da7227270abe1a95d490ab606fb52ba8d49ee2ea1d25d58b3ac3dd3b55e05056d5d15b664b08a10748adb6258575316758b08b0a862eaa4a2615b2c2aea76de875851c18b39d131d6a1aeab0850cc956c2729d80b130cc11b90e9524c95d4eb55d9502e4df5845250f14702c4d750d5f4e4e106643a5b15dd5d4c465)))))
(br 50
(k 7 11 0xf90eb6043a41ab6b5e55e41e1584c4bca312585bd734b90f718b3a5311610791f20ab19e3b84d93e609720e730531174624909751610c93ac5d45851351dbd16121e0e957ca38c34e4e103a5b1575311b4304322a19617945845fc2c2d5a863fa585575d46ac2eaa1abe55c5fd614e4e1034e5ad997955d4c4bd)
(k 8 13 0x1c9574b08c8b1203ac715d55d1e211a1134e4992f4250abaea2eaae8899754e56532a0454849c89c91a1d644c9daba5c8cf88986997ab280f22842503c8ad94212aeea38458f70cf1ee3c8116c5a263a45e413730ce962c7915b284251b119b5e5654ed5d3842eaa48d88f71993167496b57531056c3acc91f22a87587ca265c809f56da91a95e4e90790e269561385470eb09b9d20c097b3163c9eeb09c2ab87085f82e4e9325370d59721793a4e156c07109b1663cb7a33ce10e91ee64ac2192444664e92f298a760b11423a89c89091322c44c28ceb5d471018513574685392644ec758d196b322a18898eb585810585bd5741c4578d34e4e1045aba9897a089932ae83e490932ca828e69ce9484b90d499957531235e5)))))
(br 186
(br 112
(k 8 13 0x6fcc486498631e7c8d8b7a18921c37dbf4c421c1bd6c57b55c2f6ea9e5575771631312c6cd989028c28dd56c5ab19b2c6bfaee2c61d56c5770bd146c48ae3323aad880fa55aee8795727c3ae59876c518b24d84d97a3122c6cc94261a6e191316548c59776c43e461ca9362c79991170d6b42d58478a10cdb32b599e14e26cb59f2b1a860812bac48a90ab9b376498b32a4809b2feed9f2c88644b98a32fecf9b30f94c41f2c883cca36258b7843e476c5e8cd942c884f8df624644c4827c356ac51859db35fd8b2a533)
(k 8 12 0x6c53729235633d43067a86d98d089bb2208126ebd9436c5771b11992d66c54358c1a1575770eb1990ea1be3c85e8c32849b5ec2ee9babe1861863e41e49b142d582857733cd3037ccd93e4bc7ca2622e4bc7cac61f2584c79495dd431544c4a48799a20ab14327c519be38c2dcb19a21b966423c13127c616ac51842329021a619e408788e91861a650ccf2f4a16244dc5fd330df0df624bd8c486f8ca5ed430d799b33c33d8f14319b5ed470bdb3619b50e11525575dc1d564428da119b19137d7b0c797a30c7cb1299a620f36ac1731745dd6b38ccf0e31d6978f90618c96c417a718df45d3758ca9))
(br 176
(k 8 13 0x17a09b0ea718f332414327c799ae1f419e718b240833d7b0cf18f324df0c78c2748a195730ebb83cd4358c8d08da865ec4dd87079a86b19521ae3ac6987989d9d23ac6991a27627670c79b7a0f31e437abb876c796b5d50eb2f417a5fa6e1e62bd332357b1770d5b164edad15706f0c43cc3538ade9a11370b3b169d81e4f71ab04ade9375edb138435af0b12ae870cbd1a209250ce102c9a219224837c591b1286748d11848d1430ca9ee9d85e859d8b61c0c91dd3b3dd331b31796245ad7b26e1e65ec4bd8f50d632a58d)
(br 196
(k 8 13 0x4ec9884f8a10e11be3447948d0f30f291ad0a8e336a1ada30e5ac33c708378f320466c2a567235a14ed570e117f3cc3cd9b1bb362b38798c78409e6cda861e666d3758d9911b0b21632662c9c206a688d08c38f74c450c3dd3b55c3aa9886d1871a21648d08b1e69b8cd9b550d632a41be50d632ae0f130cbd0b19331331314ec57174e12858d06ad3b6c4684d10290593840baf29a2468384590519c20b31f2708b2249020a397a4d85e9a61470519cd0953b664e12855d)
(k 8 15 0xc25eb621b9362308a4ace908684d8b563c81943f97a50858c5cd571572c67c80d423c4d6643164ecbd89da62e2b62ae8f215d1631943cb32509c203cdbd72461179192a187c84f8772fe2c855c6f2ca268538ab93e1a8f2b68cc85b498a92292292f2aba3c8524ae88d86188f2bd2109b2622627cb32308b28b99f2292ae8f2148a19491491242f6d898d1bb2be5c5e55746fc918df9230ec2ba6859b2da4c46f2e62ae24616b37eabb22b6830d57246b1855cb187aec8a485f97a988c213b15c46cae856c798f61dd6376457531125990479e630c524524f366cb386d1f21e629c20c4db3659cc948459234e9))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState 279 (0x110000b00000000040000000000000000000000, 0x440000004006c401444400004004444000000000000000000) :=
  (br 158
(br 120
(br 103
(k 8 13 0x32a548d28bd5a4332bd9350d2b4228254cb71534d55d0a39a558caa82bac0aca5b85ad870b5a7654d5d4d5ed2642ba9a861aca1692aa548549430b7aba9a9160915eca1a361865797a26a2f4b485749ab4ab291a0488a9634bd1571631ee408388592f5650b711a36a594bd5a48519526a16308a195b52f42f65e85ecbd2dc9aaaa0871865e93559415e378a996e1554ec54d234d55d265b102e8b291aab82469a8ba0b7116379352355d04394e14e0c84d48728421c992f4c119507bacaa18439952a450ca3a6a1f40fea196533420450c9a9420e21654d4810aba6a24863d572d6654a921c5d08f15e30c29c3783e8c32ca9a90218615e30c810c3284590cb2c606a1c45f8a121ca92f575)
(k 7 10 0x4dac61352bc4fc4d45d56d55c2045d4a95042349a8ab8b1a86478408b29754d4750991575d4a961c0d7ac69db2e102b689d83aaa69aaba6b9ce0b291a5d4cd051caf5ec9a8bd89aa8eba8469826586049907511a5b830ecc95d18246ada2ba2765d4234c155d3535cc3))
(br 112
(br 180
(k 7 11 0x31d8f06d7548113f3aa5955d15505d28427ea38b58c7aaeb285ac8b1cd61c69aaa5e85e85e86f852dc805240b722f5570c70d5ad6dc8a916b16b4bc34d472f555069aae16b55d55073aae36834c38a860e2ab97ab2b82c48595a318e05d28451c63d913621d41572c5dd175d52a414e63d5705d0e24d8c71621471a314763dcd392c4bf21620de4084d84d9863883216231c11626cd7174a92f575)
(k 8 14 0x1632f555075aae1bc9195500baeeaaa28e32ac7a82ab85059106686ad885d0eab18c598f342644124a10ea2aeca8aa8c7a822462aeaa99e3ca654d3175fd2a448caa8811412aa388fa8c8b1e5942ad411840e763d570644d8b1ea0ac654831ec89551a331ea0aaf088a09551023ca388919e5157155246638e2204282b1863d4155dc90c427e4d8c4852282624591020a721c41858ca09556d4cd936388c204d8d3174a10d71020b25086a54bfa5e834c7581a332acd8bac8b16aba6aba8e4859c58da548c18eb396b554791673520b5a763caaa1a5153655c90b7b1e5ada9504e90caace55c18f59d2368448da95d42de5d58f089aeab5858da532a31e59c2a69a8bd634710bd31e5fc73d675d5230790e223c5d49b2f60d366d6b16b44c5ecb797f0713426551754c6542f4712ea9181c58d4ed556c55d))
(br 94
(k 8 14 0x13b5741534d55d196aa851ccb30c1632fca3a4600e8ab234ccaf61992358955428e91833246af6362665895548901436c4895d541013647adab1a4616e2ba9aaaa6b8286baa822f62dc9aaaa16d58d2331ce90625690ab93635d755041664f84d43162d936abb1e4bd5503356b55c24457a8e28e87862457ad20b69026b8af5d5410a118214716ebd93516c0ba5b9350a39226991e15731e58d752a55533ce30c3ada2bc5544d48b831eab9636d426aabacac3b02065ca960c63c66cc7b0ea1aae58d7509f85d62428ec196313f50d75182b4858d3b13b18f54d35040aea3056d574d716d0a9a6ac5826ac3b02302b18a196d5a42ae9aaba9d85084c9ae5d99e05d0b130c2cc8704b10ec591613230c439762ac4fc55c2e8854d491858dab51c9b34ce7)
(br 96
(k 7 11 0x21cd333c5d153069a8e594aaad246861ce7010a46b6ab4a8e246a99550741860b134ce70c35a5650b491a24650cba969595711b43164ec13b625815b4ba86f8cf0eb30c3020aab2a7673a1e1ce5ad5555d3509198639c1ae1ce7189a5b85b86f8e333c11c284559a62464ecb739c5d0a984d81ea6a618e355422c918b196e73932042b2a135655990851994ed715543ac71ad209fb1e48d6d0ab34c10ea993b4d4e72355d)
(k 8 11 0xb2ac655c14734ce743c2ca51d6348c4d44d46188a030d6372448ca1b02b88ea123286c0891b3258aea046aa66984693b1535541975555345cb70b70b716f34c8d0ca89da6a4c8b58aba2e26a6b91aaa9860d362c1be69aa61110d2a22c19a61ae1365d4d361d3f135026d6335cb74ece75745a421e718c35d4246cc9a52ea5882d255571624444a9037ca916e30d0f246fa8ea2ae222ae9232d2074a7648d5d2d2d282a4e31d621430ce95548d0c886456915575037cb144419e42ad2e08b4ae20e930c3a48d0c334c21e758e92dd5d594cd)))))
(br 154
(br 174
(br 170
(k 8 14 0x1ee0e199213b3241863c91aabb927481c6c197b45c9193719319365c306e48235c95ddbb4ecc10469d21d260b2a0cf1741862ae7946bb36269c2113384bd0bfc420fa1a62e9c20e7724bd0f71a62045ebb24286b87587cb3e5f85ea264c81ee27ccf0c9a26738ba41a2148d0e30b785d54d132f4c1071b165ac61cbfaa61535fd37061ae2186b5a7674b321ee1bd5bc9daa624618b3a5770e91be9d8714889ee27674aa6c985e85fb0605d714889ee0cab168b8618bb96d66d3b3a5576842f4234708bd860aee9d8cc83856f2fe458c154d131530305c96557b091b3610a634caaa6bf82f670a4632a11ad0aa632a0c97258d4ed773dc2fe4597b071b36b586557b0e7b1e37d770d0b76b78dfafea98428711321ee1952158d3243686486490a46a6e04699b2bc2bc2148d6557718b5ed3b3a5b1)
(br 169
(k 7 11 0x13744c26ecb9793dc4fc6a58726e30ec5834c830c32244fc7251f6a41d6abb42b99d22fe0619427b8e94dc91bca2d665c4dc55cd896b62c0d738ce95cd990f73861ce4447911363444c91b62bc860537181048cd766d995fcbcbca32830437d7f1b12fe73a260539c29b9233dc2fe3c58717b2ee192c597f4dc764d089fb5218e23e4fce4b52685cd5cce91f463c66d230c1226376684e95cd6d)
(br 157
(k 8 13 0x49aee1c63dc5c4e932443c7b99e3525c406195e9bb9e0c195e3ddb166d772d6cb8d88f702e9aec1af2070a26878bb87b977325371b11ee1eebd86b92360d79794664b883dcb5b1a1375dd99055dc969443c73b32b8b2e0790c117438c7385d66d775e4146c0835cbf2268785ecc94dc17ad8891b065ed7979465073a263dc3c45dd373a41ce898709ee07893e649d2fe8b8815e74a6e43d772d60e761c8785dcbd9d23dd37855970791825ec37c709233dcc1af23e848c9f1861be384918e72141ee919820e48f1665873a56d)
(k 8 12 0x3c97508fad67499716b22e4dd8b048cc33dc458cb01c2919867baf665de502eda53a433c5d430ce913435ee597acc99713709b9eec6867b32c5839c7b9ae2ecbd997794651370cd9ce385730eb0eb1c2feb162e60c3385230e31c2c19460619e2c59730f147c9b9d20619c2919ee3e83a56b187066cd308b664e919b1bb664d0aeab9a2e19b1827b8cd9bd3921bb7241c2cd8bf6fd990518b966cb987bb460b966cbdb5ed0aea91ada070aea022cd37359b3a573063cab08885799f64dcd66ce905d8eb63c352649fd199352e6b36ba82e6c799b0ab1732de7f59b6ece918f0c09a966dbf18f05cb9acdadebab167380d728c5fa1e1f2b996ec1887870ae63360f96642ca6487d6a5733a45b4bf5ad3f))))
(br 182
(k 8 12 0x708e310ebaa8e2e62e6a9a7e1ce2f439c850e70e74fc91b760c94ec5ec33d3b48cf70cf1ce2d691b3e0bd372748c388d1861d2644c93dc3dc3dcc10469ae30c31cbd3a5993c437ec3813b5945d3c4f71231621873c4f76240cf6fd8731219e5f81ae9d87d48cf73058104f83890e1a610e38982678408cf0eb304e70873e41d46781959934c19566cd305c8b134c85644e103259b05c982e2b023923043060962414730d0f1ce18631650ce72e5911b410f5cd951c336e6bdd1071ae61c21c2dfa4619e0e1654d194687b32064beade831673b1e073982f0b36e2b020e75cc1c23a5bf48da11f44fc5ac6185d9ce38ccf0e71a366468da15fcbd5d557)
(k 8 14 0x1752aa2e62caa9a7e0e1162c181dcc9064982a48854b10b98ee64ae274848d770324c15dd55058982b29ee0388f133c5d0a49825886c56509b172888d4891a1ea4992199222cb835e66d972e642838439b3232ad0942ec9048708b5beaccb530a80a49e24399e2e84fda90c1b520ca9ced8a7e1666090e1867b99221e48c1922e4875cce17f57555c1ae196678c355ca482869f8cb9fd55d65030ce955d491f417e27638cf70c93a5575548d0c88c6ae62e6b586056554d3f060c28ce91cd194c163460c7f4e90ca04d9d2c69e26056509b9173a409bb1a7498278aaa1d6286738919d219163c9b8388e913465042b5216521e4dd8b7f47d17f1996a419e438c597328dfd63444430c4399e13630c39c619d6518324a3222162678ca1d244410f5ac7390e6785cccb28c7d7357555cbd)))
(br 178
(k 6 8 0x1361a5362b196e0e0844ae224b1210adead234a32470813623dc12f5b10e11f21f22eb122ae0c2428d8912372322624913e40c2468b18b7245493a58d)
(br 94
(k 8 13 0x1730a95ac795630f2ac6b6870870adab482a4b59c63c433c758b20e15aca107091e2c64584787f1645aca11958d054ac60c79c68b8e15a41120eb2248d1a6378244548d360d6b0eb2dd8d0d589027d1738c1524f8c33ac2a463cc4ad27086c4385b316731ecbb8a2e26645a4b58c7a66c4865d992e218326c5ad776242173419b4ccb5b2235633c7c8f2b32d08ab96b1674cd895b5470649c625e30ceb19131270a6eba85b864811eb495d2046491a136136baada2a6699c608675834c9193629c29c3509b3e440832e5d55d048ca758c9db1ad883e8b18572ea4785787658f2eab194e11e51c9187d26d99164e12145b40c41630c485664e1028e7256d62575048d6d26c58c579c24283c2b5b222d62ddb93122ae09b2dd6312346d992ba468c22fe06129cb708d87195e3091a3122a65d4ae8c231a2da186c48c20855b59b6649b224e9)
(k 8 13 0xc31c2b1ad2c4851cbbae23842dc2dd716942e245d831332e2c98d797117165cc78c209b4cca306cd8f75430d715a5895d41335c45c4b71520a9684e15d5bd0b887596e34270aeaae85b88507496e2a6699920a11993a41367b89d93e42aba7085b8ae9c23125c4e9054d5d26c5b81e55d0d8aba2c9c2428ea034ccf0c394670aaecc82056d0e11d51b97056d6256907c8a9644d983e59165c5c426ecbb321362e655dcf625cd18918925e312f8813e99b1e13373d89754a91f2b6aea1970855b571055c9f5b4385cf0f939e9d8316cb9a605b8f2244855b5536841532dd970f9385995745d71409b372b19690758f90f92243502485d68491a92c6b122d62c64cc9116f2c66345acf96646246855d024869922d083082c85d24589635493a4324758e10b195745c0d3245b916b664a4b1a0d2879684e1292ae9d22d637245d632d23321d27c8709170f94cc3102a4f74cd49635898348d)))))

set_option maxHeartbeats 1600000 in
theorem result : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro c h132 h146 h128 hc ho ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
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
      [(129, true), (130, false), (131, true), (162, false), (142, false), (126, false), (122, false), (118, false), (98, false), (86, false), (82, false), (78, false), (74, false), (194, false), (90, true), (190, false), (152, false), (158, true)]
    have hm : (mask true l, mask false l) = (0x4010000b00000000040000000000000000000000, 0x440000004016c401444400004004444000000000000000000) := by unfold l; decide +kernel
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
      [(129, true), (130, false), (131, true), (162, false), (142, false), (126, false), (122, false), (118, false), (98, false), (86, false), (82, false), (78, false), (74, false), (194, false), (90, true), (190, true)]
    have hm : (mask true l, mask false l) = (0x400000000010000b00000000040000000000000000000000, 0x400000004006c401444400004004444000000000000000000) := by unfold l; decide +kernel
    refine close_prescribed (l := l) ?_ (not_goal ha) (hm.symm ▸ closed1)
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
      [(129, true), (130, false), (131, true), (162, false), (142, false), (126, false), (122, false), (118, false), (98, false), (86, false), (82, false), (78, false), (74, false), (194, false), (90, true), (190, false), (152, true)]
    have hm : (mask true l, mask false l) = (0x110000b00000000040000000000000000000000, 0x440000004006c401444400004004444000000000000000000) := by unfold l; decide +kernel
    refine close_prescribed (l := l) ?_ (not_goal ha) (hm.symm ▸ closed2)
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [h132, h146, h128, h150, h149, h148, h147]
    · exact hq p hp

end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 :=
  OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2.result
