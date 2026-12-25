import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-
Green 14, W(3,17). Exclude one prescribed coloring on cells 0..278.
Recover the other four central colors by opposition, without a global symmetry.
New branching certificate: 16565 leaves before the three automatic splits.
A leaf consumes one zero bit. A node consumes a one, a nine-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 256 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1.lean
at f52030a916d7656d2509e415742eed565a74b1ee, based on the Green14.W_3_15
propagation checker by Michael Siebert. Use direct codes, not a prefix table.
-/

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2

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
theorem closed0 : ClosedState 279 (0x80000020200d00000000000000000000000000000000, 0x200000005c001200000000000000000000000000000000) :=
  (br 160
(br 120
(br 97
(br 164
(k 5 9 0x2f4a696d2c62015b56f0d4b5660d5d16d14d58c60d5d0ff2da58caebca4d813a2f595614b696f5845b4b1)
(br 101
(k 7 12 0x27cc50792c2564b305c9a93fc24c5e5a95b5ab07587509f43c2265658516916f7056d16d56c8b31463463411c11ac6bd6f28126d9b1ac28d99e719e5bd6122c27c4ba1e59812645972172cf83158d654ac8b8a1e31ad4af2c780f249a1e1d42261e4932b245812eb495d18d3125e48b5b430ab49391395759509715b22c2cc9d5648d11308b67c2f56326c21e499a50d59665e5712a59d)
(k 8 12 0x8d5e4a1b1a14a654acb3a33a3f2a68ea2de0bf31433c4f91ac682da6349332eb48c696d5bd5b16d5c48b18509f5b42da2c8b68da08d634d11521e8a696d0b68da34427d85634690b1b1a5b57143c19731aae9222ba3e8c681c58d77c2dac6a86c78b6b560fa2ba2a49118d0b184784ac6bbe16d6354363cd586613e29c1752d4d3adad5819ca71b30f647829c6733c1266c856ab26a811c973459d16d059b1a6a8d10ba93e2d42ed592c667b1e87865d5b1751da0ba9262b55922658d8d0598d9a86c697513e1b25aadac784e4cf1da08f2ec5b4b199ec683658d22634eb6b2e56d9d22cbd)))
(br 117
(k 7 11 0x5e89f09c97a23c1260fa2f47f43c9f2cc54c5985e92617c24c5e8a993e4594e14e0a71e4b10b326418c3c8634ba97a8983787929c44c3c8a484d2f49724c2b45a8990c50bc8fa3148b0469165996207f0936744903f9660d2629165e90e2262e2575af0ec87689354c630b92ea89af21bf1241260ce53b66879664f9961a9204a386fc492f42a46a4bd24cd3)
(br 92
(k 7 11 0x3446c8bf046b1a2a61263396a29a5b4a99b216f2cc5d8895cc31ac797309b1662bab993eac85b45eb1e2da2e25b5eb18d6a57358ccf04e4bd564d30654cfaeac785e4ed2bab9821c10e2da49a3efcaa61262a57305489211a2a48b2ccff0d30ed2966ccb32e61cc166c797367d590c696d63c24d7358ccb)
(k 8 14 0x2a415263ca18ce2da6c8b1ae65a89b0aea922deb98548910b516c574575731fc49029ac7912a4916598b98574753145b45293611f57423eae892292459665f8d98345b3524122549a91b2b18264d11952a473cb794915d24da95ccbb0bcae616a2e6ac8ea32e47cbc8318d165432ece97958c32aa983fb66599161635fcb9876b0a18a2e658d9f0a95a426c344a91325aada16626c62b1ad499612608d22cd90599733441324e9b25f8162459fe3125a4b199f24c27d831691b2d083a8b9916d786a56d08d17eac82d454aea3eaf22b22da5643c9aa364c504fa1e16214e25c52c7f24c8b09f1da364690e61da439666585b58f34d13))))
(br 114
(br 117
(k 8 16 0x316c185a8cb5a40f2654cb0871592858f5d406adb10ad715b35b46cd4d5a451cd5aea3125a431661d3f13f5a56d05e90e28575724a90e4af258cb48b997914e16e2858317732ad5aea179306b1847aee0ed6658b0b495b6b5955953906d8bfbca5e5ab0549392eaf385b5e517f5e43658b6ac930c71b236ca71690d95d5470a494e51c654b6b56e18a48bd1653a4634654b2b5abc86449335651d8b02f4931852ee5b8fef18ba89c906e19a60ff29c61cb71a62ca6da860d9196398d692619663c78d653b42ca638b756c6558760c24c594ed30eb1b4a19615316534e0523c196768dd30a2c660c2a665aeab6854c32e0563c2b65aae6c694a0c5b225d5730a70508e65bb069f8c196308b21e17a32c768a9ab6e68c6b32c782dd6d6ac5d417ee48f6665730b919661d656b56f07f1952dad693f1960cb70c30e5bcc19c216e5a91ea487698759417205ab52e49d2d686541bad89c562dc90c73b53f5cd5d)
(br 112
(br 174
(k 6 10 0xcbaee166286ca959143166b68c1ac6a486a4a1ac65dc13925476b526647056962d650bb9662b2508678c598e16e698ac9997d4951b116a0cf18b24c6db2e60cc731ae48c69912da18370d853b573)
(k 8 12 0xa18b4af2b188f90f62c1665a8c702ccc5a72639720c74e5793b462cc496906cb16d28196c4ade66460da53b58516304ab52624714a95a40d962cb9b121895dc67cc3b16bca7216909360d8b0d307360d77060daf6445958b58da553432c6a51f2920698fa2b5c529a1b2c495215a16e2fcd3056b9261cb3196b78364d9ad258c382b493f7241a60ff2fc6d9668f8599b21732c659996b7b622961475a454863a96d9852cb4b6670cd309b33e16e16e6d8e63522d25b926c186a98b58da55b462c2ca2cd696ccc18b2ac615a60cb182dc950cb2b49d21419e31c352499a6c585a86795a2e461c63966b686781264e9722ccc736414a58c9310e166679961856a412a3b4cf50c1fed4b4e352b0acaa58594a599e05093a33cb30b30c3b061dab98e65b8b18528c25f9b617e0d9264b331e15a274b72b2698529771735e465c2dc9d2841cc54d632cccb5bd8d))
(br 92
(k 8 14 0xa107f142d984d82949b2fc322d48a136d531d305d98e2e86396a63c2866d85b98eb29660c69b6b78d4aba1990f2d48a10b52a4bb5cc386d28bd143166b68b6865b1ac780bb31ced5d431d5d5cd590bd191534694b7b1a5b432c15d1fc5b9d324c3b45bb06196b7b5a16611e26c23cb724c1fc638ae96f2dcdb0b6af265b2e09331c658509b60fea18284639264d976b2831ad7aba1964e432c63abacb854863463b2eae9260598bf1fc2cced36c36ccb5bc0ed31c3446c9fe1af2842da3e8ed6a4db1fc1b2428aeaee54976b985f8478c89392a45b9b61af28418d24cb72cccb63d63)
(k 8 13 0x29667c3b44a8ce2ca3f8cf98d2ea5682847f2dc6345899f0509623f93636c2ba2a46c98f2d42c49b0a10e20b51e42d49c94a4d98e27223423c529365f81fcc70a12fcdb54c74c15d31d97063aba5db4e07f2b45a85b99731c1344797e36c16ed496d0d90ad24d952ed6519f06912a5f824cbf36c62c5086c9521425b976c7ac633233eba8638bf18d18e5baba17e6d8bc86889514e0932d4a96a46342b2ba8d4b1ae482c63f96ad794212620c4a88f95a09333c6394229cb72ed7317916d2a416ec48bb97f6a55d1535bcb484b9872de1aa1792eacf8c6ade67942c782f2575d31cc1b330ed8ada18eaeb4ea489f9750a6842b1a3f8c6a7e27e5d4a12ec2eacf83b56d6c41e45ab1ab78684a6833ca93b5a918d18e5babab986d858c58de71fc3b56f33c3a43c8568a12145d834a725cc2443626d59724c2edb358cc7594b3))))
(br 108
(br 117
(k 8 15 0x614384c696d5846b54d1b33066acb0861d83356bbaea11d32aa48811952cc5f8da96d2e42043383848b67cb502cc9f18cbd15933e1fccc9710bd58461ce5aeeba86746750f30e5bac64282958d102034b1ac58c1ac616331a46b2ad68c59ad14a72cd886753f163316d6aca2c60fe3683f8b7695752f5390ca96d29ab486ad715d427e11d614a6b7e356c5ad23561a57576c23a5b51316d29a478b89775d4b1b4a33a5a4c89790d58febaa7254836ca997329c62c5d5bb2e632ab196e1ab1795a42dd95179322baa3af7816d36cb35ccc1a7e10a58c5cc6959130aca96d173306b085d4b70b718645834cb72f4dd17308e96e59858cb72f460cb996336d8d6b56f)
(br 116
(k 8 12 0x2d231ec68c694362c5945c58d654171635957ac8b175023495634b918d294a1054aea31a0cf2ecfcaea5285e85d94b634b902ed0f5d59544c69443d951720a967463c6e99d5c42145d8dd6b5750bcbf20c4ae2e697921eca84e8bd2e58d58c5d45d59d09d11311618f33c31cb943cbd09f0b369c30cbb6158d5642de19d5c4a95d432a6796f09f5a4614a18e4b3a5cca5861adec684f8c299d6942ecc29736360122c5c414a67ade18556452b1a19e12626dd35a5bf0bb18e11a65ce38b8b3a805630c35bc152614cf191356675870d9b56b88c38b7861b56b8bd6ba811630c1d0bb18e6e8a5b3ab88a596f6158d2851d)
(br 112
(br 156
(k 6 9 0xb56b436a09d25413a478a52a59d62436a674a95e54d0d6b165942858f0b518b60c254c3694316628dab5abc8bb8bcb16a68bb86ad8762cd685b8d30a130cf90c71a630c952758d)
(br 210
(k 8 12 0x9b0284932a4cb0c519619631c830a6b1649b0612a1265a82e48f2a4d318b2ee13e34c6d8c72e4bf826dc3049b3e8999e59856cb88952e4474df88b09d29a7c96619d2da392c6ac22da23aec8c1a266a83164ab06a68e607c93a5b84a97e16a2dc254bf34c56c5349560c850b690a12a36a5b597534a95a4644675790c898b5946757924c1fe63d9d04ab3a2158d0428ac9aaceaf26785b90f04d99e0c71965289d09d9d05098b322a692a33a172bcb0ec1836cb90a694a63831c3f90624cb705c8b336d4b0b6b3a33a5b4c8a9a54b2eb1865d8d0b7474316c6859a3a2da18b2ddad32ef19a61652dad898958c16d30d8760d6f)
(k 7 12 0x17112a23a5b4274f90cb19e4596616634cb50c2a3acc81164e94d31c13e2858518516430a5b5792c6b882756114d614952e434cb50b1b6633c44ccb0cf29424cb6ab21f2284db2cd8d0c2a3a042b3a6151d0c496a2156d19d1c96d463c1b47f12a4793f535692a461430a8e865c9f952b6ad21b52dc2cccf19631658c62c9d18f475ad27e34e0d374ca19737142842dcd56c430c2ccb70b77ec354cf625976356f)))
(k 7 11 0x6d0a95c42947509c8c7294538ba8bf2a48b0ba91d14a6582c65292663861d6f30ca11692ea2eaed852a7204c916274c35bcb705d4a908d05b58760cbb0baada549965b82dd8304dc9d2dc850c7b1a36a7a56d2ec5b4a936c634ca8ed85aad2196ba9760bd1baba9522caa599e2d217a5486349114a31acaac60da14a16ab49632ec29ab48bbaea548ba858d8f61c54d5b5bd6d13917a2725bc2ecb197ac685d96f5b55930cf9))))
(br 156
(br 178
(k 8 12 0x2f4ed2d21da5a817ad49da638b48c716a12205d9266289131c352678cb2d4ed2e42b45b85b85b9b624d8b0a5ac61da5984997734c27c478b72c630e18773d6324c1f4569426196a1861661961389f2dc23cdb03e96e36c31a499da14224c24db30933b5970ed09360c24db323d8b05914d1ba5b85b8a136c32e6b5a916e76ac6639c207f3a43a41f4488508da70861d8b0db6ccc30599c21dabc82cc509c22dd8b58cc70d4bd632c574e90b30aeac663861c932fce12d4ff17f2861da046b3acc8ad9cf18dd90d31433065091ebb8bf96f0ce9861dabcb06b186646fcc18c6ec8332ecb06478ccb5a0cc9ad60c931ad2f4ed0d6b1a1836fc18edf90a1ba50b32d9b16162332574e10db1a619d63c34c1bb66d6859a7e5e808d634aea7e62843c930b32dc2dcd68cea7e6d97a4889f9ad15d0b4b6663c9f97ace8d68bd56cb5654eb)
(k 8 13 0x30616e6b49fad20d49dac5aba5d42d4769750ed13aac85ddab1a52ee58d830b497f56460d3f1612958d17f14e63416ecab5634a285835d4eb67429431a179634a694a75aee1521665a8bb3fc16a1426e9fe15d0b367cb198e34ce10bd1952a42c41f4b51342b2628c69c23c85e45eb1a5d4a53ad9d32c58c5642e4ac8dd159314eb5d4314568ff07598aacb1a2f22c6565751793521d6acb1a5086d8d30b558c5a42fe529c356460c43c356d998324d952c6ba9d65eb1e2ba31c5d46a55d58c07699731d5d58ce915d1791c133232ebbb1a30609375cc1b2eae98e13f0e65b89f92632ebb95934ce109f0b31a65b81ab24d9929ac682e4911a638424c5b9ba17263aba15d314428d48b70b734cbd6553f0acaea1792eeccb1a3c85e4c19ab6743b4ce8dd18b1b431663865aea5eb1a1752045d4a9534a53ad73))
(br 174
(br 90
(k 7 11 0xbf99717f19ea38b4860d9d286b6860df558cb718b32e172c681856a4c724cff19915212aa496eb98ce8b48fa2fe62d471693fd650898d351c16e3fccb31428431c931695942dd49384eb0eb2260bf17605c98e49966b9831c5f9c23556502fce10933556522cff0d351ce90b90c317203fd9727e4998eb99c21226242f444cccae6548b933c16d624b932ced)
(br 84
(k 8 10 0x32e0cb65cb9812665b2eb1b522dc36c7f844cbb5a42e50f0c323a3fcc73a433c33c2f4c367433c6182e47f922b99760912dab98b19722e262cb68bd30cc73b416eb485ba1e18616336d970db60cc701b62dd972850f0d10b19421fe58cb365cc732c0d127e7f82c649bae19e24cdb65cc198eb99c228e2fea48cb0dd3160cb2e66e97768443c32ca492e61d8344c35660ce10c8b0634cbd19b0936ac2dd830b91951b133ac8b5616d32a49b0663ae69f831ce123ceb)
(k 8 11 0xac8b9972768186ac88f8bd2ca5c9da186166cb858ca10a12dd8316918b60cb1aca16e1a20acb35cce131c1a25b9a60c71ba508b98a1314142769732e42146758d0c4bca675ff0d88c75cc5659d644142a4859ad2b28dd17f2ca2de8785996e6997a7582d27f9d2196768658a48459fe2e65c9d20952e4ed0c28f21fe30c30cb1b2e2b22dd8352456407962c932e424c3582b2cd73384c705986582cc9533ab996e709a60fe316628224db08916e69b3a070d7f5a4acb3a6585fc2dd8331c26c6397a18358cdd5243a435274b3a3b417a3d97f195524ac8ca85f9536a4e9725733ac9d)))
(br 180
(k 8 14 0xcb0cb2f433a5e825c458813145e996d2865ade09514b316c28ca8598b7475493842cc5e8599c2659a60b93843ac3ada525c2e44f8dd0b916670a966386e85e85c9b62244f9d25d80c74749f3a46e8e299d0bcb3a2b5a51c51ba675850ca9a55e4694ad08718f6959d5b460c6d4edaf2306d2a9a70818ec5832eceb16c28428296ce90a6948f1b110a1c376da565d6d3851f01265da3a7482dc7f13e1a69f9d65e85c833cc51fe6e81b133acb86d59d345a55b444c47cbcb2ea685c4b734c0855b45e54d1e467c67d4d344c738460c534628f218318ad2a267599654862d9d0b7b2a16e3fd8b2eec687c86748f32e54ada33a34a14b6744919508f674a94742dc39863a965bc6a4674e2b6a54adaa48ca96308d296ce8ce85c95ac6aca0ff392ca8b29c22c6d68b191331e2ca6a4ff634e906390a5bc5b4ce834c852b4a91d233a634b7aca152134cb04d0d34fcbd3acb5)
(k 7 10 0x5b41fc629722da14226c624c52e4cb18310a25c1e452ade2de699d617a1631fe5db5a2942b4c68ed2e42ec2f50f1f2ca9d21862da5c8b996333212234cf937416a31cb905d8b711f615892f2b69da33a47431c5a97233e2d4474c77ac5ccb19f2748374498a15cc17250850b922e6735892f42845e8458a1314cb3aca9)))))))
(br 156
(br 174
(br 172
(k 7 14 0x1da2ee11cc1143386c6830cb1b22b78f398b2fe64583060ce1b82c597f0b19662859171c2f62f65dda962cc896f19160de30d304e9866085988f1a67085bceb0bf97560cc70c1afec699a12631c31c316e78c75a5892ea5dc3866186197734c70d9b0c5ad2a1b1a18b34cb1ade1da0db3046689163430d0f0cd16e314c7031c831269f8f1b8675b065e8186e1b06176c8870d835fccb6745eccd84f98e5dc2ed6f06d8c762c7597760d73)
(br 202
(k 8 12 0x629971c17543143b4e90f3b5a65dc159435a1963d5c360ccbb3a0eb70c10e31ceb2eecbae612a1667587fb3a32cb986accb9661a636c8f3d5910c30c8b2e7587f82048516326ceb67462c1ca385df1dad485d5ab18373d9d59438475ae61da384214c69a134c2de7698736c30c2de769d61872dcd31c20cd1767698736dc10eb1c20c310a5b9a610a6db3a7aa860ed1fecb99d0c8b561891435bc6ed8379463b3a19a7f97a1761d52cad499d36c1b6a196633a6458316534cf50668c736c594d309f336322674ed8ceaca1264f98e7587a8c50ed09f725a9385734fc2fad59431860639c25b97d04eb3a61ccd60c3522dcbd18633465c30da138563032c9760c60c60dfb2145ec32c66b064d8b99a117365c334df89516337eceb06639d62fe16e685df0598d3186708db2545fc0c36fce165d873d549)
(br 177
(k 8 12 0x32ed48c39a732ebc865da935e0cb186186639da36d790db1362f2c4b227a8d79971a70d3922d686688f19ef99da1796a4668619426db3a3426a47a860cf564465cbbae6a68234c48c35bc342619893d4b98d897d31216ac585e9a73b268597595430598bb36c362c18cbb4e5b8c3b4219733c235870708dd234334cf60c2cc674bc98336d7f6b4352728dd1973ac5fcf50eb16a1831796b447b4a1b619d15da1284c7385890d09360b73345d9ba183674eb86dafe33cc730d49)
(br 187
(k 6 10 0x3161877dd9d19d0ed2d27a9ab1ab61d7960c0bc9dacbb62197385a50634f576431a7a976e78cb8e0bba19b65c3d4bb6a5ab5cc0f7b56d49b61cd7543b46db3a03b4c5794f1b52d599639e6757f036cf57645f5975cd53)
(k 8 13 0x36c3db56c4842b361761baa487a8375ab525c330c66c5947ab2e32e5957f0bcb362cacb8a60cb0e9645972fe4385957f765530db18633ce78ba90a06089e679363562de16569cdb19a5e8f56354302dc499c26982fceb0c73858306e96e3526d8a10cf1b616a499fe16e2e434c5a92612a509c2a181a95bd9d091595430d33066ac0c3352b7b3a0916b46a597595433acbd05e8934fccb853811a9f94e498d48cd2dcdd05bb2e4fcc70c705993ee18c68b298ecb82846a49366c0953ad8d0b931c9f4fce15cc3a21663db363561b618ed0ae61b6c193e0b79b62143fc9b6a43c66ad7970c1c2618d31b6e787085a9a134c2ec34c2dcbb7b4db63430c5d86d92e35e5b9baa183b5c11731a6fb85a42ca489a6e98cd86fd8d595736a405d9724a82ecdb1ecb31e338e19a3acb497b6acc370d4d3d58b)))))
(br 202
(br 190
(k 8 13 0x6394aa985895315365ce10c89862e6a9b021d605298675b5633e15a2c64d8cf96f5dca96740b13fc75bb2c787597b07899a1e2698bdb7e618f956432ee18dfb0e0b094a65ceb1fed585d4eb5cc1915bcb199a0b7b3adf8df86290e588c08c890e4c9d63b221cff7541865a4870eb1feecb1ea997a3ce8042f2e1861b1e14a65db306aceb65d692ee4385a8c718d3842e66ad7918a75b7e3321c2628392e19876343ace29e730ecb966ec829cf90c51d5674c3564cb04e8cd45c69cc305ab0621c3564ab4a2f212a5ab7e16a21c32e32ed590ef182a45a99631c66b7e58860dc335635660d99302a983563797a1d9334690bd254c33ac3ce4384ebb21e23a4c307598629c29c870e92ecb13fd49)
(br 198
(br 172
(k 6 10 0x352734bd93f0c4b5216650c764d0b16316538ed71c3b229d00b16f19ea3aa56cbfb021b217f3d59914348460ca1874ab6f182b4c33e58f)
(k 8 12 0x31e1b535ec19d61b52cc63daf3fc1753d5b32ee16a05894aba9663a4eb5cc3ac3ac704f55d4604cbaca14e31e5d4b2bce65cb318f0ff594c09d2bf86accb0b51bf2746685a8cd3b4f506684532c1da4c85a9c27ab320a56cccb834c6c9ea4e8348b1335215e419a364ff0b2b321a613a6c92a70866866aca0c32545e4cd364352d69972d21b365d751c31b16b452ac25e9d60bd334112669863325a8275a916ab4865cc30cd3b57506db6626470870b3213a265215e4f550c5941b634cf50c509536428662cd92f434cad1c908d1a6d999a7594e12616e3fcd91650f95a4e1049b322c25e8b085bad24a9d65a85cc594b331c5947a86059718e5e99a0f55ccd68951731611a4bd36ced4fc366b283d47085e8953acc30364c32dc11e759265a87056517a254ed31417a758ff07f98e7686c8d497a619d21960ed366639ea1d60e1114cb0c73d5995e55b))
(br 186
(br 118
(k 7 12 0x3120ff2c45e58960c3d431d991520eb24c6388b19a5e9860716b45e46295b8043d421ef392658c2fed98bcb4e6380c379cc73343d50f0e5f310f0ff06598e7ac0219658bb2a98758624b196a67826c6b4b12eecb86b59f58ccd0eb395430499d60b165c60c5998e6685946913e18e7a9b69f833ac1b3662559)
(br 102
(k 8 13 0x65c65c54ccb95b7ec9b0a98b5186758e531c56d771530ad1ea478d58ad50d9106ccd5a86fe8c558469ce4867b66332395430604b9996758f556d790bb96a1022c46184d8b729c34cb19e218e7a97a27e56c2984d90e34226cbb9ea5485dcc31632ee0e45d9b20ad29cdb3e45948b8758c729ce56743827588b9ca1f26c8911620b11867587f9ca1526d8758d597a35665b9232e0f5754b28f976439475bead98a61533ac16e6996a0cb17a758d930d5b13f0f550c674a1bb2c3b9a1fe16e6986ccb71fe6186cc7fbe616a34c4d90ea98b086996a9f82c4eb0539d65e8f550dad)
(k 8 13 0x16a2a62cca194e1b61fefa83d4a73a665cd5b661a75bcd5b9229830c6d9eac3862ab60b72045882986590e538286fc85db822ee2c4a96a4204759772dcff02049334c539ea2c210e3d43d4ff56c32e294eb50cac9860699eae082a4db0db0bd3acb77642dc32c9b0e52c450d7721c16e7f8c32ecad030cdb05e8f92d45dc63986699ea152176e08b73fc9d67463cd98a194e28661830d4358c6241361cab2962625a91d131214e7596e7f86d81264096a699ea18619d6a431cb73fc18e6d824c61b665dc639a67a93a1d63fc1d27f85e8cb3ac36c2dcd33d4c70a1bae3fd772b5ad)))
(br 178
(br 118
(k 7 10 0x5a8511122de35accbe617f2f2d6b7e2f22fec0bea0c390a638bc97330e5abb21b173c2ec754d8aee1f32f5a15bd43061b5a18323c31c7a9767b416a74b5acc84b8bd98ec085e9530d2b82c1b0ead814e0b32145e96e7599a2e61fe5998e18318f5cceb36d3f)
(br 102
(k 7 12 0x18f03e4db0729627f94e17a2c47c98609f9027596ad983665ecc0af2758e556c36c56cf51cac384fd7b302302ad8ad85d9662b66298b61dcd08b8a736c704604bd97a2f62f653a7ed98bcab617f2ccc5b0ed686383e48917a6187096a1fe0db3e45e98629ca983fcb54fd6f15b0d3186d687f87f94e9faf61861fe36c56cc360cb195361d9d)
(k 8 13 0x3142143ac709ca588cb8bb37e0d91d635a70b1e87834cf514327e7596e5a8c58349b32b6bc8618e915b05b96a7a9a631c728de2de6cc60ca9b0e30eadb822921eaef9872b6d393f11504fc812dc18a409d63a47046c445b2e16e479c25a85b8eb1c132e16e479c272b3a568618ada113ea6846a4e93fc181764fa92a2f6605b32b675838263c23cb734cb53d416a74858cb79ab65c2147285b96a9f9d616a3ac2ece5018dbb306728916a41363e831c7d20429ceb2dcff05b8e892216e409a67ab3a0b53a4394b906db3a1ca1262ccd96cc1b234d8f09136cc30510b720463cb11225a9d601064a88f2dcd32d4f505b85b96a408758e52c4ff6b4bd)))
(k 6 10 0x458b73ac0b79b2458b705ead22e6bc95a75831c69ae670b3a02d445a92568ce85ba925e9d6179274e16b431c5dc4d98b2b258427cac97a05886929d810552e6bca92758d68a9384cd)))))
(br 195
(br 177
(k 7 11 0x384c319719762465cb30cd1812d261b3a302c581f2d28c0966e998b183675915343345a82d49119a384c31a134a1ca33470b3a3a5970c51d235aceafe16e0e12dd9d0b73b4332dd85bb621cad399abc86b4db0bb32ea6b16b28ce833470acabc98b18f50d7d)
(br 122
(k 8 14 0x23c4a9b21b24c9f23ca374a92f63166a4b48b49912a5c507098633ec486cb222926b5811b434c644bcaee604172c08265ad292bcc3a42830cbdb5a186a48d9b021ad6cc31e7c9863b5913341da1b618e768daf686e8c31796cc18e768dd60da50ed0a995b3064d98666860d795dc5346b436c59a96d9b16b286243b41dcc36a433eb38b297b386c5b5a0b734c538d98db31e619f2a683e4a1b16136bb8d68dd1c23fc3646385da866db3e11e2ccbf98b29c6242dd971a606d30c639c25aad23f22ee528e2ba26241b6cf97b6b434ccf8bbb8a33ec4a426740e114a3b4c30bb36c535b512114d6d4c567d8f5e58d189063942a982e97b30c6243663fc6707d18a4d94e2421b26e82b6d09891dcc730d810b30e6b124989f1ad31229cdb1ad1f213e19d26c4998ead83346286c8db27d8d1baa1986cf8ce9911a51a1675435dd75)
(br 112
(k 8 13 0x292162d982c49360c7042858d54c16a5f8be926292196285c32cd9f0e2ab61ab2cccb8c19a16741f26281bcc36755b1531860c3292ec82e4db0cd30ca11dc62af2a68ec8bc96763c7f8684f91cae9863861b1e3fd8314d18a5fc664c1ac2d9aca18f74ccb8d3b3a296b38ed94b063b06a4ac2beb023565845e4634d917d1ab634cb54c2a6584db0b72a66585357904d96ead986c18c6a86bb85a58d06d8c30e8b826b493635ab1692c2ce872cd6a9ac08a68698635ad535b35958b)
(k 8 14 0x1651a662c62cbca9a14d2dc6d81dab2ab661b061b632c704605790c31b6ceb7e285530ba97d1b2cea862ca2caa4836c639caa68a686ccc4afaa4b860bb356675751790e697abab5239a34a68565604364908a9534356be8beb522fac0a921d2392d69651d317967c6da9ad987485087899611614262cdd3654d060b8e0dd625ab09b11ecf8375756055b70cc30dd0e51b25d82a4dd1da658db1751ad2eeb28d59ad2caa4831cdd1daa69860d58b17457d04ca9a342265ad0b97440e51c45bb5a1ca375d12c4cd8bab12d48364bb1422fab08284dd1753a4916049360c362b08ba94d244bb8e48d58b35845a4365750d9534910dd16529a48b021ab6a4beaeeec83746db52352fe8728db0e526c38872d9d356bbb920d20c737589244a154cff))))
(br 188
(br 177
(k 7 12 0x6cb4e5cccd05c8e165c0b72e46cce13946f34e0f52dc0b5384b72b59d1971821b3665dd33a0a131c31d97176d3850ae6668d88458cd52c32e69d9954ced5942743a2ea8d493ace86d99a33a594c49da0c33f667c9b066ae658a861e23d44e87ab3a0594b91eaea98e768cd52d7516f1e218b2fe5ddbb17f6ccd3aca0b50b5384cf5cd7d)
(br 187
(br 166
(k 8 13 0x3ac70b661c27f86287f36c312528991e2274ed0b28f56c4b499f205c119f0cf9d1385810d890f1d6c0969714704ce8334cb167365ab7f421e1ea6cb5619e19ecd8edb2ec086cce15a43fc6d85533a3a2e086799733a704c30ed0c36cd830ed076b5e6dae6cfbaa548c08db1810db52d830c0b761bb73dab0a72cac19fe0d97243a2ce9e21b234c619c210215b30d9f35e7ab66d682ed9d0e11d63643ac3b4cd1531667f98ec082c4a75a429cc181766d9062cd7367ce5)
(k 8 11 0x70b8a684a10e1364824ce8d68d6875b3ae7b321da684366d68878ff6745cc619daccab60ee34236c7a8ff67436c3fc29cdb154cd1430c760ced52d650a18cf8cf99a18e67ce15cca10e51c234c6ecb7865da90eb295ab54ccb5f40693d49906393a7082b4629960d914ad99a93d5d11ab2e6c48cd9b31536bc0d4ab67ab666bd8115b104b9e7f5536adad0668be9c2508d98d6aa60e108d165d1674b99960ed1a636c990c71a6709eacc82fab98d93ac1a636c3644eb8a4c85b8c30db31436c9d624f54858d))
(br 197
(k 7 13 0x332142be8e886d86cd993857319b18627c744c53d58d0181705ad2fad986d8c73b5650f38db09360d653fc3b4d68314db634f552c0eb30cff0eab9ec7831c19c638865ec629d60a930c1b2678a5926ff85ed652e6639c21867fc4b86198e7a8314b297331c7f830ca10c524ceb09718e7a8a60729d61d631ce124c152da9b20a930cf50f5b30eb0c098e3fc18e729d6498ea82e4cd704f53b54d)
(br 192
(br 112
(k 8 13 0x56c3accf83fbbe2e663ccfab62a627c524b119b7141cd31d9775432c698e698ed6b6619e65cc783345c99e1b32c4a9b2e59824c755a167d7322c17254831d53162729da21e0cd43c9b0cd0da19aa48a92c40db1b5ad09d1cd70433dd52a5cf06689d2a4a483d5b31b61ea768da63986a6822ce50e51a76b4cd03698e16266854dcd394ed0cd0cd066b1e36b5a05cb9e569caa6aca15b366e886d8f51622fc56852ca9bbe3b43d5b32cc3b4a68568f556cc30ff0d93d4596b58d)
(k 7 12 0xcd0e5136768b2876b1af18ba98d2ca6280ed2c46198aba8668ed594744d6b1aad94909319f34e768498ce94a3b4290cd1da1da6184d96ebd8334ba95262a9a19d15a335d10e509d3a431c664cb3b4b10e90a7394668e69dab28b2833c4cbc6a98bd9d6186594ed5341363a5d11530e91da4d8596b490b1a7f82b64e866a42c6866aca13a7043046d29229253ba218e5945242e4cd85cba254a9ad083685c90a5942743646d09d4858d264f5))
(k 8 15 0x3b43b4624f1296be826b1a19aa683e881152ce865d4d31a342534c6b3a6c84d96129a0a13346d46d0c34858d63c3b4d599d1691970d96ad7553478c36d8f09909d285c106d66430d21634f506ad4b3946ed990b11820e1664a185dab65a9da1ca2854d06198e2f6665a73356518318d29a61813661a9a2b626ca1b1a6c8334409e263430cd96745d436c67b1a3646cd5b18909b0d911ac6986a6b1e30662461861838466bc6744b10b10c769d9d03c4b17443c5ad6cd7d52406c93661831ce170436c6584d9864683b4539525cbaa0a927c27c6d94e1da136d584789b234c33341864d830ce0b665ccad98eba8315d131215b30c3fc768619b6d586ad4338636a704fbb66c79af1b314d0931da4fb565a5e30cb1b63b25d4c306d846987009d97541c236d433863a2705b363cd7860861b6619a52ced78c596b456c5386d932625210639c21b6385d16658d3d59f)))))
(br 118
(br 178
(k 8 13 0x1cd29a618ba96f175765530a685da7ed8b0619a30c16f0fe5996a67a8608f3766394d1660cb05bbae418c36fcd8b06332535730c18b7aea75865d6f6c46a434a66dcf7058d50d771610b31ea3943146d8cf33432e4d8cb9fe63859870ace17a1eadf8534b11b42f4db314eb54c15a314748c797b74d5b04b98a1622f4cd0f99366087a89b0b1384c754cc319934a6a4b083adab2b61763ad3f59d8360411e75861b561a13525ebaa087bb2d686b4bd684754d6b5219a22cd4b82c686d8d99663eec1a9618e3562e4eb0c71d6ea86688170431cbd9caa6b1632e1ad62d81072a9a1d6a1b4219769c22cbf9976ec2d45e8e56c58907a5a531260495143394ccb6a2f66243359919711663db16742d41d531d8b53409333cb51976c5436a563)
(br 190
(k 7 11 0xe52a65642a6678ea9632b254cc73840a933dd51ca0c73854b18d5643b6ec9bf54d810d58e52a645d9d0eb0db30c58d536a418e18231cc306d98a75aa6c08bb94b2a635a52c18ebbaa6538bb94b0448c32c55326ccd0c098631219ec0b1a186b7ab25e85dce516f2c62dec08332c0b86ec8c696f0c5605bf54c302668674c718d334e152c0cf31ec696f2f45dd99564cb)
(br 186
(k 8 12 0x604c70b31762d4cb02a663b3a5e8b99961b632df73342a6374ac96331c54ceb0a71d62c62b275926b9863dad3122b4186638c09d66e817f604eb374c52f45cc704b085cd596d42dcad2cc70cb9ace2ee0f2ac963314cb18d03cb1a5d85cd8d31c2ec59cc73742cc2dc5cd676bc6299610e15261823ca92864f8644b9b5e1a96354320c27cb5334f576c27c32e669ab5dc16f332cd98618d2f57756438a6681f4cb0bd97a5cdc529ad4854ccc8e57145fcadb5ac09622e62e6c08a685e8a9374f5625cd)
(k 8 12 0xe50eaac60c51b47b414b36cb9754a93d43142eeb39ca65b122f62ce5ed731771975ccbdb8218e3ac6685999672b2214a1ea668624913146944e8a990a0cf2edd5254384734428cd0b9070b8ac18a98c365dc10adaa62e5d53d4274625a51a513ace861953734624186758ad98e70b8209211e5cbaa4995219e2a6638c585cae668478c18e49b5ecb96672b0218367c6ac68470ae6c581d6c797a1b563c385a56b58106798f7540b3384c73d45fcbd8b30b32f6d99831c3306306b3833dc32cccb6641721d649b7e3122eed99663065dd431811a963c23c5dcbb0f1b66312e1b02e685c86797f674c0b7e6197aac8478b992608f24dbf1663341e40c724ce16fc36a7a9226283ad730619892a6639ea0db19e5d86fcf50f55ccc7754955358d))))
(br 139
(br 112
(k 7 10 0x3949d2d216a2ee698bb98b18e6e8e099a1f52e6b1834c63a96c58d08ff5dd9d59416f30cb51a6142594b994931c63c18eac9535cca4b922de60cb99596741ac4985abce1fc306394cb186cf8a997314232c6054931db35f431c6586c8c71965983658b0b3604d30bf0b332c3fcd98beba2c08beaeea9834d65095365430ce9961662942e42948d254d95658d)
(k 8 12 0x7886645e9d2c685e84d8db535631490912846c8f10a52fa32ea185fd65524e90eb97f63431a6c9e2063b1a2d2beb0218e3659d3a55930c524374d918e18e6d831cd0aea594528639b617b18e72afabb8c68c699d32c34cf1069af631ce5564cd0a717e14e1fcbb0cd3060c196e498cd2fc58c17aa993619d19d5947d18335e50926638ce98b1612b2c1829d6550cdb39431a6186c81fd671775f450d65304db0c58c0ba6498d48b284d89330d7d60ccb98e7484b8bf029c690a117e29c9530c67467567142659b21536046056918d2961b62fc91302b28a58a9b02be98209714e6d8c6848b321b45f54930ccd0b29260cbb125949358c2542dd4930c1fc548cb8cbb025dc9b54cc7374ff))
(k 8 13 0x5a41b25bd8b63411e5e8cd19d0dd6256306d8c19fee7865cff5bd775946341626346933462ce11630ceadebbaca2c26741d6c78c7b661b6ceb521d636c3ad9d334bd5f46041b30bd1c26d8ff744c7b02c684d87f87583ace936c7d4ff254585b360432eceac6b282f4690e4bce509d919158c5bcd58cb5dc322d98b78758f6ceb02beaa616e0693346a4bf8690dd17f6b49505b96a3359d58d655241bac187f8cb126cb83146eb02302498758c70f95a4c69eac585887a9f2c88a4b920cb97d09d604e12a41bc3344e9b67cb3a059b221b2352604c69eac5b661a63643d46c952ce87a19618b0ad605970a960c58ccf0e1196be8de0dd33a24462b02152708f50c5b1e5f56324c5245c8eb167364284dd3fc690d90d48992842dcc73fc302244a10c0926628cf9b27586ac628639420c760431cc691e6cb1633eb39c206f136b48c09890e11ba1664d8aa1c236bda1b21c208f2ecd96ac364b9634f52554d)))))))
(br 164
(br 174
(br 195
(k 8 15 0x604604474475ab24c9b06ed957746248eb52181384749a11fe1a16047f9bacd868af6618176354db2f617ecd89b05b8db6246fc36dab27ceb2cc624ca8758c70a13744d94e0e931c6e97647c16a22c47b2e1d6538508e93759b0ca94ebd986e186acb7b520d565c30ceb1975f5950759b6b6a8619707f8709866386184f8e1244eb6758103847296e334ff1bf3ac3a4c4875b3a50c6fc1d26391f1941d247dc3374c365d950d50c4976354b75b58301aad0b06ce83fd9d2f616d6ec32aeb8ff675837943066d82a45ab1235424cc19c25b8cd97b3fdcf296898668ca9c21c2376b29ca1a9286cbbae2f61831837a43adfb6ed953240e928446b1235ab283a45098e618c186649365dd705986396e2edbb0c71c23ad891aafd9b61896a41db72597386d685ec63af25bda73fc0d538469c54986639d70cd06199a7091a18319d30dc36543866a58917b354e568563)
(br 206
(br 117
(k 7 11 0x1a630cb1afe3766bc186c0b56bd8564a11952feea86496f6fd830e10e10a160c2a46966c2f6899430a160c9f0e159413e34c8998366c376b1995595fb2145e4356c4bf65fcbd8b29bf0cb70c284df8b2c225fb064d85b86d98970ca18df84bb025b5830cbb121962fc5bacab1829c691162f42749530cdd065c53986e18cbac613e3846fc5f95213f6fc9305e86970cc360cc7)
(k 8 14 0x6986997a3062b2604c190a6d8ac82f68787afb85eca12fc296cb99b2f6d499e14b32e60c933c434c152fb99e748654d49471a41b689822cd558da108718326c31d6356433c649e2668345591922da32460d5926c1b6f28d0ac6122ac9d2618cd8e988904b97a2ec66aca30219b2c630d8105992ebfb4e09b5fc8970c911ab0f166d6902ccbf3941365f8899633066584d98678af612616e61854ac630658ce51d2639fe2c609526e564b194261830cb1959284b31630d59592c65fca130c3367f8c32c65993a13a6984688b09513a03549558c7d284b70d104493ab486799b5ec2c6f498e599ca18e1a427c4d96e1832264f8639425f8c28a3afe11626d7b1630cf30cc72cccd0c4ac67043fc65d6323c19eb69633445ec296cb99b306fa8bdb82898705130356a59837d419eeab4ed0b120c760c9f1c50571a16a4c730d812a46546acb4869a8e1793065f89b2dd6d189186325632d4e1))
(br 74
(br 228
(k 7 11 0xbd82ccd50c72f6166cd9fe72860465d9544c5f4ff01164d98e5e8a9474e902f669b5e5e8bd94337417a30d7b16a749d618e16a618508d509d7140548a16059731d4d6bc152be9831862d54305485496a4c8cd863b2ea684e9aa598618284459525984f8d318658cb53a4e1)
(k 8 12 0x1e2ec97356430c58c376c1ab2d2b0a2c614b50c5ccd5b5e5fda90c198e34e384c36059719730647c5fcab8729aa18e6c5a76bc1c254869d592ec5a9d2cc831ce10bb1862dc990c1ad2375b117d0eb375c503ac7096e5f58323c75c6e8d5ae60d8a7e73daf32ec1a862f660c3b2ac8923323b2c0afa1ad65d0f0beb2e459d2ca86241d658cb765583061b12bd8699bf3560cf35a7159b07096ecab06c08d58dd3020d7b1250af6d482c6d38734dd29670b0232a1c2c0b06cb8c1861b86bfbbe30a1a561469c35a70b2ec48c18c28c196e7f8db6656305cd856947fc244e16655902dcdfb2ec18d899b06c4e9176dfb06c28d883fdcf1baa186adcf18e5983fdb13a5730b99836fc47d0f5fd950df9ab66c3a60eb744e166c2dd9560c66d850e10e134c6acc32c6bf86bc74b0638a3fdab5cc714d583748fbe652da70e68c2b8af699938597605f5))
(br 228
(k 8 12 0x1fe1762f6598bca2617b564cd354e511d05e96331c6e9867586c5852c634e5ccc288e89f0dd30c99604374b98df84cb62c2b2a7481d26392213e1b627c285a931c6a46398654834d690c35ec26ceb07b1261261bcc331cb30d5b5219ea38caafa5a9c21d613a2d4e105a8db44c166639fe3ad9b01a6e293206396e4ea9a7085ecbd0b317e709d28e859831ceb3a409d5cca916a7093e3f82f6d4979039470b8a3a5e50a11d26eb0230222608b71474b02d79a96159b0b188eb52fe8b18714be986c09ba2c6336c0b0a2f2b6b2e17f2f4668e28d53940a913a59b8a7084c85f8bb2741b16149d2f4e965469)
(k 8 13 0x52c1d66dafe1d61a22f4ff66c33c33c624cb0d69c5604850b5196a5b3689844cd116a16a878215131d60bd3adab2dcd30b6b12a183a4acb2a0b7b5e898ff73c60426474b2a6e86acb686db2ad695919b2ca7f98eb98b797f06ecc70cf625fb070bd25b8624a90b72f4ff0d8b2a376386d8b120c71c5ad36d970e10639c2d0870c638a9384db0c49527fb4eb186797905f8cf0a132ccbb0205099666daf5ed1302ed7969c2f2d397f664ca878cfd9923025e4ff65d6311307585a9c2d485ed131c217a7596e8e870913234d31811fe2fe35ebdb522f61b15e56369c24c14e499d650c2f260547192126759a616d2f45fa261fe1923fc3acb6ab263986cd831d8903fd796c5630e2af2b69a9060dc53742f2e2adac0b2e3060cd2f460cbf51c66c5edbf306ac8c1838b2e6a4302cba1e362354cd325951a5df)))))
(br 195
(br 97
(br 120
(k 7 12 0x1923a474cd116d50c1fe35666500b1e6a8d29a246823cbf34c0ff6141fec2b2ace813a7a9aabe8615635345c4286b8ba2b68534b6b1e1695b57d192091312bd8bda427f8ce97d192748449a6f29361523a429c5f9a6588be8eb0e91a5674ff031ec49b25a8cb5b561)
(br 138
(k 6 9 0x5e42ed8f14a1426482d48f44c1262948b06e8bb154d3942b184789f0951162244f8aa16231ca904792611e669a61832c64981ccc0992374a12dceb)
(br 180
(k 7 11 0x5e86fca75bc2f44a9760e11741c2ce9853a45b54d2a45bc1aa8e84aa9a5d84b8d31d690811a70b3a1a13d4604e1534a975412a2f4b78649766c8a686a54d3841c2be9d2548da1d60e1724a90ceafa5343adbf070a9a5f46d0a71796fc3846eb2e47d576043546b58523ab7818e6a9ea374bb27422654858ce92ec16e5f56d5bcb5)
(br 144
(k 6 10 0x34c5f460cb7adaa181aa4d8b10b519a638ee19abdaf21362c4639667a8548ec8b296d6c4604b7b12e08588c75e42de2c26686eb4af489f50ceb)
(k 8 12 0xd9ae28e9950cd9ab50c47db35b465c3a5830d52da8f88fafe19750c7491f655630509ba0fa234b88bcab6668898a518e54af61ab1ab7242dc77374b0ade2da58423ac49611326e88e8cb91f5b4a91b32c65d8b082dcff3426eade1a70be9c22eb3a28676d610d38758e11759d1aa1d63856114c17d2cace9795ed5b3359919d0dd6146143851f534b681c2cea3a23e2c2192c1aa6a6baa1c247c1ccdd0caab644c5e5b367c6ccc78d5a9a5b5830b68fa1c2654c70cb374256943a431c5e8dd6146c4b0ada1c22944aa9a29a69469ca696123ef6b1e29a0a129ccb09b69cff1b467c898e0b060c71ba50aa65fc2842fec2a3e584731524e86ad4d070a3eb08162a69613e4534f505091e2fa2dc8b3845516d0ff0c71d6beb3a16e17d7640d2beb3a1095ae081759d2c25e86c87f9ba04b89b535793d43668f96f385a733581)))))
(br 127
(br 89
(k 7 8 0x5d81c263aa6548324eb48429c6d870cc294e75854c8b11e116c09c26686a85fa2e19a1aa5094e1762fcd13c424c2c4cd0bb354164c70bb046926cf9a20db25c5b854dab31c991532ca0a170d9f0630a9734234e19532858529ce5)
(k 8 13 0xcd29ceb06692e6d81322b96e1a21692c4c4952539962f211e29cf10b694d364b49ca5d8594d91e21ca16918ebea3e1ca725793441aa1968e9b217d74c31c5b9c2729321962fc23a638bf1d4474a10bf0ea285a90eb2dc165394c7152be94e4986cd6905b4bb6cc499ca08f364594b498e0bf364669b62ed171890bb0cb1761e24692636d9d02eadabc9a20749794746a82dc73234d90639aa624e52656307294e0b75e4508cd05094e789960a72843c41425384991672af25f8c48694c29e24683a4d96541fc2f4b69b27282c4930db2f2688c194eb497689866836490874d7d224b294e6d85c4588ad5e4264a10899815e4242d486d913604a129ccb0788d50a72859d1d236614d285815e4bf02c91617a4d85094e1b622c2a4c0936218ca8beb022f2d98c0b620e55f4a687f152378b28cb2f49331d53))
(br 109
(k 8 12 0x1ab2a6c0a9a34ab6833ec1963694142a98abada2a6beb0272834a2156d364f51ad1795b42fa166b69caf28728e9585130891c22fa3481d2728d969458d155946ac3f85487360c9f3ac0c0a9a3065e4a1ada6c859446b32604cd3d42cab484799a70a2e18133458c5343794b2cc604b68cd226bc9ea1a611e27cc099a709a20698b33e59f049b3e7a85b466b022da275690b32f27a81659f30a7287c84286f395e50cd0335d3734e50e56756144c54c334b685b8cd6556502dcb33349f3aca7)
(br 91
(k 8 13 0x1ea3841cc59b66306584b4850b0218173c6a8b33d416d26581152306669c28984091d16a16a508385690cd3957907a8e124cb358c1eaa18334708534b690a7aaf20f52cc0c0a9a5b4853d434ac09c2bc8e6d98c09611cf3d456ccb9c2899a60d61793d424cb326c15269ce11ea0f524cb358cc71712f644c2f250c30a2a3021923751507c654728898b3704226c0af236622acaa86df84f8c1b823626257911d11227d4369414d2ca429b217930a8e84fb028a8e5284990398b6926c18594bea265082da39b061a53648a96944c24d6367458cbd9135e46fc5f4b6b06a196a16633633624de744c2e269850966e186c8e519d2da5a88104d87332d1309b24d830d916660d4329ceb)
(k 8 14 0x5d8708f554c1eab19661b23a466859854c66b024d9c26987a84d84d8a12fce132c17e5a43325a5b35b42c45fb027085f499153366e682facb96aa19793d429660c5b5790be94e3325281fc529662fa5097a72a260d51dc2fa688d544c1fcb19667a84c8d117e7099609b5945e46ad830b518169c9b1173be3022c8c0a1e1ba67443d791bcd3ac67085980d526ca71dd793d4c70c708f09711ed98649661852424b99612122ab28cb31c990a99a60de4b84fca91ca4544798e5a85981bdb33aea9865a261a62a65e8860b131c284bd60ca73ac930e12a633e2583855326c6ac3849b0708f526d5331c2f2cc9c735237e2fa4c8be94ec085fb2a35624c1c45d0c926432c3894e14e19a2fd9554c2dad58d593229dc32cc284c4863cbeb021cc990668e61b24994ec1835a5a9536ac09b294cd29d433ac9f)))))
(br 188
(br 192
(br 182
(k 7 11 0x36667b361e2cf81b4529b24543a23c5b3335ad0cd9ad6cda10b134228eff8d09c9078877d9b7060534ad99963ca72cd0b4ed881ca44cdb0709263685d2a4568394cf2ddc50a515206c90a334e17d40c7334e11a129a21e31cad395a70b13c59d)
(br 166
(k 8 12 0x3f8cb9a1754324eb065cd0baa329c20698c730ce127427461a2a05336c366cf99735a2e6a99ab3ac19ec28e1b3a1a431d5b0c31cf18531db30cf1ec8b0ceb56689c266889449026c638da4547f1a10cf67d5b744614ce82843e477734ceb565a49d3643ac31d730cf3e43ac31c679c25881c249b6619ec78ff54c564a98f9067a265894e0abaa66587f98e0658c76cc6cc6d61434c31c692b5d10cb0c71662a665b0a1963fc7595a4e93219f38489889aa6226589a27280a926c42b3a64867869cc954c33c9f73c0f6324eb2c4f1)
(k 8 14 0x1ad0e51921d6568cd6746c47146d9d20e50a13845d07098e45ce96740c35a49d0eb45431c708a711518e61b3a56856ce6b2a35ad88708618d3336ac831c2b48b38431ce569c324f1674cd6146743626c9ea192334eb1ab3a4214d899d016e4c8fe1c56955b32c2dcd33d42fc5d8d33a40ad8d3265c5085674d908533a669c20c94541523845f8c927c654ac8c91c25bb7e334eb73c4843ac6993a1d66699d2c46ac7082b23249b3a43a4649d619d38a6c85099270b7e1d610a7096e2b2384cd31d1d)))
(br 180
(k 8 13 0x1d52a54d09d16abe833acba962a4e10e2b0a38a6657d0619f265cbb1ad0ad16a65d7d19719776d857242a4648df9d28a8648f924216e1b27cb62d2a3a342185385ad0615976cc7c8cb9ad2dd1d58c02c4ff6cddb5f40f16b54d0b534abe9ea1e9694be8d6861b7e34a7c86edb35f5db1a57051d67c6742d4d2915474454455432421bb67c32e45b7e3e51d0ccb663562ec714a963c75419656b92cbafaed837e43cc91622359d1215f4f16541b2d28e5066da132c3441a242b3a2fa7254d384a907893e1e2394cb0699a21a2729c25681c25b90a1c50f9684e08d1384e52c42de2a4e11c93827145fcd533abe86c47d59d0f43d45bce11fcb70ad053354f92d56d)
(br 189
(k 7 12 0x18332a22a6c5135940c380430cd556d850899aa34a33210ad2a26b2bba1d21836cccab8a2c66546561126c3343c8a51a263832ad2b7e335990b70cd185294eb48433c26c6398619a31c618b29ab32a5b9d68aa3a1ab3063e51d1ca23a8a8475a51ca455631c32266ecb1867b3e394152e48e545433443ce91633959969c19e334cab0a78b3a19b1ca162cf9e22b20b7564e50e4b56394eb4554d)
(br 177
(k 7 11 0x34a484d5072b0ad89c92e20cb35434e65c61b66b2bba0cd3ac34e66aca0cf6c5856b43c47283fc649e2d882de729c22b43c4cd6641b234e66b4a14b38469ccd665650cd4559d17f2e232a5b8679f233a1aab899a16e1c266b3206c936508324b53ad150eb4851d11505ba2ae48fa9cb07f8db3345b9aad281fe684e51fc334d50d399a36c7d4cf879dd169db3675990d399a0cb8cf1fe66b66368f90d39fe36c5b8729f2e58674cd19e395a16c56d)
(k 8 14 0x54c0f96c56d1a511d6c59d11d186cab662da724675b10b68668f15f5b30335f55b59d6658f0ccb760e56741e2beb32898d29db1e21b16cc3ac698c36acb50e1b4a70ada0e4b56d2b2acb865c3adab654724d29971c9665b35cc6942da6799502c57d655730bea3a0f963cbeadad5b920eb28678b3a0788f53557d2da33a5b5b11c9065874962be9e2cc8728ecb2ad285a98f0e49d52d595455b367c362668d8b3a0e519accb2e1215f46759b5640e1226e2870b3ad28704f51e2d88d9869bbecc8d883fccb1b136c59b86bf8674714ceb66d286cccd6c58309b0f11ea385b30931a636267a26cbada0ad19a189674e56143d41fe7899e07f9aa3a5b3159674e55f46646a9b12e20f9355c906c4cd3c59d5b59f52c624ce890afa1156741a6bea9605299d6657d2c59f0d2b8a6241a654ceb186ef8c7999113199362a9b2ee48fa8a70d39ca418bf1a5362cd80cd364ff38afa9a16ad9d5b56f)))))
(br 202
(br 90
(k 8 13 0x3d414ecb91d2dad88be88985f4b9b565dbda23e5f4c2b92cc850c8fada23e3a2664d99716bcecafad28618e908b19a26c50c29db11436962b3ad150e50cd1992dc3847a926698324f10cd664395a53ad3f11f1c96741861f259a3ab88d291509547414c8fadac18788e795a1973c49d0bd3ac384384eb1ead687091f5b5850649d63943acbd025c6887a8749865db56c781d263b7650d9776c2a630d131ea196759e2bead222a33445414a8a9d6ce8332529d61d260d135f4226b48898d12cd1d5ec3a47581d7615b35fc30a668c363c614bdb6a8f8bf87ecc969c5cc478bf976d98cc9151ad69433c61976c7aca16e33c0b333ccd0e11d261a3e0f55a4c765c0c31d229b660f16b48e92a0f16c59d60d63)
(br 83
(k 8 13 0x2cdb37b4e4850db3392e18548f16c43351503fce50cd3ad430ff1653acc4966d285ccb30eb50d9905d9b21d66688f9e20eb5cc19a8fafe5f43d419a8a9d62fa7893e19d286cf8e6f488f996ab83a654847ccb3c444d1566ccb8599430728f1674e98e48f116665b2ebe8394ff1a53ac8fb06b486acbf874d1d60c3acbe832ceb4747d1131d33063989f23d9d0b719a1ca1f24e863961335850f50b719a75a3a19770cd58b0b3ebe9661b23c433422c5b8cd66cbe9fe8fb02075b02294c30eb1e28988985b9a63587fa3e22a185354e49cd3343d466c619d68e8394990899ca3c4d55f41fe7285f4ff3c427c5b84f8b766c2dcc33ad9d2cd7b)
(br 97
(k 8 14 0x1712fad591f11508aada5fc4a878ae2d2bd23846748f99609f12ac78c90e11d254832d97306788375970f15f43c5837545b43c45495b12ac184a8384e92a42a45e8ad3c57d6941d61aa1cda50632a4374bb0d51a678afa23e2f42ccf16149d074a265b42dcb29d68aad20dd364375d509f13248431ca96940e16bc8f1664e8708b3334074ae2d297a1662f49d1c51b3585210b0b4a19634c9d3c46cc765712b615b6ac6adc90eb60c6ac60dd967d9d0c7b6656d613357d0548f11baf685681c263b2e598ac8ad95a2951f3346ccce8b30e147c9d6141cc1a678ba637e34c78b4e8ab020639666a8e90599aa3a5c904d9c213ab48c19e24559d0725ad33a4e8c099a0b49e23ac8b19a8a8d2242364d287091d2749506bc6ab4a6c8d29e208eb2ec099a1e23ad155c56309d09d3c41e2beb024541c23c4cf2cc3c43c46c8dfafed28348c7ab66fd153a57b)
(k 8 11 0x34a6c8f122a0cb93634ce90a93842ec65876c9b166639ea0a931c788bb3fd691831761cf3642146e99a6d82ca3a5a536460d6931d630c49b634c1ba3a4c71b61b634c7374c3a49f05b97d2a42fa549a605998e8e9b21c12b2ce99a7081525f4e1674364b332d810dd0d78c7099375a536419d604e13345a4b18c48728cd724356c7983695430b4b92ceada15234a788c0854d812f67f85ecb344ce51992f623e0456ec59b3a14ab0b0266afa19e2cc668f1454d1))))
(br 139
(br 192
(k 7 12 0x6e9151a633436c67cf92960ff674dd36430c699e20f51d2638454c297d3a43341426396e6e9860ff62419d614c730cdb0364dd30c1867a9b61b23c4d31cdd304d9d208f2c26c8ac9d26193e1521ba36ccd0a11666c99630a5f45b4be9521662da1d2be9526986994b1c135e63829631c552842a48567435a6749d614b69b20be88570431c5fd855659d334e1)
(k 8 13 0x356cf9975b466c5b59761431ccf8699e2be87886c9b619f364cb0930cd6648a98ec1830d7f1712fad988a8be9433d59f0c7973694ccab231e19a1c26d8d09ab30d430e10c33c59d5b55705a9a60509962ecd93fc33a284d90b09b27f85999d5b460d5930c2b210e30de334c30ae4ae607894253b06cfade197306eb860d9d5fc8a818354cbfb3a6c8a1860ce1674cd6642ec2c4c33c5631a535a1d20bb1545e966c28cb8709522d57d05f4c73a5830cbb0a32ebe8748749861d232ebe8f92cd7f0e91af6942a4384b55f5836cc17a274d90dd0c3364f509d08f2d4549c20e12a40b33549d2ec29a548c293a6c8f13fda90e10cb9c2598699d236660c36659b0a1e2be9fe183366be8bea862fa30ad99667ab3e3060c360d431c90f938232ebe9851c163db32cc6cc73cd2afe1976cd8f6756d0ceb2e1a12ec30c36cbb0db79d9763c18631c74b2ebf98358d69))
(br 104
(k 8 11 0x1817143aeb895b6242fe5bcc08c09c28eb3a189166bd8ce8cf8e61ca33d130669c23c4c36054d047c9307a95215323c2949f334db1cc31c548f103858123ad5865d8154cbf99a61858827ccd1e239435b3a0cf394b344d7d17f17f62417f364f51bab887291d67411d6757b1b32f6b498916919e13e4781226e9fe8f87a9cd0b12c247db32cc3fc374728de3563953f0c93c59d6054d181171392bf8b79a12e21fe30c1b6a5b66c1a8613e1e23d652cb332c1b2395e91961f25ab060c32a4568d50ff1ac30c1e2f595a354b35fd9d5b5b1)
(k 8 13 0x16d03ba423c58558c5fc2daa18e960cc2ad229a5942cc33ce96157b0d4a9a1d247d8511f5b58103c5692f61bac0a9a1d63a47c88a932c28374b11323e56d72437418e2c4a93ac0c79623251d454e90c93c59d07896930208f99a38b92c28615632f62f6b48c287f9ba38275b02a68649850c098527569064b0213a26cb0b0a7883a5134559d06e8db3348aada34818eb1aca18e5ecb7b523d42de6eb3217b3ac614f54842f62f674a3a8a8549130eb6a43ac2a4e9474534a18a69667aad21210eb08f1667a9b2a685e8a919717a3744e9b24858511d1d68ab024a8bd875b0218f5bc5eccfa2a16e3fd8103a4d937465cc76951d08aaf6074a2a8e9a95a42de6cac6b2865d811970638dd33d9f0639663a5696cc19acb8cf0cb6042d5691e2b1b0a12636cb18d598519d685815b571)))))))
(br 144
(br 174
(br 117
(k 7 12 0x2e60db3d425d8115919b0ceff8c597b25c2f5c334c6544d8dd60d47059d976a439a375c106598a705850dd0648c531c5092a61d8b6040b3b06c3992b281772e4c92545dc65c13233985605c17257353410e27c4d1831860619ba36c630db23c2de23d8b06d8c36a5977fc8905cb5a18d6a46ad7965da70db27cf518d5cd43)
(k 8 13 0xd4a3e2d24e86a479026da91e47724c9b8cd14b04f936a19761062c63144d9264dcc70d885c9aa16352cc714b26e5dae20c49266394361cdb03558b5e41cc1865b8c51532cda716ae682dc26d970b7635a925418d5643525a57d2f4930c4b0e1d362d7136d4b078d4b21c24c9b14b2fe1b6538bcaae12636c9762d4734c51ca985c4d50b6a8660ad20c39526d93706097530c6da86c49ba032e43ac6a594d32c55ca68ab84d9eaa198629a2ec2967f96332c13225d4326e3a65358730cd103fd897942e4669435b43fc7f0c098552c5c92a2c61fef289507fb12b6ae267851cbd0bd24c2eeac97219e668648ac981534c334cf1))
(br 178
(k 8 12 0xb186d9ea12a0a66d8628d9062b024a9d6a68322f49d96cc3e4c4b061923e436416ec89f25399a0a73346c85a4f298a62ceb0c4ac21f25a4b913272b020db1990c29d329d812cdb316d0eb14ec0b069f81a6499ea0c49367f9ca0711b27a854cff0c29b27a94e6da96c38334f518b58c166d9875b060d9ae634cc50cd1ca0cd6cceb2cca70699ea2ce7296a9f84fc4b8b53343345a9a6a3b2a1863944743946cb02302668ca91d17b3344741d63499ac09a6a3833c6d99a3126045c85399a72836da50beb4a1b26694e2d4f552d79)
(br 166
(br 195
(k 8 11 0x1667f9ca12634c1fe59996788728f123a12617e658624c7394ff06298b142c08604605f7314b39961436ac584851e2322548c5b026c9d64c81433066157736c5b99a0b332c54c599ca7f8598c18ea8db13ea18335ab62cd90a9bca35665ce1b16c09d653814e26c3b953334302669b60539366351d2da19a60553364f91670bf28662c6248e8a90670c6b3e4799ad59b214218373c589523358f05899669c3242846598af28d5b16c09d61850cd17218ac0992ec8c885dcc0992d586c8d32e5c916d18f18464b1219255c58cc096d32d693c4c3)
(k 7 11 0xc08ab92650c3c40ced59962da6c9661630d95b4f947c1267582c4658933ada911f0ee2da6d9f20b11a62ecdd0b6aae788c88a718124c2a4cb3adc914c3241bc649ba16d6241855ecff18558cb6b927886acd91752f6c78e098b604eb1a43743145ec34e64b0250862d81364eb2541e9364196ef8c6986c49e23123525c8cd3942e6302b0ab216e334e56fcd1))
(k 8 13 0x5e85d9b62de2ecd917d18f322c39e216e186c38be96f72ca587c8f28c76553f0c38bc9875f5435dccd14330e30d1d18317917930e65829ccb1792ed8352c9f80b16a4c4b2ab98c1863b0ea5947394ff18118a2e6644a3b1617a36543062dab2cc2cdc309f31e14e1365b8d58cd27cd950d870b699117aa19860166d998332d8151c365435e4eb1890c0a6e50c604e518b17f52c9b85a5a950cf5634312b497f067a8651cf11cabe8be98d05999e18d3c4c30e6e980c36058d3c49f0c6b02d38604a70604d33d45bcc79813ad1d2faa381ea4fb162facf8c6ac631a0619ea5d93ebaa8607893e3125c4cb5b41ead299f5f43666d87893e17238ac0ba636658c69996c6a96bc831c49966302c1862c72b1a5b4d10c18bf875926c08f56343d4728eb5f53706aafaa38306b68498728932f58d03acbd25d7d69431a694688c68e9a3e1b24d9867a8e52ec5f4355633354365559))))
(br 142
(br 176
(k 8 13 0x50c6685397b0a18c529d573e4534a185a42d28996aa38324cd50d9505bcb532416211a4f94e32a54c5a85c49f1712dc1b4b129c8514d32ccd5e44546686246497aa1b0e75830cbb058926126be9a629663852d6927417b147594b134c1364f96526e6385bd4330cc13a42dc5f8c30b71816ac16e4c90a068a9ac09266982f2c0a9a52cc714d2ae18629630cd30c0a966393ab482cacc9320d155c665652e41a6a5ad25a8c094328e08d112659a216e55c659862ae214b5334e1)
(br 172
(k 8 13 0x5bc66981067aeed28ce8bfb96c68a582dca70732f64e9a6169534c345c55cc48ceb025d431aba98172c50d635e45a412aae98e0c198eae9820b92fec68a196f0b751d5d0fa85b96f0b751cc15749d34c5bcc08609d70a1aee52c8d1892e5a50cb18634a52dd70d494a5c97f634534534a599611e534a19861766046054d29663a2e3021c169434d8151c172705a550d79364f506c9861921364f93731c296c09a6336182cc8c296f69413e5ec705916bc51cc6b4ec0860d435cd5d0ab97518d5c4d90d951c2ec5d4b89b2a1af274860c51d691475fc4fc60dc118328eb4bc6608a1aae28e322c1b025cc50c5cd5d15d18f7245ecba9b20c3192669470d919a9bb02e0833430cd94dd7f5e4eb)
(br 174
(br 116
(k 7 11 0x638b399204e99250b125c42e461c4a99228e4884a86c56327e17d63475a86c4971305650ca977092284c90a59432ec2fc9d0bb1f124c30ca12a42864dd892e260afaab8b8ae61865f424c58c8b0b19262fa324b331c126638c299e5d86497d34d4b27e0c93045f4d351d81)
(br 117
(k 7 13 0x3fc5cc668604991812e6549a65b8c1860cc76040b32dcd309317ec1ad264a7e1521525b82a4ff032d892f24c96e628cd0644c2977725c13161ab2742ae604a9185890c1957724302e18c0896d582cd7718135666c605c930ed4aa6bc84a89d16707ab52bc952b4992a680c112cc93d42f47a8184c97ec9b0b71c2c6834cf2952b88708cd15730e724c915731a62af2a18bc8b38649662aebc8324b31a95e5fb21432460d691810fe7257926d47)
(k 8 13 0xb4891169169244c70a19862d2639821c724c38e498c37a41d54717f32e24c16a4982e24a96a61a8616a2d260a8ebe8899730c731ac582d4850b96354304a952a6862c6f095215472dcd30b29662865940a122d9755c930625ad0ce59423ccbaaea19860cb1a4c3834987604b899a1812e6d48548226cdad21aabc8ea3354704296a0c36fc23da92a4669920659817249b055c9b1f54315316a13254a96be83788512a30a5cc604b9b169f84898d50c5a4488cd85990e2e6bb8fe31670ca1b0ea696e698c18b48b30b1b126a4a95f470c604b2b52197605853249b85a45e5572ca179316d599705093ae2b02648619632dd4d062d8324d3f31ce1)))
(br 188
(k 8 12 0x1751750c55a4bb18d3347443241f4b70c7aa65a4c32758107c8d1172ba9690a141218e6fc7c87c9750a118a2958d6add16041b231cd30d95a4049214ba9b2c09527a86786198e0b734c35ad99361a2638ab99f7257b0c70b73358d1ad0b699d30ca95a42a48a8508c916e5a4c70c6ba207cb5a3e8c50c36149d3642dc13a31ca132433c5b94722c6899ac09c219237e6c8618ff0f6324cd18f5d463c6c9c931a19a5ece4aea0c51b2df83d8c3335816ac18132c9d1b2b48c084c8c518104e942619928a87f8a719266b8213a6a427c538c90ad8725c165d8154ccd6143244f8499c25ec19ad584e9a90a519266aa6c08e49a75d422ace8c799d352fe86fd571ea1ead4981705692a4eb)
(k 8 14 0x35223c3d4b3054892ce81ba669922987092a19b31e0c596e698c6986d58ceaa618619d32d530c335a0857a4a96acf536461414e285ed3e46ac675532ea548314f9334dd45c2a432ccd0e88dfaa67a84c9f26c9a20c7b52645d301962ea61b0a644d974c7459d54c31ed4830cf96443fc3e5d16741f261b16d5b0e11730e6e8eb183068926698c19873ad1505486ad813d4356e79d71813ae6498f3e5171b11ea1433fc7f1ab37ece863cc337ead9a2302302d499107fb4a09360dd70d3306d5b3a59c31e698eb50d87365890a719d3165b85b4a932c0b96b42e4a9364f5034dab063996cb9526e87a8dd0b30a91f2c599d0648932a4530c71d633a7a84eb224ab626186c8d30a9b3a0f92dd8b29c3643684e92a3e4314c59672a4c361d69)))))
(br 172
(k 8 13 0x66b2216e708ba9a60bd55c5842e58d63cc350c384634634b6972334d952c0db5dc669caa68182c899e19150ce905a58b2ecc30a1b22186cd8a18a1986d0aae12a35e69d910c88e1b9ecda8e33618ec1a7ec0866da10645572e475a86b9aba17b09d6045d419f24db355c325813adc10cf0c51572e65c9d61c95cc31c18e27cb91fd813855d1751a155c66d8f19b18d63cabbca5b45ccab81a5b32eec095a7285d5c10644db19eab9ca34eaea8619f33c8983a49f0b916670a3ea5af219a57436c9f1133542aeb68c0abacd86c8eb0e51d61fddf0d30d93ac72b9219a6fccd8728a733c758c36cd4318105b8cd394a74fd95)
(br 117
(k 8 13 0x2d218ca906cad21b2bb860dd526e18a34d9f6049506cb125a462ded06c8a127c1d53645092a4784f86349523c9367c3643246298b60436459c93624990b296d5a45b58919f136c094ec385958b1576245a462c705733225c82859d1734dc4d992c0aba1c21b21b23343025dcd9314596b429c2b49939430c628498db2e55d04faf614eab8abada0d5acab48690b4acac3b1606294eab8708b9575772042fcc697b0e098d30cbdb165dc0db65d5d0628b729caeb560b728418e708c918a49b8216e72b029b8b28648a104c8a7394d92dc5b431d7706d2bac093e2da60c60d8b24c9b0d912618e1726493e0234a53349f19113e6d94e15b3246cc930c79420c5634bb9b2d68cb8a52a4c367d79)
(br 112
(br 188
(k 7 12 0x2857b2d255c55d9f0d90c3324c7833d7b1b206799a61aae13634c5985497b0a95a4c331db30b296e2ca6d824d572ca47cc361d8b0a998e1a26d84d8b916e69833d572b6364c35dc2cce482e51f1b2d886397d19aab859c5b9720b711a61952b4ada0a52fc21476cc6bca1943e97204e9921b249972295bf05284984d94aea98e4582cc8b0cf36430c62c1b31b49926c61926639422ba1b32cc34d772ca7296e35a14a458d133581)
(k 8 12 0x34d891770d3605690c5977067cc70b134d8124cabad217747c62c930c598124df5625b10c70c598eb480da22c951a6c092655c364bd82daab96531c11e4a9b2b48d982e5691a6334d1050b8622c1f4479a61421424789936495605b130c1b655c58c9362418124cd35a43641b2ec84a85c9cae4b021526b4728c195331c604bb9a6c49320c719218a3d24a9b2c08f49ad1a623e2a6ce98ec484a8a90b734c47c70d8b31d6930d8717332219133a4a8d332419d342b2b1609d6741724ab22c0ad20d318ec58698c759431d576255d))
(k 6 9 0x61cae8302b48ab8c68cf24d8957414e264db16d14a67af28981a2bb8639575b57933431a28412668aae15d6742e4c0b22b186c8345575f56d30cf1)))))))))

theorem result : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro c h132 h146 h128 hc ho ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_singleton] at hF
  subst F
  have h129 : c 129 = false := hq (129, false) (by decide)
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
    [(129, false), (130, true), (131, true), (141, true), (181, false), (175, true)]
  have hm : (mask true l, mask false l) = (0x80000020200d00000000000000000000000000000000, 0x200000005c001200000000000000000000000000000000) := by unfold l; decide +kernel
  refine close_prescribed (l := l) ?_ (not_goal ha) (hm.symm ▸ closed0)
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [h132, h146, h128, h150, h149, h148, h147]
  · exact hq p hp

end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 :=
  OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2.result
