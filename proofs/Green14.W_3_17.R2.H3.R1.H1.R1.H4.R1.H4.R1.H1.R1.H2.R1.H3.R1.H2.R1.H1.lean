import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-
Green 14, W(3,17). Exclude one prescribed coloring on cells 0..278.
Recover the other four central colors by opposition, without a global symmetry.
New branching certificate: 42140 leaves before the three automatic splits.
A leaf consumes one zero bit. A node consumes a one, a nine-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 256 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1.lean
at f52030a916d7656d2509e415742eed565a74b1ee, based on the Green14.W_3_15
propagation checker by Michael Siebert. Use direct codes, not a prefix table.
-/

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1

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
theorem closed0 : ClosedState 279 (0x20200d00000000000000000000000000000000, 0x2a020208000005c0012000000000000a8000000000000000000) :=
  (br 182
(br 160
(br 124
(br 84
(k 7 12 0x14b2c64c8b1a9a2c617932c8fb4a15a5c9ca0dd1b28982d417e5a9a51259d05baee60d4d09305989347c5799e06d0b9695972266595a7085b8a69b216f54cb19b661ad21b60da33a314bd06598a6e81b4d936d131630cb1b26d986ba8d585cc6ca9661c2a6d58a69b2f29661c208d33c879662ea534d90db2a61f432ea69b2d5af205999611a579c214a0d623c8d01257f1bcbb9a51f4d91630871f4dd67545)
(k 8 14 0x60ca195b05fb0eb19b22ee51ca285286d30c5dc3064996330ce12d43069f9631b923e1636c5652e4e503549914a59859922030a6349133cad08f19e599c20cb28ca18479a65c9ca08f384528bd02eecf91e33ce10cf44cb305e99e579b228e11f21c364af0fe314cb0a99262fea39a622617f2bc898b28d93854733cb552c1c932ca50cf05188b5a4cb2b458c489692e42ccd285eaea3541a5264bf0c1963694c506a9a51f4b3384264265791432f2b18286298d22c6c3966619b20c1bd22b66196e51cb55bc60cbb85dc8bab2578534b4b0e56c132bcade58cc30d92d40fe569ca17f45c6cc33d7308f56d77514bb))
(br 91
(br 174
(k 7 10 0xb78c509f9d65e86356f27e16a628b7a86b98c19870ab10f61d430d117a0ff5ccab11761cb352427e1831fe6e90208f56ca397733ca90c3a922bc33ced1d648828e2fd493844fceb1da5ab3a2de1bab9947069b561760b96959768c65d735dc0a9694c360d1f)
(br 84
(k 7 11 0x8f9870d91790cb322dca8a5d57717550c0eb394bab069f86591f0bb8995bcd919717761d4556c19d60d0f18317e3fc1fed29ca2e2a2b0e306b7ac62ee4fc14d384e565c4fd6f070ade3565246c9661b2a1a7a17311f76d972ee2b6b790e16f3947b97627e306cb8e2985306b7847d471837057769569)
(k 8 14 0x1590ff4fce50ac9fe17a5e4ac97230e6c8b55d432221dad1a2a28c383847f8d321ebb82c6c197743c384ff61cd906caea5a4b18bb95b146c185958315b2fc9f86c9fec39ca0ff58c1fe728d15dc27e75b065a8b482fc61dab5e4cb1791834fd650708ff61d4905a4b92b47fa3e0eb52429270ad25a85e465b0e0af34577514286c186991f16950c1c28f8759fe99aee0d1514b4ab618343c19d60cbf1fec3ac66c90ad28c18b28cb23e71c8711f0a532d772c61652cc2ccbc90e15a594658bd694eb0429435942ca599432f42cccb15b47cb90cf1432148f9fe0b32869e875875b5617934da328658da51631632cc595a51aac38695a704c8d52c2d2aeead9b216161c5dd5b0bd1a2c68a48d117e1a55e4eb0d923e7f9ca1a5364b1aea30610e695610e1156a395b5a4b55bc28a7688f83657917347cff394bb)))
(br 212
(br 162
(k 6 9 0x15d0bb394264dd06da3e17f6c58d0ff22ec3b821bace8534e55e447cbf95d1763acd31872f20cf1861fe30cc73b414d33c6d94a10e2fc5d9fe72a3e0439d661cdd674a9)
(br 114
(k 7 10 0x6d8b998e05aad2679522962a42a4cb05aad22a4bf0bf0658bf21d530a907d5a4db2e4e10b919e1721526e9fe2de36c43d7716f1167f9661872ee7f8bd183524b291ee085dccf1d62de354ff05499e3aca71870bb99e1267fae66886d858d6f5cc3dcbd16f594b950c1fc54852cb317e70836ca996614a2a51f099079294694a91d6d599659579)
(br 120
(k 8 14 0xa48af06d18a5f8a39ee1a72f430ea1a926182e45885590a33a0cc564c48ba5eb7a17a44c2f4eb186d39a60d118a7b8b90a505cc2cc6d67ca969c1522e40d1674a91247d0a334a634a505a59d2a4852241692ba54a3e0c52e424c42952b996a7f843d630bbb3a2bad38b52f469c448b5524c333c3fc15e68986186698c535416f6248b1a61321a25cd772961a25a8e290a548758579a60ff58ca90bd16234c1fe3e95259b3a07d2a4564af0d31525ca3e3126742c45c9a610a6240b8b7a694ff1f59d2a57905e90e10e33c9321e2a651c8b314cb)
(k 8 13 0xe11da292478658655b1036cbd3ac995ccc50c4ade61d430679868f861dd10ff1da1fe6e8920c71da10e6e8922fee8c0e2fe61c384684c71ba19bda10a28e3b428c639ba2499e1da0249babf9d640b3a05782cca924d73147524e10132579c27f8bba8e75830c30c5ca3e2263845cae66785c85c98a659da5a8a385fd4752418a639595cc186ce8548c51c22e5730bb9868f9da2e628ea48bf93f0a98341473757f21d9d3ac910c719d28e5785e9d60659fe6e8b188718a2f4eb060d491fea68694496741f48f9ba1a560c7f9b30bfa8e61cca8689b6e28c38ae892ce90a709521171176cc0b324d7305f9528f9fe19d16633a5fa9230a17e54a3ea39c21862e628ea49c22f4eb2d569))))
(br 135
(k 8 12 0x1a30e144c68cdb5fc30c1d610e61b466dadecd84fd9d18719d574a596375c1727082c65c9ee2c6639523781c56f0d39655e45fc61def34eceac661814a6b54367c2f22baceac6bf85e457436c54c12ceac62ca6755b65c196594c55bccf60c31c2b2788529ca2b2709960cb2e419611e6c9c2c18584b2b4660d6f36c594364e10e160c574a2ab60bc99634ce15bccf0e11da1b22f4438708d917a67ade61aee0e11861f5624295855243ac624ed2b25e8ac82cc6f19e6d9b2b7830c8f0548c536c514cf1865282a4c718614b186d99666c88f99d18a1d630c33d132ccbd5dc21c2d454986186d683958d29416a61854959674bd0e50c35d54916f2c612634c62aea0d134edc99d634d95fd53)
(br 69
(k 8 13 0x1c15bc11f68d6f1a3386c38705876cc23eb7b367f815d634ff186cb830cb310e38247d591733b432e8f9feb7aa60c38bf30c15e619aa0528fa549431c519d3fcb533cf11433941893fd9d0ce9fec38366ceac62b2b9b3e18a14ae0ade70a2e19e56c61450d915bd470b98b994a3b56f0bc96314950d6f16311f68ce1b0e14b1c10a59cabca92c3b661335bd9b3fc0f12ba7fb2e1ca19647cff0c32e676adea9857545165187056b3a3159724c5296a3742e45287f96a354f11653951711f0ae9fe678bc99756c2d2bc8c2a925956f51e01)
(k 8 14 0xa99c22d45dd451631a52d2bf8a9ade7281c2d69855a41bca98cf394312bf96f575ab0e130a61c30e70aba0eb0e13fd7f1a761ce55241863556917f2e2355451771172ee296a3afe39261d6f694d90d95942ee296bfb7206d16f34a618d5365692ba2ba5d4196b4851cb32ea2965bcadb4a6cb0a2d2364bbb0efb98a17767cb78b79650694d15bcd96445bd8750c3dc2cc548dca8a1875242eed2952b49c21526245a9da14a28e2d2679c216631c5f9fe72a3e28a0d130e2c6bf9b228a0b3294d9215a5070ad25140bb95e679ee1712cce13654b02d4568bf21cd29c21912d270a8a5d43841c8758f4885385a51635c4d92a41a2354910598bf95e70876b1228ea496a0bfa8e2927f9c23b4a95759d))))))
(br 158
(br 179
(k 8 12 0x1ad342d5a8e306306c3a9a157286cd8999436ac694d583fd873d58345c1e20eb32d456ac3c4b9061d4b2a46c4f16e419b61da90c3a9636278b726c84ccc39e2093354d91330d89666cb561823c4f5187176b2b32b88ae97d0ae982b48bb9171da1963b4ca9e2185306998d2b2a6cb722a61dacdaae183695655642663368bad25746f45a8759ca1536c4ca97119556c5c4a6b0e6cb7218633665d5322eab87f8bb19b30e1fe72b32b2b122ba0d91ca8b95d30e30e568ae982f68c1834c76962a39650c69976e5536c42668b8aeb060ff5f55362581)
(br 161
(k 8 16 0x30c5a56f30e30e3566e4cc9522ee61cb92b22de575890698c32a48b95918351d693d460c60d6916f624b882a42ee6985b29c5c451cb532a5c861cb31951712d4b90cc61c8b6a454d0f16f16f5dc5bc87b0e5bb7230e07f394548bd6a433d0f087987294b70d329622c878b796e53854d0f0b094a2ecb7375c707f9861fe24861a1e30e5bcb76acd90ae8e562433c5be0122c336a9a1e0cf08b95e33d9967cb7afaab8bb852c9f8bb664176c8983694d90b7b2260c22ebbb325646658939565)
(br 89
(k 8 14 0x2de4cc768534e1ad2386295896ac5a4ae8b4ade61c6a8a995d30e72a9259461cb283b59b2dea99476043127f963153197302cdade2ca45d870ff1535bc336b7987524b2c02458b295d0c1234548524b2adecd8b2aee0ed604b28cab7213332adc83b46da263ac61b36b797754d0f1a50acb32728395e916ab48549695141aa9996f30ea4845d691875245a4bd6acb28b788bb0ec0afa1ab28ebb8bb86ad5d3ac565335bc61c7fac65b8cf8ff2fa1fe5b86ad530dcb366ad3343c2ba7590f14777c21cab1826ac6ac0ed5650f1951dabeb36898aca6633607fb02cd91634e1dad583b5bd66d0f1155f5535bc2966cd6561dc1)
(k 8 12 0x16f604b28c39812ca29a38b9a19e458bb9870d35bd7d21e30e1a63fd770bb9a630d6f2dc2945490f1472de5b82dcd90a92f4db0c319f31ce11870d497d54c5f5475bc6242ac61b3e16f2b2204ab16e87aee699ea16f30e6c43ac578b621c5dd4d1652930096e0ed1866da1e2ee61c5dcc3a1e0d31863ac57b761c23c4608b516c1867090eb7afa568cf830d9b5bcc38c38c3c02458a9a1e15761c08e708678fe17a2bcd35bd7d1870c19d630d6f2dcbf))))
(br 162
(br 163
(br 188
(k 8 12 0x3d4578dbaa644cff66c66c698559068d166cff0d99a32ac2cd9b0e79ef23cd333d771b31b352c3959b1b619b7fc384af34c0a36dd9b020d5336dc33fc52c43824cf944c66cff14b0af1b269aee36670c69aae67b2e0d352c0cb6e51311f1136e4d366c70c3e4d355c3555b099b360f199d2a4669ef23ccb8518db344d35dd9f0c0b42133386e48ab86990e66afa366d2837acbb960e524ca9b7606daae6757d70c19e6691f0f9684146ceafad1a960d37fc33cd084399a19e67cf960429c65869a3e11324c538568cb21ccf0d91a51ee6597e1f20d1bb6658af21cd29463ced3b3a0cf6056566d7f)
(k 8 14 0xa595b65c1176ad670af65c65d1f11767d7d0354d2b3a658699ea4cc1fe67d9d17d47da308fb426655d5dc196898cd9a633636411c7a8cda661b28b8d6abad59663463465782bdc33663366cc15a7095e438454449c26a96633670c52cae9667a8d18e0b363365dc7cb8ad2b3a0b5146d1a3ebf8694598d89a36457706cb5659434ccd9b347d7f5842fa19f52cb2afe0d96e4e0aee598698f50f55742ac2e4cb191304ed47c2fe1996ad7d6c417e365ab4cd675c43b447d9b0aea3e19b28c2cced9c269d9d65c3b43e48f8b48cd1f2f296619a6a445cf96757f0d319754c67d5b1331da575c31530ae9b6e18a98a9a665f8bf99f34dab59d81))
(br 178
(br 188
(k 8 11 0x668619da33665d7d0d4b6633661cc336c15e618dbb36336694ab9a63662ed875dc59cd38598ad36c65c6d8ad9a630c30c33a55ab6d1aee878be8c0a2e2ae59cdb2fc384698b19171b35dda511761c1ab19689acecdafe061a3e58cabb2e1632a6be99b5fc17229c2eccb96630db30878c31a6adb460d2b3668c8f176a1aee6785f8d5b361c123c51b0e08723ccb8c39672edb70e133615b73ce6b0e15aa486a8c1365a50ad60454ccd97719b0cd6cd8752cff)
(k 8 12 0x17f54c384cf0bfaa617f524cf5f4286bb96e1d63942c2ce8bba866c9fe1ef302ab8abb2e2e2605670d29613027c9495fc36650d991b32867caee0605b93d4524e147c2b6bb97f67455cbba86d1986302356b38685770d0aeeef99e2c25240eeb888d16a6c9fe2fabfa2e1132045b82c65993230da71631635fd1719906db328faee34a5c42dc2cc8f99ab085d8a595a14e58c9f99aa482ec538b096ace967364ff61c36213f2cd61181265991810cd5dc9f822d7133c22cad93f066a3e2cccf664604a189f8cf2dda92e4ed))
(br 169
(br 191
(k 7 11 0x302ae9b63b4605c569c68cda8a4b2ed697106c8c08cbae2d487fb328f99d5cc08f8cf665716d4302362a4b3a47d971992921fe6c45d4d8a3e67421d0694933a5a8664baa3e604ce99ee883868faea6c41f23dc3347cb9667b02e2af2cd8354ceb923866ec8f86aa921496659b03e5e51cb24ddb0d19e572ca36757917905e5dd3545e6011cb6759965d7d)
(k 8 15 0x604ed5cc23ec88ce8d9a3eb98cc99136a23e1d6e79816359b55c30c30dd70c321c37261a3e1ad2fa618eb2fc09332c322dc9e770c5faf20c752cc0b627f821d792ae0bc8768a52d4a930d1f015a294cb19a6dd7947c23ed88dbaf2d59fecd836d790f56ac0a936c644c730d1f0618bcb566d97ed3ace36e1cb724ad8a56ac3fc658455ab47d690548bc99abe83b4be8668b9166479ad47c2ac7685a8892aebe9ea878878a50d99695e4db1793b41523351f5f4cf032dab52cb99fecc832cff3722e2b9b1a1b71ea36456def0cf344a9068b921b27bc68af266b22bb813316a658db21db306cc8732c63ac607b956658d30db6ad770ae9a63b4334e115721c191635d705cb22d398e6182fa5498e0cb1fcb385e5912e25f48370c19a575fd226cd82ba63a3eb99fe302364292605172bace8699631865dc36c76b9e3fd790bc95d3940cd2fabc96a2fa619c21c2332725711c329666d793b51f33d97))
(br 139
(k 7 13 0x1765858716732e66c3fd875e456c34c7caaec086982965391a23c5786c99e668678ab9a629434c33d4b14b66da13e450c5759d1ab59c32c52da13e56905d9f2b0aee1a32c6c38a59ab5dc58d6717917955c6ac7face5f8ab8d58d9aaebb99e1335dcb186ccc3a961aa6c56318755d791ab1ab4ccb1acecf8ab9675fd710b1ace1aac38578cb0775ab7ace3ad2bb8b187c8b1966ce8b4a862ae1a35dccd94669d79163266b3b3e2ae59c3d5635fd7d)
(k 8 13 0xe1b56bcace11f6e41f2b8b6a186bcb0e10e2ae6182a4d49da61c70cc3af211f0d321d671b955c8f67c59c6e55743c186b397e0f955ccf66c64461c8d15b0ab0dbaf2d3ace2c234ead855acec39861875a41c369d6730ebc9aa7f83641728fb2e33e34a6ad8711f2cecb82a4a52e416e99987365b91f2b88c3ac235665c6d46ad6730cd18be8c30f715e1c28796e197694ff4cc455875a432265cd30a91336ad9b0cd61c29434651afa3b43b4c3052b3661c59c1522b9ea05734d571b2479b6cf8db8d596e36e1717dcad97665db31570ed2eccb8709572bda343c28cc8969296346c39fe1b933a34c61b6650c67cad95768ccf5e577)))))
(br 164
(br 188
(br 190
(k 7 11 0x1651f27140ff2b47935430c2d4d516f11761dbd3c4714ce8788b79872adcb3423d223ae2b4a2a618332ee2858851675cb72461c65dc56f5210a58b2b0e668b29ca0cd0fa58852cc38a5afee594ace822ccd06d342729aacc87883445bca58e2708eb3943c433acb878a8e534e52c41cace872a9a0d13846195323a569523060dd97ece876d9d68ccd88fb2ea98e28d50d52ac1a3336edade1c23aca9675472d569)
(k 8 15 0x152a396a19b51d5d3842ca7f83fd9719b1feb7aa632e2decda8e7282de6db362ae0d136d6f0e11d60f16e4c35fd5343c32aa98564c30b88ab51cac9aa17f2fd656942ca8b8b7836c58ccf1fece9995fc33c6db2ea983551711765c33a7f9595fd8352c60432e29acfa3e33e6743fccf87095e55a8ec18c094b069aea60473c57abaa3afe070bea6d8cf8a99563b66946ab3aa385d46a9561c2ceab2b7b3617e1b655d4d0538e13fc36d635958733415670c5fa8e61c2e2594594b897e43d8758c66c4cceb0ef83adcf67455b36acade5b8d2851da526433ac0836aea5280b2539aa29416e6d88fb9230e16e6c94a2c5750a38b72b452b0266851c58ad26044c832c9944c30258867916669ca306366a98b7975008776d9d66d6f5a5472d4f9))
(br 206
(br 195
(k 6 8 0xf119a16a0ff52c7c97d60d1d14316369c69cff13f1430ff4fde760c3fd1753452c9f9132c61c20ff58c9f96ec185f47fb4e13f2dd832ec66c4fcc70b72d429cd935565)
(br 193
(k 7 13 0xf916e47cdd8aeb56b79a70f95fc1d631c5585b97e9fbae3522dc619b10a3ab2aeb862ba0f11523856f33e8b8cf854b62d4a960c0b9e39e57a8e22e18173d47296cb8ae8688af52d7f0f3b4a2a4354c08f3b4a70870b523e42b2186b2b4a354b75bd9b1a3054c5bbee4cd215bc23c999176057d)
(br 191
(k 8 15 0x3fc3fceb66c6842956f0cb156588b795d374a597d05a8a3aba34c66cc368c99bce4387f8b289999565d53484b18b8834dc31e56cc3cacd97d68d47163595a50b29862ba15358c439862ba30c30cdd224cb034ce12d41c24396330cad0a99473347f8c30a399a3fc618821fe30cad0a999a3fc6184cc548d33347f8c380c2662a46999a3fc61b8e0d3334234ff1870485228e3fc619ba53a3e043b36a389f9476cc392e18ba91721c90aa61b30709a63ad9b51c77490aa6999631ac51c21ea988d30c58d9519b2fa0eb66d474cc33670d475743c40fe439a616f18e7fb368b8234578eb156cd94b15343c65499afa22e7c834a3554766ca58a9a1e32a7c899afa148654c319b2fa51d3314757410e698699e23e5177ae091170d14fc30cca91754c43d6315315366d3311c0eb66c1c166d3370c45db351cb185d4b7b365f5532fcb3)
(k 7 13 0x3d628ec085d4cd2662d4302709868f8ca867b4232ad5a1e19533c34ccda8e043a66708654e130c061996cdb622d2ca99e19b604ff54d97069d4b0db0e89c27fb3609996623ae8b36a3b023721594cd9b62416acd8e282d5c70cc96a355bb54c2d46a8e3b4aa3890b423a2332d381a672b4a6654779da30d19ab2d455ccc99a16a78a2ebeade08ba9632ea68cbae2c0845d4b62563))))
(br 161
(k 7 11 0x43c9f99f5cc5bc1b6d997166c4fcb7ae6c486d9710f119f55d73028e67c7f95a3559968d6f5f4724b885a59f27e55819a7f88bb3e6d8b786951767ccf52c36c19e55ade0cd16e758db4fd73057a8e15e2ad9f66d8306188fb6a5bda70eb0eb91ecf91f0b79868eb0645d87)
(k 8 16 0x6cc6057106785bb9ea38a3b3ec18376cdb1208bb1234bbe306e485698133e2fa1b61e2538ae97ec4b360e13126c59b60cab5bc60c03adb12dd3f06196eb7b0627e7faca06c9767f96f45d8718127e117624336a38a9b125f4ab392b789f8a3aba1c23fd1718613354d0f13332abe8ac96516f117664caaa6668669951867cafe061b4e45c7facac381a76ed9b62454ccf8394fa8d3b76c498166cab06aafae48b7ac62ba45c35666d4718154d3302ac6994e594a9ac20ab234d5334266a9a1e0ccaa699afa2d2604f95fc16369d651c92ca7f8b1a2ec3bca598c1814ad49b2354654ae9873942ba61ce518718732cd9374ff0c1a7e55c2de7fb0e27e3fcac8438ab54d330f110e2acb2878a8e5a860d59574cd0c18c096954d33034ce52d2568a39665a9c21f215215333599055c99987534cd60460c2d5535a4e130d1f))))
(br 144
(k 8 15 0x2fc759fe3065dcb7869afa2decdab217f54c36c1a918e3357f36c19e7886daee7faa6ae8ab847b3a1a73d4c50cd18d34c32c634d303fc65b1a60d9d33cf157433a6d8ab99d6f447c2a6b78a999b5fd9d2ae65af2ac83fce50b79b618936cff61c1fe33cd91b61fe72af2b2a961b62de7586ad9b2eea98075ae6b79b6a9aba33669c102d19795dc59c59d8343c55cbb99e0e511299866c57a661763366ca3e60cc31771830cd132bc8699868f9b60d32f2bb99ecfab2a181b361c394b5594ac9fe33a16ab2b069f8ba99f11f65c336644d90af5a57708fb36176bb9591e2ab832e59d9158c32e5ddb3156ba8be867d9b1655dcdb1893c5576c40c5605973060a90e52e469162d4850db3624312788e568cd11632e633665d53072b2e0ceb2e5ba7ec185d4ff0c367d774cc50c67c619ab189595a713f14367c688991a730c694b760c1e2618619b243c1f26d8c347d770645c91776a5a50f15c4ff61d4d)
(br 142
(k 8 13 0x2fa3042bcb50e1794c50f70b53859d16f2d20d14545a4b53142cc1c25a90ecea8e0c52bc2ee578eb66461ce18d11d65a83ad8d305430ba8a59436946342eae08c8b3a479433d4d91861730db0a56a54b16f2860af166c4a967c9b28b85d4a19b2bcab203aafe5986d8ff1162ee2fe22dc16a4c52ce1ad32eb4832e75ad25e838475916ab835a59d7f5a4bc9ea2d2059afed4b8259cbcb02a387a8ff0bfad2346c0a8e302c1a7e17636c698ab9730cf2d433caf38460c60d6f1fe75a86ae83026c58918627ec386799f5e4e117317124c60459c57b3e7a84c9f22ae59cc30c1991694ba86959d604d107c94e30c1a26da7e0b294ece9672fc59cff61c0d1295752d21a23e5815e4d915730e30661cbc84fc469c2c4a2a18759c6acc3af2ba8bc86ada50cb983356d2b3a2a661d793658102fccb1ee1c22a66c916bc8c38890ff3022eccb45c54c61d6730d692a54d)
(br 172
(k 8 13 0x6a4c31aa15e0b32e45795630cd30a1ae62cc45852afa678ab96516659c595790c713f29a6d89fa8605cd9f1f5a92ce6986a8cb13f594b72e419e235570abaf22fccb334e50e50a5ae22ca55ce55e423c5d86a95eae9ee0af23435499055d4d5e4a504793f3340c72acd52646248b899294bf04cc5791a584a699a366354991332a6624a52cc6242fe4cc55d7939452c618bb9894cd991735747d05ccaf22cb391a1caa69720c32f2368b086c9bb6259930a2e6ae98a7086546d8ab986cf8a3ade5fceb)
(k 8 12 0x2f23542661b62dd79334e504498365c32d770ab9b6c3855cc0c0e2d216e4097208754cb35e4134c33843347b8c397904d30ce108baae2d2b38689710759b6409b961dcf2fc55c5f5a30cb8ab98670af20bb957384d11862ee55d7973c30260cb1b2e2ea3522dd695dddf33c3ac3ac5c8618eb36445c66ca518368452cab9b6bc99a19e45c60c8bb423121c2b482ee4c9c2a596336c0e1345770604e13458351da91870db34458c57a2eb385881a5792944c8624898c324c33ccb0c31ee16951c14aceaee7095e688758689c230ccd8d1ad21177a472b12548cd9795c57d67c36c30e708db60d3f))))))))
(br 161
(br 103
(br 187
(br 185
(k 8 12 0xaf5a4669630a50e519f2aee0af2ac866468ab20b3146cf8b50d93456316155d1d1970cd14a728594f91caca8708c88ff2fab285299754c5943fcbeaa6ca96a0bb169455bf07fb7e54c2c6d2ae2cb98d0a51c20bb3648d0f92157934414a5c8e92c22a6bc83359b322ac9daa285f5632b23b62f20b92eced73d6506cddb39eb29597041b6bc8cfa2ecc82cc3845159931abcb9ea9a721630055baa78b2ede9fe05b8ff65c6895270ad2a68cc997076b9e2d2e09994e42e4bb5941e23856906db5e67d6363541)
(br 105
(k 7 11 0x6182ed590ac9867095e0f12e4708c30c32bc6345d99771c2bc23ccb94e3759d3641595a4af1450d68a291ecdac2282acb3e8f81d2d29392eaff8618df97d3a4af0cdbfe1c257a960acad2635bb1793de19251dad07f65c1fc8f66dcf0b52822fa61adeb28ba979066aca3845abb21451caca87096a1e26191e02b5a3564c32ed57)
(k 8 12 0x18d2d21469c91d06730c18c25860ce11ac2846e8e130c4e44e458c7b3c4b32bc18658caf47c152338475533760db3848f28c61aae1463fe598f70b4b3a77c344b3186578b49590579868fb3e0751f26a56916131a1662f428c6195eb4b3a1796648a85e5976941868aad20af2cd39595cf66c1652ae3387f18c1ca3194e1cf60c3345c8ab91ed9866bee33a112ab8ddaca23a376aca820fe1ee579a23197619b19b3b6ce9b23960fecdaca2ca29a334ac8dd0a112a344e1674af0e11a23b42b2a2890b76bcaae5185e47714d0ea5781b8728ee2f4272ac85647b1b27b834463068902324378f67095ece83b87495eb2966a58b094d19a1214e5591ba12a30c668b538422438545070ab25d5611410bb534505595a51f0e515945415e8a8cd5141423045a8b91fc374af4e433265c670769822d47f14108112a5195ea585a53d03623b9dadd8dd9669c82d4e15056f594ab)))
(br 177
(k 6 9 0x65cb780e51bc504b35cc5741bc76aca6daded38ab8bc97d1752f2cba9614d2a4ae8af0d392636c6555918d534474354cc9ad2cc6b4db5f59f5cd17)
(br 162
(k 7 10 0x66cff0d330c0d35e44f08719d1f1b31c31a6485910a31a62a4a5aea15967456490b22be85957d0619a6b8830cd354d9755c2b259414c4f3fc5a43543b468b36acb3e2d20af66c2ba335cf3fd650a3366a985745f5652bd0f65c5f4455590a90b506db66bc95d21d5355d73)
(k 8 12 0xcd8574a4b2eb9857b061661832ad6514b0384b5594ab4f4116be8c32baa4869cc8aca1bf635735056f14d09313d51ca6ad206a58d5a5415cc18d6256128eb7b3e17973c152b48e7aba4f49cb062ba67ca0ae62722bc5582ac7296a365735bd95175048860caf3855d65c0b55841c257abac1a8e2e25f415d33e3c88f5f4d30bc9a60be98669aa62fa2ea69b36cb8be8748e15842e270abab9aae0c1ac27c834c594ab30c304524ab0be8fa698558c15cd5d3a45845e460d613346c8594ab07d34c2bd73574e15bd1d17d2425242bc384d11daa581e247986698575cf0af2425d4b4a8e2d2179675170ed28222a385790f111214a1e268b7aba851857956282d4ad28fb3ec18ae85a45d5611830708cd3e57d52d1767c33ebc8c49533368a85e4e9475575cd59))))
(br 97
(br 87
(k 8 13 0xd355c5c4ac9cb3362fa564d30cf97655ace14137e2ca72cab5bc2ac3c42e2d59cb1bc3a4574dd0f120d9b24d673fc0a4afab4b3e47c3fc3fd5d282b78ac8aea3ab3814ab7a3a564374ff2ac2ba4cd671bc3fc8b85959523acb88e95909cacadb841b561393fc23a79cff11c9359d9b0b2b2a5650f60c51447c68874976ac82ecf116913d224f50c93854d0751592845ba821ba1aa2d4e11d229a998de39e67c1a2ac9574cc67ca70708b5514255151528f8e799f05b9752ae438acb3e8f81a2708e9564aba6623b360dca9a684b70a93242c2a689c9455957d06d12a1ea29c8f91e1e26887a8e90f51d2dd976ac9a61592ec6e8565333843a4564e147c5344e5593d42b24a87a8e92f5652ad77)
(br 127
(k 7 13 0xb78db06723c5bc364370b5149152668d91cc19554d6f22c1264cca51b6334670a0ade22cb718335624c59cbb8ce4783c865d8329c60c28a8f9655dc45b6e0509ef60c790cd294372db847d7767c8f13c60c60d671830d92ca53aee33bae41814a6c8cd0f123c4f059c47b3e2788ecd8b39391490bb94616560c673b48f0f102456f3346729cab)
(br 71
(k 8 13 0x6686ac9359c2ae284a715d1c249824dbf6558713d2ce594758ebab2c18c38ba86cd4565d533062ae22a1873d4bb6e4504b55dd1f0d31b62c434c6f0644c69a61643046f36cbeb7a2ae0d36fcd913909c96a3653d3d434cbe8d7aae8eb2a14961c27a594f51874759560c34c34c7705f477674b50db2fadc8bea7a1b607734d7d0be9a69eaca17a4f48f869acaa0aeeb78ab8a727206c9752aed19a60f52ac22ad19a60d934c5594edf84f4d90f52ac644cd9a619a34466cba9a62ca6637a0cd3b417ce15148aa3e1c20a519b565bd0f9644709b21b23c4669eaa684f4a699d3648fa82bb85356917723ab084542923d4d95d5d71751561c2d799b5dd5960d9f)
(k 7 12 0x24d67076a8a0eb15d55d4561ca71591592dd8302badbab2c18a08608a317634db916a33634c5a86ebb865d5303a4bb564558584cd66c3465d866b36abaee43867d59033577514ed29d1f065cd3197655531211652ec376b286f34d7715d1715242eccaaca2cac186c85aacabb96e32e2943ad771531561bd1d29d6f))))
(br 105
(br 187
(k 8 12 0x2d255d9b11d0eb5343859d17a2d25644c9ea16147432268cbb5155736c1475a4ac9ea5581325d9ea14d6f4514e115711514d36545264a091e1520ea6694e28a3c42eca29ea29c28a7a8e10b51593c4708be479561ea0f55d5b72dd1f0b2b4628e5f4ca8a9b0e4cd3d05aaca9c82f8b096e47c23c65cdb08f3ad655056f1471b72dc67c3c5170b79ea5b8961723446685f450495564e90b90a6a66504a90a6a6616ea092a2b22d2a6823cb514d2559d16926628a5a46b5ccd138435247811a9cab29984e5652d4296a291d344f52acaf)
(k 8 12 0xba9731752e6ed8b98ac9322e653b2a09f98729c5f10ecf8b38b884e5955956f69c1c2ae9af0559e35659f08e9260965159b55c33624d7d19f5656745c1872de559ea187514a70655ab59c1ad11eeda3ab790e07928c5048f08f29c2cc6bc5f451b4647b2a19559c574a08c91a332ebe878d9709e99247b2ab790e75aa602c2cf90e24cce95e15e67d750578eb6542bd1d65d571751592bd6702babcafa0bd6b468b228e82f51d1ea1ea478b0941345955bd47))
(br 117
(br 91
(k 7 11 0x15d1395956f0db85056f69c0cc505a778cd9ae67f857854899b6e2bd7306da8217ab0b0ebb80c1195325ad5bdaf51c2c20a32bd7330ebb8674c3a821a54fc255492821b26dcb78dbb2e5043653d43d656544fc26659caf5cc5750f56583)
(k 8 13 0x598ca8cd0574c9654b35cd6f0474b29493246f021c4799a3190607f6fccb8cb8a4adea9ae617a3243246f16770c18a1c2504a90a95dc7b3662ba525835ccaf012d771592cac190618d066acacab66292c18a4862a82b7814a66a8abbae6539fe05bcc91bc19a319067f860cb79065381c23184b0891b216a4ccc91ec2fa304dd0aeb0616f306ae9331ecc91bdaf2bd4703f97a3065e4990bd2ca768b28bd5045bc0632f460ade3b8b7aae378a081fd653069f8a088e99554c595a706f60d6f5cc2823781bcdfb2a69cbb93f1fc47b0e0a3a8217359ccbaba7f8b998732e9f82e88f1323b4a083b8de2922eea0b0e28223a32ecaaa62cad3ae6b796637e60c23d770574b7b2e7f97709f96f32e7f9662de2de3c8d99834fc1f5cc5645bc5cd3f2e46f067cff5cc568b295713f5ccb90a50c1ae62853f2f48329cdb))
(br 109
(br 127
(k 8 12 0x7d14e428bb96f18d1bf352de8cc8a9366c88b79c2b98b486a5695742d2aea7217365c29c4e47f5dcb7a82b297208f5a46755d0acaba29c3365a47f15d14e51aca9c86a45a57d575492f458c9e84ea7232462865c478925e85e9320a692a5c45f1710fe508c550453427a3f9422f4a736445c43847c5b23c1830dc8f10e1773448b8ce5585994514745ca30595772e6ac89c8488a3524dd29ccd18d2c23441fc2546f06a58d2cc51acaae8b28b2af20d4956b2aba9c866cb9b522ba5dc099574688feb99562ee2c632eb9aba264a3514c1)
(k 8 14 0x11d0e117a172a691d0ac9416fc50597674d90bc9695346fc7bab27a82ec53a3aab8b388e8f5161525870a755d9b16917533a2727a87aad21b2b0aeec187a8585830a70eebbaea23a3b453aaea385e4caa8a60c2a6a2b2e61c14ec19731692b2a280a7515a708f0cd29d835645f67c2baa28cdaae36628acb83dd4569c3b4382bc8609daac94167d7321c5640bb344f515930e66a422d23854105d8d918d29573115152cd98702b2d394a608ac99a76872854aea29a6c85d94a159152cf99a538ce8bcad20cf9916fcbcae616e0bc9024799acdab214e2ad53345455dd1f0b99da61c34ea68c1ab2cf8ae8ac971272768564ed3045c5a721d3f0574a0b8e8e85051d67c2727a85953916539423c628b713d264d93841871a28eac20beaca76a7266aee2f2624cf859b2e282d78a0b0e2ba06eb623b573595a758d6f))
(k 7 13 0x514b790e2ee5bc10ebb95ea3818c504504d52bd730a0a3e2bc68c7b20c68c172a28f57ec2b2d7b960b50e1505af2bc5956f28c10aac820485081335452822cab79660836bc6bd772dea3829a578f5176bb85782826895e518bb565832dcf7))))))
(br 105
(br 187
(br 203
(br 163
(k 7 11 0xd5afe15d5fd9b0d990e47c54cbc854dab574cf1b32a636c2faed9560f512d1f0a5a82574cf1fdff00eaa083aa8a558fe0fe356f18bc847579504d915d2f4cf73c18123e55b4611e33db32ce19eadb3e08f141156bf82f2504ab5fd5d66c1d2ae93d0f510eb38538ae8cf6bc8fb36f18c0807f14121ddb66c504ab5fd690558be8cd76cd5afeaeb462f2504156a59af1db14528243afe053096438ab67d696ccaf)
(br 169
(k 6 10 0x2f27a956a598e27a36dcf1ff39e0df9cf6757352c7f07a98105f2ac7f47c2ba5149cb5e18e2f46ca961b22f45349e992e799e1fb4f40479eaaea7a504db0708bd4e407f3acbd0e11d61c23acb332d3d5f56f)
(k 8 12 0xd58bcae63365f51759c33611f2dc6dae62fa8bace0cb38433a5c4db2ceb2a7a3425bd415745140d295630da10aeb3a173574cf2dd39139186342aea7ab2828a474ab186d082ac36670a1ece96ea0ab62825bc678709410af0af51428a57a82bc95b0be8bb5e467acad98ae94101fdc1282ae9b63660be10223abe88e2ecab2bc5941b34e5655e45946da8228215e5583a8cd17a6daba67ae6a5847c47cab2dc16e87b660bcb66704d195e21e47dab5f432c5791f3ae1c275cc90f50ab37e1c2d795e47d7d57407aaf20f55e5650c92fab98bb2acaf0af0c91b6b986d9b359415eb9aba67a960db31a2fa45c5e4b49b6d5bc60b923e55847cbc9b617647cab5742bc5b8db3448bae6b380b39c2658ae9ea55a1e2ba364cf56d4d)))
(br 196
(k 8 16 0xeb5f4aca4217f4740bf9b66c9a25742bc6d95d2f2909155654b0f10689e2618579d61860670c30d115b23cab67ce147c6782dc33d4b0ab59ce11d657a2a1561562dcaf0e133d1d5341ea1a93025e8e11b643aa60c3b3aad8af19e2b6d98db0af5f54d0bfaba1768b8394ab1865742ed178840d92bc87976c28b98bb2ba67ab29c843ccf9913d42d41fc5f4775fc6a42dc419b25c8d4830c5b93a6c85b8aebba272c89ea47b5e0d93945bc758709ca6582a4ab1330fe16e6a46cade1b25792a0b7364a71330ab2bc538d610f30c5b9dd1592bad491e7ab3a15d52c13232ce10574bd21ceb17f21e7aaa659845dbf2b60bfafa6bd534cd6708797d7740c36f5593643245f51d1a3564af3a53d0cf15630c0e152c5f15343c5e8b7a3e6d83a4708d1a6632c4e431a348c28927897a26619ea59b2ce8634e10af19e78a3e5cd5915d2b25bc6743666caf247d5b2dd41)
(br 217
(br 143
(k 8 14 0x4542ca90a8e16e03449911e26656495604e14554d1332ca18176d530ac976ad86448f2a66d81ab5e47f56cb706448f55cad82b2448ee2f24799a2a6549860a95e456c15abcb9216a6685e599695d90b0b320712b647af210a15323ccd564d135a33e16e998564af16e24456c8f30c2146846718d2fadc8618db67c99604e10d108f302548538b72e419e5399a7282d4678b92ac478af0ac9795f4c33a5450c6ab25d430c7288782dd7956ca919905b90a2a4d115b3a5a551541)
(br 103
(k 7 10 0x27a0d923d4501b247a8a2ca9c9c227211ea29ca0d953415e6ca8a08d10a669ca2b27894ebc835e579c21c2b9870af219d2ecc09792e6ac89c94d09512229cd90f12f55306306329c644644a760419a2bd9d0ad5e4bb55d1701d2a2aaebe8569530bca9a4f557564c3)
(br 87
(k 8 12 0x1af384385730359c2bc8302705796fc3c4bb56418a3a5730f50469c23d56518d382acaf22d20f55a57927a3585ccbcab25d95606b51430274a7a27a27a324bb30d57070b3a06b6bd790d96444f5570e11813a46446442e5854e45e4e109eb027495617a614385790d791e3a59130c3326e4c2b3a5e4b756533055d911337648f1696b438499b0228a4cc28aeca8231823d4105e87514c3a44b68d9f0505a56749e86316508aa8ab4b5a2f2c0afe0aca8a08ddd18514d6047119d5046049e8e7ad2266d797f6a42ca2d2998b49a27a8ea2b2669560f523c5a4e38d61695e5af2dd47)
(k 8 13 0x708bd0660344bb14e6ad4555cdb13d2826042f24cd593d4ab08d0f529cd585ea7a1bd09e8d96bd91565330bd192ad986145282ad8a9a662cc0cb5e55b0a0ab64cdb72ae4389c9810d628e598a381b2d2a8aabaf2538658b30c516629c0f029d8155d5314523a3851718d0d29395e4a0ab61412ea514851753c4474a287a8993458151c56c2ea7aaa6999561764f4346dfaa66d8febf89e8c0aa60a090ea9b561452645149e85f0f527a479865d87a8c316e0f52ac5a45e90ea98728e90d79ea3a5910f51d2c28fb8cb282bcab299850423cbd04e463af2709962fa3141961f545272bc9ea558d585a88f6740ad172708f54e4604b99ab37e73d455e4b756d0f))))
(br 210
(br 185
(k 7 11 0x5fcdb5c42ac67ab28e80fe2ecaf2ad210cf15b5945746fc5b85d8574e90e96bd332acaf19eaca7205daf2be833a538ae99e6d8bcafa8e829d1f066d332bc8f96e0a767c2e46889991f384274e92bcab15d33d595140ceb369996e19b2dc1c2358bb0e14ccab2bc0af2ac2ac5b9a270a3e2ae1396355d33d4d)
(br 209
(br 163
(k 7 11 0x7085aa7a156bf8a08d130219944cc0a7a56c19f385415fd9d05aafa56c3e5910db99e0b54f48eade14136c3d4ab67d9d0344e15842d5850f50db364eeb22d791e1b21573d55d1bd3221ea33cbfaca9086d833c6daae67ce10cf95e5fcf55140bf99f5a4e1675415e4179594db09094d6f4f115d165484f53142b2c086682d55d15d302b29ea9085b8ab0af0af204cf86896a70a8a0ac9656740ab5fd9d5a4e15051f)
(k 8 14 0x19108f96eae87a84e48f1c23027487a9851813a5af0c8a8a1c2c0b3e5787a874b3e1c257a3e1813a5170c8a3e5bab209986583d7dc6cb3a38a6bc2f4fb8d96748f0bb19d604e9564165574db191565415bc45c3023a90f36c45c37e4786187d6bc748eaac823e70b0a15930c6d91f6454d0ad1792a44f445d797dc38abc8595792ecc0bba1a20eadf8bc9f26c80d92ecc32bc32261a3e17667ab2a2aae2de47c4f4a294d2de29a8fb9629a5040fa2d54516f505cb33c3d48f84791f75c11f3854d324514a6afa1b747c2663458167cb7ab25585d4c08bd5642f4a0ade2b2534a0a3e06ca8a3025bc6f564cf30d5b))
(br 241
(k 7 13 0xaeb960a29c24e5af0c08c08d62ecaf2de31a282b7a2e2fa67b76bc8d796f1af67c15d684cf33e5bdbb6154b14715943c564c0ade14547c515572deb08a099f0c6a8251d1f0475415bdbb0574b299e5bd4b0b0a8a57447d6551ddf5e443c8f9572c233e2b287a26266c0b0acd88796f08b8b296f36d4b06ca8aabaf20bb5742e270aaec288f83851f7dc575af0b8a82b7957585ab)
(k 8 12 0x2ca4f4a68c395628ecf8db99f33c33d4b0b71412f21393d45f1392825948f2ac6749c94d2826185f4534c916f564ab52dbb0a099e0b2aba9e94d17f504db0cea7a504a6986d58564d599e59c2ac15709afe16573cb48539b20e52f46c9461415e5f333d4714719d4f56f66c34e1b747d4d72c4e467d4511f53447d4113923e3024f59f29a23e3854176cab16f15916e8f86c8c92fe47ddb30c2b2878514ce9a75646755d3bebc834e4e55943c8fb0a0a29565795d2aebfb3622e11f56ca396e3fe45c5bb360b750432447d7d534c36ad33))))
(br 224
(br 185
(k 8 14 0x56c1fcd596605d9329c8429ab176a29b628a0dcb3699a9a5b8df95b15733654d1703d57d1fc43cbb0648b329c878ab94b1fdbf07f2aed59b61c236c6486b1455f46dc19ca703d5bf31cdb8be28abe8de55afe139266d7864833a35b6eac9af78c4cc5359f66c15966c6b1595e4514cdace5b8bc97d04733eb38635a113928ab38d61656fc272ae8d159cbb07a9695343444e4f51d2aca665595e1a22641764ca9a50417d514f529c2a60ce1c259c66b3e2bd592faa28344af0be95e7aa9a504ab1651ab0f56e4c2a9a504b747c324bc8aea3a1c24554d0549ba2cc5c87d0389ca538b5514564605bf1a15e4a981ba5596e2d55b4e4394d09591a12b27c82f24291f2acb7504cf)
(br 209
(k 8 16 0x28e5656f0ab15a8785bd692b2be8c09576bc43c2bd7d3a43d41592b4564f55bcb70c11ca0db3ace90a99922dcf543c5945bc99ab216ab4afa47833eb49593d45bd6513d28aab8c099f2ca55ddd0b4a8e13d5bd591f243cd90b2a8a535750acb3a595410664b29ea364baa8a1c23d433ec0bba5d54d2828f8a08a09f25f4e96440ac99a8f8d0b5eab88f93354c3027c8d58d595ebea8ebf83851f372574604cfab25bc1c2364534f536cac8385451453d4514cb5f5530ae8f911d1af30eee99aa28ac9915355711d0a2a3a0b2b02a2a9a7c8ae8a2b6236ea696e1825157d51d7908f96f23a5b8cf0dc9872de17d43cb79870ccb71450e52d45654133dcb0eb0eb17d30265ade0ad23c23c4390f28ccf54c1bc87823ccd2f409cb3a70a1eb282ca665453851f2ac5644f4a0ade1c22dd1f1591455f4cf30d5b)
(br 169
(k 8 14 0xcc956181565a730e10623c558608acb3adbbb619221c6c873cab0649ea638ab90edd82ccab11e21d330be8c93d41ea5990e3b66d8fedf830d7d0e12ae3023f9b6d595b0bc8c8979604aca72196365410beb3a1bb356b8b5a1594e4384c2b3a3a5810be9d63846acdd86cb227a91e9eade19114d6ec145344a09c2d591e179514a70a29ea3b67087a94e1c23022f96f0f5141385b723cab0a28a09c23a48f30d1f0634e2b3a322c09c723edb851c8f8689b63fb5e0c08709a2ccab25f423e3fb5e69dcb15718117d635bf2b62828fb76bf8c88b915930c1468b8c338427a47d7d0a0a3e365990e10b51c2ab8d9764790c88a08c3764e90b916a30c3e4d915747ce123c28a8f8879b2d68788beb2a1c2ae848a2e3225f4c3604cf)
(br 241
(k 7 12 0xaca8a2d2302ac9561928b9470648c3534302c29915650f029d8157428ec099155ccf18d05350f76d6914530aaba3e3ee51c4cd590aca7a4e42b29e939364a0b22282bcadecd831adfa2e1a1181675bb1a133a358d099d35e33a6bdcb2ecab053b5273cdf97d1cf61455cdd8c096566d7933c6144e5795bd4b16f0a09bb5942ecc0aba2ca5c55761455c55d1f2de31add8a294d6bd7906ca8a2f2b88514bb6fc878ae823cc35351f59dab)
(k 8 15 0xbf9562ba1dccf19f18733e3b9c72aead83745048f18d30eb29562f229a2b48f2ae618b78cb068565574bc99ea5b7616e33c4f45e54d17f504db047a7a2ae3d54d28261b5617f3be7dc5399e59c2ba8e94111e3022f2b485eaba67a8e05655d6753d5bd9b1451b953428e578c2b020bfafaa39eaae89eaae191181614d78614cf9ea3028f8c91853223a43345c9c25781a15e47dc72ac0f523ccf8e96447dd79181614c30d919d5bc8f96eac808fa9a668e16dc145565911595059f2ac11e5e91f30c08767d5916f23e618c396ee5ab616767c28a5f4af5fc0c92facd95e8b8be9473365b830aa6992282d086154d5f4c36ad33)))))
(k 8 13 0x10f0c3b3a1812e5791dcab867a9630e23c748a0af20ac99655a96dd855cb4aba504534a0986d5833c47a8e27ab7b360a0b3a29a7a95630c29a5b9470d15646c8ae8aca7230cf52aecd82bc3b86f30dab4cc0bc9a257a66047aba5e4af1413b667a8e3226744f4d9282b788b985117067a2ed7af208323c35ec286daf2518ab72d4b0a3b5e11e678748b893d67455daf2ce6d81dc4788620cc36ade30c304e939564ab0bfab20d12ccdb0505bf5fc7a8bfa8e558fe2b2139282bc9851562f2614648675b9564c35bc8f05a96614616a30c8f55ccf54c1fc19f5647f068ab29995e17f1fc1fdab36c15967436d794e4564bc9672bcb70598bc96e3245e5595741b6a68e908d5e54133d73))))))
(br 163
(br 203
(br 87
(k 8 14 0x2f22962f2d98c62ca1bac297d66c12d9f03a5916cc0e2c086eaeacda7e16a29ccf02c5493ac33e23c53ba66cd1d1910a5b66bca8a4985e4a0b66058a8a998675455e45e54166c5046457933c14108db324c3c4bc99111d3d4ab1c317566c5e54527aab8cd88a8cd6cc29c2f2c090e2ada359468c68d651a35c4226ce8514855e59b1452ca0e9514d5074b468eafa10e23a514ab3355d5fc6bcf18758515e367c930604bca8a28a49838474a8a55ba6a585d416247dc35e54566d67)
(k 8 16 0x17d1566cc29c29ccf55c385670a716e0e78b60f5574b29662f25f41a973d9b5a40e5515cf594cb2ad7f0a6aba3662ac4f43645ea8251afe67a262f228a7c91d2b61453e56701c2d9b36b48cdb0a5c44ccd9aea0ab44c5a4ba9712d45c54156c51424cc298176ccface9f8c08c0ab616a56d9f33c18aab85d4215eb66d330752fae18d19cb67c3845148522ad9870e17179266ffa263663663146cd9d1d2f585057952def0899db594a48538539667a89e0e976c16dc305e5816cc6cc677fc72c645b355c6f0b305a88e2922f4b31fc474adb3e14eab99e1ba14e7a8e915d2826282661915a5c371d9b1812d2d99669fafe438999b30c529cb395b15d05a4b366d3313f15d1d25e5571bc24c3794e0a299b5a53305c875214314dd5745a46056506a59b2155d5e47f5fceb))
(br 217
(br 191
(br 102
(k 5 8 0x6715e5399e0e64fc44ccf08d2bcab0a728a3141595d4d2a922b2a2b3a0564af1b96957552469d455e487)
(br 124
(k 5 9 0x179675450a2af28e82bd1d0af5245e4162bc87093a37545175524856041696748715e504a9)
(k 8 13 0x589a1346b48385450b32ca8eb4a19d346b485d54927a5159b070a8a1668eb4a4285698527a7885654513316145d8119d07f73c2ccaf5a51505157555cad8474a095eb495207a956cf84997e1ea538eb09994114518c93156578514e91a522a6059d21deb08995624c24cbf1691d25e43a4bcaae4382b24cb023221a2ebad22ae1a233aa0ad2145774a08d61e2344bf24c302ce8a09d25e4872bc2bcac8e788a8d18852ca585a52bd4511310e73c2c48e9332f257b020e11d617e5c4af24c1d29e8bca8a43aae3ab7e0b2a7ed2828ace8bca3a428a091d2a413a24c7f45478ad21953746948ab3a6b42c249a3aba88e8e106723a6882c5694cc1ea8eaf2c084c8c092a1c2179384af1d6498d786c9d25e430ac09756b41d2ba870ad2ce93a117282b485a4e16053d0d110a6e8ea0f5126b48e1b02165604ba8d297530233bfe12621d3f0cda9)))
(k 6 10 0xf90e14f4c8851428a57b7e8b838493345612ca32a67465561322ba82f27c8344bf1812f228a1f28e84647b7e3ac930750df8fe23d132ac32a0cd515792d45e54121d5b))
(br 210
(br 191
(k 8 11 0x2f47a9566ac28aae8558af3441b270a821c22bc5e44755d282678515792ba33a3c54121ca315d28218a7045957928df366c1ea60479c2bdcf675452ae1496543d54557451414524c43ad25759b6ad330bc90e1ea0fe1bc872ac604be9a715d282898a09d6d58ae81cd214873d42c25f8b095e7596a0dd3d4584a09d62ce8991223e374ab8428dd5745e56711f2f259d613859b70c5943d4c52f219528a438654f390ecd88e88eaba0aebae7aaca3022ba5951d76cab2bc2ac5c4c09416746283d5451655057944c514504d6847d455f5692c23520a34757d141584ab67da3)
(k 8 13 0x3021ea358c523e1816fc8733e33a7585e4df8a0829af2e182a44caf2d190e2f2302282b89796fc931951a223abc8b8a8255ab615671cd389e94167c71c23ac08bcbc6cfb96302302ce8c0ac21d6604cf9411b90eb19d1592bae9a2642a3abcb36195149574db0a099571c654c09d62826545a5130d6aba504eb36c6545f4c09d6cdba61692928998178dab0952e2674258474a0b8a1335659d2ac30a1596757d1815e5490ceaca9e84799d18a302574acaf28ea2623a6746757d18ae38438438d7896e588e8bca92504db1bf1aa2925651d352504ab67da35bc08fafa0af5158167dd30eb2261262f2354ab67d5b0b28873ac2cad48f912c2bc234eb24c3ac899b6d586153f15e2f22fa5e5653ac5e48fb3e33e0eb15e67d455e5c3067d795151366d67))
(br 224
(br 179
(k 7 14 0x47d591793563ca2e47aafe0a595615d2967a87a95632c875fd1309327e3025f9d61e30d7b023ac936ac52c15689afe19952d7966caf0bfa2a52c3746b4ce962c0b3ea280fe4fd7f3d4cf8ac828a49b562965759b3d4af15d3ad211591955f41625795d6053d)
(k 8 13 0x19d2ca614322674604d791f71caf0bf3ad7d1791710bcb7e499f2ad82f2cd9595041d6c283ad913561813d5a32dc181385171816557d4f42d266d810d4b361a3395590f10e145d815f5495bc2964381667aa8a5051307d12614621c3d5e5214eb16515d0cf94624d693847a85189912675a3a3ce66ce187ab3e1412ad130b13acdd0b891d68c2fc17a17a54a8267a262de2f2a589081bab2b3604f27e67d9b5a545292c090e145504bc82b2a5b96181674302b49795159b21c4995e7c87a87a89999b346ec87ab860f26b43847ab86e390e03a48718c5bca595615923a55bb6d182c46e8cf66c3c4474cdaba55b865783c9ad1454cc2ba3d4331b6e19d602ac9913aaea3a0af68c6e857a2a19e2ad4b515135f57f))
(k 7 9 0xcf8eb6046fc55ab60c08c092657b563021f2478604a59262acaf67d670b70ab0991492ac8f0bc96a67a260c0b365b9d60cd8f7b465591e2f2654d10cda2e345812bd6f0156d1896cf8504ab44c75815d2ccbc8d55951333c2d47654133670c66c931c30cd68cab2bd7f)))))
(br 169
(br 217
(br 191
(k 8 11 0x21c9e899a4231abc85e4c38335795d5490bcb1a3b221d754e49e9ea2ae5d51d13d15b1963458d1c31791e45e4d11170873b261a7223ea0aeaac81a2639875d45c41a265dbd5e455d757242f2b28b9b1a18e43cec81eae1a1e43aea9c8bc8ac979635150619562fc2ae1a2c6ab236ca705e5c30b36350f17955c87335450634f54e466cc888b933744e914517566cc8b3a067b3613ac8a8a8f86446fd8751464539292bc8cd821c30ccf66c6343448519ac8a8a18645d3927aac865cbca924f4c91870688c347c13a8e98d5e5f51791ba1a25d4bcb3aec85cd9752414e30cbcb7e9c93d36d81)
(k 7 12 0x19132a68a8a29a21e73d4560428a3d4a717c302b8843d9d35eba93d13d08f88711e669815159108fa923029eac205148e8d66794e0dfb025f83857923e2f8eb24c5e40a70a733c604bf5e5456fc875cd570930604a2b7e478c08fe6d874bae35609330d3306047f17929cdb11d1c230223a28a604e15e45f24c14d474a292661b7e5fb0e10a23a5149318628a28a5a84f4a29af24cc355c292c0831c3f95619e5943d57123d450a298123cc347d97))
(br 97
(br 203
(k 7 10 0xbc9bb074a8a678548f547c5241523653d292b783d447b028f99210624c3223858123c17929c504871bd7f08708f302a49415bcdb1cb145126748438935e429232a7591d1bc538378db1b932a475ef23d6f083070b025148f47c24c4f51d051aae24c8f828d577bd4533d7d)
(k 8 16 0x61cb785f828a8f8932b45bca323c5704997ed384f48f3242f25f85bc5723c2b45057933d5903e54515732a3225e58143d87021ec8b02a29411815257f05fa726546449cb02b3837eb2b02292b8819b356c092647829c2f2a2926df97ec3879c187356a2b025f92635633454a3eb38c08d123e19a2f27c94ebf89e9411a20f56fc2f4870f54f4a4b02b79b60f55249e8a493d6048e99227a11ea48a683d56f4f40e63856f525811494741d2c88479790df9af24cbf61c23e668d5b02b38669710538f2345795fd455f44f44f55d11f33403b28c5599e29c575d91571395d4ae8aebb23c8d10cf10f19ac8939179525815fc2fec08c097f4e56707cb460f51f2182674bd4e4a483ada34f5811a2b7ab2e081575bc8f36c4f4c909e94936c4f4c93d45bc748c91490874e5c516716747c1d63d53d5bd7d6044f4282ae9393b2344c0afe1334e5670cdb023456f56589))
(br 117
(k 8 13 0x1813121665bd970b096623c7d1bf2fe11eb7a820515bf61cb391e2ce17f2cee0b7e3f8a48dfa82b799726455c0de3c8bc8b9966cbafe19b08130aca91e604605890b3292cbade538ae8a72e60b55740c94f4df91eca8df8a913229d8161c23c5aace0793123f83f9890fc6b43185657d1e41d2c0b121d25e43a57365c6f5fc930a296a29c23cbf18117eb985a8df8b52665face17d141272cd91e2f237268c8f5644e4bc8ac97d4cd815bc5f4648a093338a0e256ca09322ded686593370c630db2b23c8292b79b628a525c50a7565815fc13318cc0afe064b564785f5336056f62432a605b707155c266598c517132a315791fc2f436cc889cafa9e829d3d1c9525811494756f65c87)
(k 8 13 0x16647c8b8b7b4e2b25f810a8791f17f23e499ea05bd9d23e558b338417f514a493d2ac5fc933d47f0db14534424d812fdc113d0558b317ec09c216a69c4f44994e7ab1235626636edf97e2fa2fa654f50e12f2139149335a323c1f2335a3605595bc5145647717d5cc14b3e51d15938429c999eaec86d8708f39d93d57d0b79793d470ab23c8909490a71857a4db0a729651443c3f132ac8ce995322e2b02bf84f5810930c9099adebe959604e10ac8d5a7a5256f1c3064a66c0afe7ab1219e30a6050f2e61925f4574d68a0ab64cc6317d15d564791491b6292e286e4a5b7e56d596057f0ceab2266c0ade2c20c92b25f5813845bcbf9eac485951d15d3d43d4c515d2cc4f4c0853a3ab78598a733d9771c87))))
(br 139
(k 8 13 0x1d2b49af2bc0d16356167cc38b087c8d0ad22ba1c16cd695f549070ccf9b35a57d4f400fa57b66b9926324d9535570d4b1217615e1b6ceb5233e2dc67da15c457433acbad2bea9233a15e5985f5ad16565ce94f42c2bc86c8cbb4274a82b783254d0d952c152be85f5574f42fab78be9652bd4b3a42ba9e84f4a92aea4861855d3d04995ea5b42b28395570b095ea58ab8b4adea4afa70b020cf15e2ca5f59d1b30e12ca0c731ad9afabfaf2ab83f81c2498db29a5f59f0364688b897d605ab24cc32fc302b29711ab101b56d799f5f4126b8965364302d084999b166b88ca872c61b5666daf089166cfafa7095eb3a8a19e53436657a921c21755e4cf07095e688093365493e58167c5e430c3a5b34f418119abcb66a2afe1412e4709890f92820b315674a3a1f2505c10688a4b0233af1a96c4b3e1613141e22e62cce178c630f12acaf0c6b022bc6941c4cf68cc35bc674d3857857a8acf97359d59)
(br 205
(br 103
(k 7 9 0x23a112385592bc5645a8aca8289867472a8a27a5145945395eae86697d0568b897d23ce1474b5165070b025754d11d0e11d2a2afa19a3c44f5950e91c2aeab261aae17d08f166d4a92604a085945757d5242d461a7a1a567c5ba828e85789e94944c4e4788cf856a267294e08723d4107717a27a1b2a4a260874f45e549604c35656f)
(br 179
(k 6 10 0x52d7926467cd10d2bce32e4a986a28899791450bc973514eb0bc85b87f694cba8a899320b715aa2986b285fc6fcc7574515791950df98e30ac6aba2cabcb4a29a1869e93962559)
(k 8 13 0xb35159737eb282265ba9a68818a8988e9d6cb8ca89c93218a674a75941d2cb8cb9d6b8aba0a732a9c8a90ce96eaea820598dd2e22ba76d4121d970668c533a4394ebf8bc9611bf67cbfa962c257452c385495f433ea58605792ba0855748915d385490d91491eaae85848f0e1604c34f41893d55d07aa263826558130d3956422606ca7aacb2a5388e8a48c688f5644e49eb2a759038a493d65c5cc9c8ce8b34f5bf44d5d0ce8c12ba9e865c8f2266a4aca9261aca27e2ca5cd5d0ae9731b270a3a33e1d64e44f4e1725595056f015c8f14529a4c867466b7e18a5f8be84699a4794e758a2811e53a8a75c3f1590ae91e9e829c8f09d57454a8a11ea68ae618a297d0b2a7e6686fd592ca152264539d6ae8628c097e13d5bc4e8cb95d24c5bca723cc321d57)))
(k 6 8 0x23e29d8759467c346acafe13f5958752c0c3226a4aca1791c168d491cf2ba382d1a72292a5ab2b781d6ae85f986a2867d4556430c5655d19f19f6ad7953567))))))
(br 98
(br 160
(br 203
(k 8 15 0x6d96f0479b251cb7ad20a9ab6c68a9a9a3b41b232d5b2dd3918318619eb98cb17328e57aba070ad2575472a631c6d817a5955d5dcada1e16536d3f0a3b065781263a4c74e42ba879522e6284352ae9da5a99e8982ec32ca90e12d55d08f8cb574f10d29b229ab49751690e11522d432cf16a55d1d41b2ad8708614e1274384b5574b70dd1655d4a13fc5bc63452da514716e4e8174d92d437474952b486585dc579eeb9aba8e8bc85e58d29a36ae39b21b623c36d0f1fe0cf5d421e6789c91e6191d2f419ea59870e143ccb0d0aee087aeaea95d3662ba5bb063fcaf6742fe17f24ccf1b68b85782f4b319636ccf5dc34eae8ba8d4aba3a85d95d2dc509feb982eeb7860cc733d3917f0db5bc61cff3642dc7f8d91d23b4b559563)
(br 196
(k 8 13 0x1612b65dc272ae95b44c5a51d1630ed2d43fc6d8ba9ba548ca876972788574b0a9614b33d531832a6b781267fb0e43d5b6accb0dd17963458c5a55b47458c615775345dcb78acafe31a534e083fcbbadec2ab614d31a7896f585c70bcaa61776146357956c16eca977585ab36408b5658d07889156458ca957423a7bad20b19e2618eb4e41a4508b50c28acaba349e209344c5d8a52a4cb1591fe2c2c185658326e2ba122aca66bb8cf87fafe14216e9b90f5dd632bc5a42d2345a553416152da5161664b4b0a2c22feb18bb85bac648866563474254e10bb96e28559634d96742dc5d4a105d9961b270aee169274116578b93c434ace8ad97f634d95651f02ec54b3ab4858d3909d5a54d0ac96f4e42cc9bb321bf5bc2dc9d1592cd696143c445c8b0bb1631766c9392dc5dc0e11b579364a163458c58d9503acf13b5595d573)
(br 210
(br 108
(k 7 13 0x58d751592c2384565650b49c22d2ac83e5595d49d6745dc5a5591611c733ab18c291f33aacaea1722c2ca8c1ab2b297a16311e518931fe30a1b64a9722f258cb094a2b658c3e57704aac2186adadeac85856f0e116f5654b061aee45c7fab62c21f2ceac64e8b082dc8d2e45dcb094a16f22c5dcb796eac97ac68b79792c61832f2b196f56413a6aad28e8ad9630e11a21fe585855dd4d)
(k 8 12 0x1471862ea574a3b462d2575331471775757f0bc82dcb56357758c5d4788d9867ab2b18acabac18575a70eb4e45a42c645ab20f70db4e5592745d4ae9692a59d2f4634768709632b23688e8ed2d43aca91590b7ac25fdeb3c43525dd7f0a59475fd691475846556f061b0eadb5615e0e15a4385392745a8ac9e20a53ac6d952ce9960ae96951d7f16956c284d49955bc69c3b47496a385771850b956c0c32d2c19776149d5651f0b1844cc75dccf27e0b930eb1afe0db1da708bf858cdb0ab2c676aeed49591b46a42b5691690af1fe659d615d3fce90e90b1a72d48458a12e4ed2d565))
(br 217
(k 8 13 0x5dcc7045c284ff24cc70ff0a121e4999608f3e424c539426d9b218e12623e769965a87f87fa961f2b199915917f58c1732e5632d5750df8b760c0b75cd6305caf2a5aeeb497615b6145fcbb99517706897ebfac6ba8c286a451d956159d1732f23da3a456b3a6151d0c3af2a6ad254831ce122e0a731c2ee5585a90e65aa6177634b19b62a656c56ceb0226c696ead8bcad21663841d2384ab44c61acabba1e0b495b36456d655dc29abb85357730c60c30d772f59f23c0eb5cc5658336d3f04fcb760c1c25584dc55ab2618535632dd772bd390528910cb3b58d069cbbac661875829cd930d5343c1616c4b4b0a2ee58cacaea3a86184997e2b28b94722cf1)
(k 8 12 0x1790b08b0b5a4fd8d5bc32c5785588f18532c9d0569265a8c688e96a06d1aac69852756f5a416a5641864eaeec685a4b286cab20af2ac619d55dd8d2541775cd7905e5778242f2bbb52b2b320db5cc6599f15365444c5b8c694abb8274ddb1aacb0a9c832cbbb7e284368ac88f2bc1262dd6514218e5792218506192a2ee6395ece83fc2dcaf31d7327428e345770af07f96331c67926b98272e88bbb7658da9594b55741322eeb7b1a18531c6c833d471fe5a8c6adeb4827e32d855ccb2860d6967c5bc6355b2caca832d531655342b6c6856d8d534a50c68c756cb70518c191eb29dabb8ceab29c84dc478d15dc1136145dcbfb3a4e9962b21423682dd391322bc5dc5dd830a144cc72445bcbf9952ee5aaca0bfb36564bb98e1b422c5b8a10ff0ac942899d6488ac96f27e3fc2dcaf2742dc578a111d0c7654932d573575c1)))))
(br 156
(br 169
(br 203
(k 6 8 0x2ee21c5f437abeae6758c39791631963aced0bb9c22e675afabf82acc31d64785f46e8e944c2946357d17a32d7714b58ccf)
(br 196
(k 8 11 0x8f1cc0db5dc8f3d41ea3648f159294c098609331c364638db23c11cbf19e89818e89855aee878b19130bca265cd7f2ee6788986191333c36c5297e0c329631d670d95dc8f1b42fe24ceb0a511e6182345eb2a57436d7944c397cc2f26041b65eaee8782f465afa19eac829c7f36d6f1590f513436cad8cf44c1d6acb022f252afe438bf87a9677145e4ae88994e0eb2fc21c47a1e619b62260872eed49813ac3ac5fcc713a2265a9c2be8b788f0c315d36c574e12fc30aae99eac83653317d61c48579294a1)
(k 8 10 0x58443c5f8c09950c2b7ed3847aee4c9b611e0ab196bb98e19666858d652d4ed0ae9175fc478634cd1632ee6399e1425fab204712617743c8f0d92fc534bc8ca9775749936c0b314d2946d60431c65aee768302bfaca22ec28bb9850c75fd5d565c1056c3398e36cab1861865cc30cbd07f32ccf0db061b7e2ead3861aeec28c09775e5870a7166166198898439962cc470c70e132c1c3634c3b7e6d9562fa5945958730207f69c3746d90e266bbaea8785cd7704996a898bb9135d41c1594bcb363a2b9b0258ccf5fdb3)))
(br 172
(br 196
(k 7 10 0x2bc63415e4a9c25f8634639b226615e4a8c7384b7044c5798e708b796e15e2acc35dc0bba6e618f13642bc2fec088f31ce145c52c5cd6f1672de478ae8c18bd3b53f0b789329c364c322e5f9b615d3845dc579733c431c574c13b4cf)
(k 8 14 0x16f0ed5cc58433d7306199ebfb362de1336755d0b298e334ed19b30d83058c61afe9b8c2a968b8634af14b45c664ed17f19e2bc8988f575770b29da30c2fe76818e76ae667b362fe0c72bd7345c45c33a3d55d1da19e46b363e42e65a55d5945bc2c986c182b61867cb02a683aced59433c675836145a431d1311eaeaeee082fd730ed59c18e6796766c67c1f2cfae633e5cd6745c17e2bc2bc7699533d3719b35e31c45c6197eb38b286155d36d3f60c2ac39e9b8ab30c4cc19631c74a6655870860ce132d1704aa6e2acc32bc30ac18638d098367d73173574304ed33d77694186c18558ec8615c1604cd8ab30d770b197345c1334dcc30e11728baee578b182c6cab0618eb9a6e31a18e76aee6786d863a2e2c61e233463b2a182156639da6783066553730caf5fc1653b5834fdb3))
(k 8 13 0x312b180af19a5199eb1aee0ce9d6ca8c199505cd953ad6136c3b42bd170ed10e2debb82e58958cdb0b9aee2e665d630d097d17d3a5970be96a3a46daeebc8bb866ac67699ea583b4cf089b2e226c3832ab99d69f8cf0eb13230cbf2dc0eb60c732260c7384a3028cb7384769565fc1c22d4b70c33b4cf5dd5b5940aea7eb9830d1359c58c44cb1aced39b61370e11b69f95b0c359d131792ca17e1da2fcb719eadb020bf61d6360c2e6678b9b3e8b82ce6d9ea0a530cd90871650ed59c99065d73574575330ed1763065184c93332d5b2dc15d4ccc71b61ea769561ea364146575372dc439868782ac43c52986be82badfa6621e1c24a9865b95e0ed5943b4c2838573575370c356c6bc5757358ccf5dd4d)))
(br 144
(br 196
(k 8 11 0xa583754b5841d66481927fabaa5aa62ce2f2d78ceb361e234e6d8b785b95e30267b0615d3ac789a75dd3718d032cf5635790ff1b619633cf15754b0eb0eb3fc6da7eac861869cdb0c360d5906c8638d936cf552c30e75a7eb28b48bf05f9e2c383dcb719e1b22ee78986ac8b3861b0e30e7ba3a15e24c19e549420af1b268ace7f859db107faee998b3aba1fe5dc32cb2ac22c63063fd5b0ff0ff6dd7374c3fc5b8a90c3324346d2ac21524cd7367454c1966e4b2986264ff59d873ad4d)
(br 203
(k 7 11 0x7fb362c65dd4b54c1ba658db0ff15e15e6e9d6a38325771730f734ebbb1a2c62845d95d5d461c58d851635d5a111d0eb1967f8ae8ae8f161d675a40953ad832a630e6d8a99771773c4ff0618cf3c47b87f996ad8bb9636158153431c608a59763dc30c3fc619ea3dcd91790cd14b5dc7f94e1ea4c8c336c21e34ac38cd0af2d2aea9a2f24dd473ad65)
(br 210
(k 8 14 0xc1a9607157f5dccaad21575dd7917732ad487f8eb585470998c19963023449995d11d9b0f71b619e789562ce5bcbf067d772bc679a71831b633cf705b8c33642fcdb1cd370d51a21b639a7e1e936c575a70d531a574cb1f2a5ab219e0c35dcc1ade186ab8365a351c36c5dc6c861d730c394ebc9b67aa960ff30e6d8c39d69faca2b655c5cc69d774cc5dcd48508b3b3aacaba1572c2bb8a3899aeead83fd771a2b9b022ce0af4cc23e99b4e5957763408faee5b8ff4cc2e6998675595758515d56c19d5655d59d8311d04c8c343c8faee2b659c498a10a1133364470d9594658585813c4ff61d4d)
(k 7 12 0x1fec087fb1a55c74d690f931a4c8b48bf1ee688c6868b02ad83aec3ac6c28534c68634ba9ea3dda334407b95ebbb0a99858d852fe5cd95019ec0b0a0284cf6758163537019ebbb0ac097551c6354b5e5590c298d5645654b27e1836143c57551c19a6347b9a211f604614cd31ac3a9ab085d8534c314718e3fc619ea14d2dcf7364334a58b18c69ea4c8c336c4dc535870ad14d1b430d8d1841876049f94e30ccd3ad65))))
(br 142
(br 166
(k 8 15 0x604992f26385e4d116330caf38415e5f9d62f20bbaae3ad590679b6bcb1a0479b65686d93a1853ac55c458d1385790eb56414e30ceb2a58133463422ec2b4a1fe22e5dd570adb3e18759cff58c8a82c6619f21f268b1ac483e468b1abc81867c83525fab6614d7856ca91a280d9d6945ccadb1251824d7317e30ab2b5630e3065cd9706b5b361cbf54d8136417317e4e9aa1892a4f507fb0e27e30e7fb2e2e6152c4b4a7586496118113a245890bb95e27415e65c79335793855d0498cf54c605470f50f73543fceb04899e708a395322d5d0ceb0e5842ac55ca397e15d0cb2a45b156cbaf2538b1957048aba17e364a91832ed6730d69)
(br 176
(k 7 11 0x5b26e2a8c18ce8b60af68d370cb1832bcab28d470b199e166594c195ea5866861aae1635f41fe2bc9360c2bc67a6e2e6ab87fb0ea58ab8758689821a266b020e12d56951db30be99e5641666786fccf60c33c1927095e8b8ff52d89)
(k 8 14 0x74874b0a0a351da90d889113a4c84e9d2e08cc8ab89f9773acc9031da71a72a4bd1472964987095e74b2e1aa36c33c5dcdb1d2cb8bb85a99e2bce11970af3841d6cb8b21832fa6a57f5dd471834fd6904dcad8ab5dd475e430c2c66d824c65a2e5785985a9c22fa22ce933c59c2a44898e13a6a8b29d27fa960eb1fec1a7ec4866824cc10bbb1a6c8609ea688674609ea22a1821b22eb0274a2e18d3341d666a8ebc86c8608d92ca74833436cd95ccd11572e6ae8558c68c71b634430ab9aba6085bcbb96e3066185bd6545cd90d91d666a6e1823545e4a5868aee6c8ae9d6a3866855d855753f694604488ab8bb2de0f945c68b026c836d810db5bc688c096f2ca704c2aba60828c458c71b6608594bd1f26c8748c69835fd5d02fe23c7336cd93454b0c19d63453f62559)))
(k 8 14 0xd10af17e2c267ac630e5e4575633dc266b99691732aebc8cd0b3b0615d60d610c3b06b4ac615e1866c836da92ceb4818657abab082ac6195e2e60d15cd5733d795dc61c61861864af2e082a6e689d266b98bb8c319f61d5b15b5e5ad0c719a146ab854d1324c5ccbc8a38d2324af3442a65dcc715728e60c2dca397d5dcaf5758138461c5dc9b9862ae59cb984dcc367caf05bb0e147255810d91535e4a115e5f9d629a27e5358d1771ee29657aba18139230255aba17752d7d0489422ee2eeb995b6054d70445c615330c19817054d177044d776157952c9fb4a17e2b65cc22eb995b7054d0b495611f5d4b097ea393f1532ee067ae6bb9575e54b6cc31c61855ade1e23ac574e12fc5ccbc85e5575754b1832ce3ace095d53436d3f62559)))))
(br 91
(br 196
(br 187
(k 8 13 0xb50ed1a35741a5675854cc3023d4c1075a666c868cd92f25751d0db1ea2de75a429b89b86cb0a1a34dcc30e133aae8658608bd4dc679da9cab23025a42b26c89995d4dc32c32c3b59d2f263ab69c92107297635e19655a722bac284cd690d948432c2cee89b29cb720831466c858c519b26e8eb474ff0c307f1ee6e51547c47c35e1af5758560c3457359c2bad5a6e0f93644dce11d69995e3025cc575ab0aea261b251ab658ccf5340fe2c6549962c62a49c8b199e5bcd906153956c5d5592ba0bd6ac8f1592cdc10d91595bdaf0728344b8ac66cb1abc8cc8cc98d58c634cc96318d5653903fd7358d690679522d414232ceb2f41d6999632bd5d674564ae8aeab615960d6f47d41)
(br 193
(k 8 13 0x1bab1a920758ff39e58c58cca8898ff704bcb0eada720a133a5bc1d65a98159d5d0ff07599743dcf05aaba2543ac768e99fec085a8d96558756d3d13f0694d91ca7fb522b603aded61d9d23e9fb2a0ce9fe5bd8758d4959459c59db716769430eb3a722ba1d68a89f8ae96959ca944c0a32bc89844c7f8eb0cded26e9f82fc7f89bb3ac3ab6c0843d970729fe43c43c394ff6758711f59d635342b69f96f06555d4fc1a56753f17961d5b44c364a497905750f61c21eaeb2eceac6a0858d37068d496bc8f83ad5d0e527276aca35eb4a7e1155342bc1865f8af07597e2cb9e2663ba70d5d31c35226845da974d8d4e41d66343aced266db8d7b9e9eace19143c6fd370e99d6d785d86753313d5a44d19e3221d6d79731bdcf1210e51c29e89c88b8c34f430d9b59d8d14907b93a3654147c5043948a999072b026758d4f5615bd59)
(br 139
(k 7 11 0x9b85d4c09cf0a139ece8cf65c1c2618a0933181149282b99260a1374c33fd8756c06c92661b0e0a3166e7811c59a6e0aea829bb9ecb99e292396396f797956c33a5cd410eb9b2a4ba619d5346ccb9a9233a61cb9a82cb9feb1817ec3ab64cc5653905ccb1b0e7f8b995ea6ace09e282176a48a0ab6c385795b4dc2b67f9594cc195584aca8215ea4ae60d9524a08a085e54165c504598db69d731bb1b672d8758d6f)
(k 8 15 0x146584e78a08564a32bd6f0c0b9e282594b0a7e23a5647582845721e518634b08ac876a82519d6b9ade1d65cc6191359c454ae8b393f16f10f2deb1a92b28604ae887b0eb18b1acea68e7887ac62e658d6f13d15d4e49faceacb4e6d8604675b32ca28229ad7ac29f8282cea7e1753865cca10dd2825cd9d65c3aa29ab993324c31c535732665589093d057549272e9aca112a698609cb2ab297d11d1396a4a111d1396a57969c0fab3ac0a9ae5b0ead82caa48cb82eca91ca2cdd30a30d1372728372399cae5b3aa68658bc92617374c635796cd4161d6319714113c11619b0e302374bf06348fb36aca6615952447c5649d0ac9ca598c6af2a0ae6282282b98e9b0e72d635bc089b0ead876858ced31d594e430eada7a22661c6e43959d0bf69d630ed1a961cb49a75cd4d59cff))))
(br 203
(br 163
(k 6 8 0x2ee13359c106d7b06578bb86ad133069f9b62b616914ecdb0613359c0ded7b06579d606ad5d1ab5a5cf44c5dc89870ad2c18e19cf56ccf)
(br 160
(br 177
(k 8 13 0x14673d775ccc380a3392e7aeeb9856a6e678c18a92ba878578ad27a306a48664b88eb8db575775cdaf0c1a92070a9268b3a4782e649a2e5bc2bac1a1e1a75bc6cd873fc1b68793d03b4a315d3766d86d8a376d7711360c8b99ece8d3831a6cae21a128c342aea7ace832c57abab9aee2e25d4aeb06d79420c745c29a548b79393641b667ae617138e6c86cacaf2836daf1fe1525750f675772cc33a3fdc32e66cc2eab9828c4999e5bd1769c364b99651d521edd9390d91da1b25d8cc9690e1514a90ed4e59d5dc43c3b57560d79)
(k 8 11 0x1b61fe1fe9f87fa920e0a8a9c87f976b283851d0ce99e1c26558344c5348f8768679ca599feaeae623e0d943db31733fc18630667a72b28d58d5b46089b9e2cc0b331ce1674cf5cc6ac5987fb3a1fe6151f4cd5d5dc2ca17747c599fe1733851d5756f0aeb062e270cb98b2b0e7f85cca30aeae6898b99fe5bc26628ce122687aee26624c6191e15d3fc5cc8bb0e2725758303fcdd1c2aeaee2e647428d4515d44c57444c32c519c2bba1e4fc3645dd393fca10bb8d13648f6755b))
(br 166
(br 187
(k 8 14 0xa1704578ed06adb3605791ab10f2f2d186d8bcbb62bc4e45980ab284599c29cb3a0af07d284e15e4cf5cd5d02e687aba044d8143ca93b4a11811da13900fa9c9c267942b9abaceab60c73fc156708d12bc3fcb3065b5e1567f9cf18c89820c61abac1ace2e6674196508c0b3a8782cc508be9968786a59d0ff5e4af08130a8faba2f247c43c364ff0ff47c8111f2f2dcad29988f8768b39b33fc6cd1f5cc3b4ae8ae8ed6745a490a3e878618a28cd3024e4ed1813524e55d6bd63)
(k 8 13 0x524a74fc18e3b51333d9b031cb34fc2ada73fc8b84e48e8bca8a6783b4d99fe9faca0b35746cc29c689667f868c4695645d335a4266186e19730ab2e62e6c3b3a7fab60419fe74cc311708e863a8adf9a706e9216a41064983186c9265d863b4ea2bf62ca126469a723a559feb9856c69d733fd1359c35e75d8702ec917ecd98b999e8b8b397317333c292aea1ed3ac62b61675a4d52ca0a14fcad85e55d2d2b3a262d20759623e569036dd32848faca9f89b89b8cf6755b60432257476a3e0c31461da16931cc314641a3ee1818e8f9860c30c328d1f1bdaf15d099b029ea1e0660ec4484288923c5186053d43d8758d83))
(br 178
(k 8 13 0x3460a168d6f04dd810eb5dcb30c3a72ceac618160d671130d1a72474ff060875b76325810e132a9cb069f816a30ca143c43c678c35e4d98284db15e33a1db366cd9775e4cf15d0b333a7fa7eb983fd9b11f0bba3e6d8d3872af21ca6c9feb9ace19e43c5cc7f8b9a422ee45d6967428cc38d98f18ed0c736dcf1771feb999e19a6a457466aee87af20bca1e33ab9aee8fac6a28c08c0a7a1d63fd3f0c311321e60d5d30e9c87f861ceb24c6191e18e6dc58c89b9e27a047b06c3a727f87685cd395742ba61d3960d0f1871215cc27289861d392427f85cd3924275b069fb3a0c3a727f82263ad3f6944e43ac89a7ec3b06b3ab62f25d4ae96f15d2de2de066a1ebcac6d39b62de2f2b98dfb0e2c65e48b16f29c56c352cdade619fe19d30c68da92b61feb9861cb31876742e667af2b1a2e30e6a41d620c2bad8875b0ece91f4fc1ed3fd9d56d9513719d2f2186478a361d6360d49)
(k 7 12 0x302ad8b783fd9d56d4909318128430d9d19e0ff70d6751418d1567fab60ceb02b78364709fe0ab3fd9d56c614bc8384cf386ceac6a4861c5e4cf58d455c42e6758ff1174f41a73368997359c1663fda70ff32cb9ac6a28b783fda70639661a72e667af207c9b2679c36751758c6755b5240b99ba7face0b49ba7fab60c39feada7a1695bc1d67f99d56d495f43fc32c6db9e1963fc831731d71763fc8358c15d58ccf2cc6553d5dd1d)))))
(br 112
(br 217
(k 8 12 0x6da8a1a245cd3b029b88f8d78fe29a504ff4fd730d3a6eb1835e638504c32bd370acae20b5149505af5a424cdb84e4aca823b4a123eb2a7e075ac23e5810a0b5eb4a8ec18a69650bc9652fc594595834fd731410b4a92505791836bc1fc74cbcb068785049303312659831ae9a82d78595415e4ff58d871810cf51431c57ac2139664c0ab22f233a5e45e4af18d3826451f5653306d8b33dc5058310f26660c1da5999ece826633d4556460d415e42e61792bc8799617261a8a8fac60999ee558a28639567f8898cb33c50460c7308f2ac1a2132bc9391635047332d0f56c4cc2cc99b0226633d6951d77)
(br 224
(br 187
(k 8 13 0x51c16628d5d2ce51dab10f1d730e43d650c3a722e4d956c5bc5bd3d18123e0ff6048fbbebc823ea6ad2282365596443ae8f832cab3c6879a730ead8ae89ba9a51dab4cc4f4ad868af21b231c43c831397645344e4bcaba56dad0cf0cf1f4574991dac094244c2820d94dd595bc61c8fab661821e65af22b243c564ff0cb5bca11410ab32d1f4cda30b493719ea68c38ed19e3fc0ab2bd670b2b4aada9a1653b4aeab29c86dd672b60eb0a119672ab2b781da509466784ccab1332bab895e9e8b7833d5b2b29c8bcad233a56cc2abaa0b061a233c3e415e9b8cf5e433d691bf0bcab667a3a0cd1697bc7935ab28669d93022f24c8a69da3022b4768cd3442caceabaaca8a1332bae28ed15b5943b55914d056a66ac95e2b205098e898cb044d5d284a356ccf4e44cc514b49520c6ab667a7206399e898658af3455d50573)
(br 193
(k 7 10 0xb98c3ab62ce2ce18ec3ab6b285cd3f2cea68ae89ead2a381da9faca11e59d6913929a2caa49fed482deaea82141575470c3a7208f4e55d07fb0ea4acaca830eb295d28e9e8ad9475241fe3ace9a7e51c9ba9ac08b79990c31ca5f58116f33aae86c872b02302156b7ad21ca2755d4f42de729690d533aaea822ca27ead86a8b7986b8a2a0768ae942b2a7e2e626eceade1650c76755d0c33b5674e559)
(k 8 13 0x5a8e261830abca82594ff61c2ca5659b0c3ab68b81f47aaf218127eac9422ca564d38ad95945cc368c292a099514928ec082fc9bb460bf3fd9b565335bc1ab514ff0bf3ac574ac93929a70cc306c8c3aca2cad59b6187594ff44c514be95928e99ace23a35a44d6507f14671c6344fc1daa0ade519d627e27e2ce3fb568980b51fc2ca5089331d5d10edf82bd595bccf66c3540d56fd67564b28cc82a4aeb7e9f8ca96519d34eaeb0e2b2b7a821655bc59587524ff06548eaba565410438af5653916f0ff61d4945d73)))
(br 210
(br 193
(k 8 11 0x60459d69344998ad986a683955916f5a458d850618d55655d07c8c360461d63534332728d92f247c58d9d5954906195d15d6bc56c61d6367433aae8ed186b3a9a1872eece8adaf21a953475d5b59d651af33a19d5742ac5fa66b3ab29c88b85656f30c2de728b515b3656507aaee14d58c5656f30daf057ab22c65bcc316328e266575595dc36458cb79ca272aeacace8bb83659d2caac830dd3372c087a95b156b4ace9e8b29a932a2ca5a43556f5641dabc85646fd5b4e46655d6745bcb4a3ebb85bda90d9644d797908789c95d6bd770bf61d9d58d41)
(br 187
(k 8 14 0x28e2c2574b38b4a8ed58c68c69fe0ae99e31cbca7287ab614d47c1795050f16f19e9bb7621ed38598364a314143c08e43c2847b28caf3dc5056f14d47daf0ff1ee5bd8758c504196898a333c3029eade2724f4ff0cd10a2bc688619ea478ec98106dade61c87ac62c651d1316f30ca116127a1b2139564f523c272ae828d472deac87b96f58ca16bc0adbb2604a118621e56c28ccf58d4527230a372594ce95a30a594ed23aa0af214d28261a3ed18658a0af218e0eb284d93fc0d96753d282b789e8aeb563224f4a11590d115a285a3356bc9672bc1dc3dcab1915346442ad5b5051f4cc1326c8c09f25a417959cf78f219159dad594344508af1333fc2bc8f97213a2b4ae8569a2b48214d10a33b4cf5645f4344cf29a8e830ae4959674bc8a69592bc1daa68d08ed564cf4e573)
(k 8 12 0x2265bc61c878f70a333c30ea4adeb18534f915d47447cd6913595730b2b7e2fc5948fa7e1495cc524a085191f74cc35bc13f3ad731860fe89ace0876fc28d6f33d9b09cace2ba4f56f1675345bc5cc9f96751459c52587534d514517158c23e998c6ac6b7a8230e68c525731672c6292b9b4e2ce292b9b36b29fe0302e78fe67ac65cc30cb982d4931b6b18505632e67fb0e0a12ca2743649999a1865aa922b219d68d654f42b2619635056f05fa6658c565390b50c34cd3d59d170285c7266b789991359d47)))
(br 187
(k 8 13 0x28e4cc2d2a38604b496130aa3b0615d1b2598365415bc0cf6054d282c1ac65cdaf0aeb562b25742826cad2a38c68ff18728287ab62de3be284af3562e232d5b4cc137574b310f7ec2ba4e5595bc186c3ab630e99ac614d15d565390ca95d6bc2baa38aca66cd8b2b0e9e8615391595754160c066ab299860559574564599a2a280a133d1357476844d5d1dab28ae8ed565390529420cb36415663a261692a42c6688af1132855d28ccf0b49521a2ae9fea0ae6ce85745cd4d4746ac658ff1ab15e0d128ccf0ff2b299816a3b46894667ab6b9867ac6a285cd5b0cf3b26fc1fead942a6a7231a6640b995acca8a58cb49525bc30a658c2bb22e660dbf0ff16336ca14e5415e460c5143ad4d5cc10627232c6f60c2acd593929ab98c36bd67)
(k 8 13 0x2b29e94968c535670a69593ac89ae616643c0de5199e1594f42cac3a92b7ac61410c09d6ac9862de2cc5e49fa262ca6046057915e0d628d6f33d7366c199514c0ae619b35eb9a7e04774ce58dfae60b989caf22ada75045cc28a55b4eb2ab6c38d399b15d6545e43dac627a354635415642e62e63d8ab69c5cd9b5956f3fc346b28c08c097e0931b6b29710933fd8758c30eb18564a091e61ade28a594acace8b82bc99ade356b3a8e30e5744e459d5d5945cc5a567534a389f9390b2a7e59d8d1395a415e505472ceae8a08ceb365cc5947fa7e28268adeac89e96716f2ce9f85753d2ce4fd65075a7e09d5656f5044f44f4d515d5054765427ea683d5590c327ea6a720e519a6895d5246744fca3876b2228eceb362ce28e3b4b10af2e259cc36bc59d874f5810292a0b5eb789e94d59c0aeb3aa4aca2922ca408b290f1fee9a9a1af5bc5750f5058758d83)))))
(br 163
(k 7 11 0xfe0e51eed99662f214a335af0d91da899460a28d96bcf7266578578db3668faee0c08a1565c70f71a22e41b2ac8375af3dd1d19abb8181674bcb3675a66b785f857a261456ad3359c3dc32cf50578d79eeacb6623e1963dcaf12129a6689e9eabb85d4b49b617e3986bccb2bd130ce9670b7b3a59d3f66c5744849e8af5dca0b5e35e2de2559b11a504bf3ad83)
(br 187
(br 160
(k 8 13 0x352c295b2c21b63b475b3a5e83063099956c5645bd612cc6348e8ed5e456dab0c6867b0661c36c75a1eb1887ab6ce99613d36630eb1ac234656c14d27ac8ac6d79420a6bcab19852c25985bd8518513d56dc104c8d5475796e42deb08bcab6d58b18cb07d30c67832d592bc2c68e856563146579ee2b6152b185095e187214294a93fceb674d90d91da1b27586d8ed1fe1b287ac619e3fc3adbf56c6acc183e94537ed196f11311333c7fab6e081727295a27276af2b282747685e9b2ac8365595bc2e47f8c356d1f)
(br 166
(k 8 14 0xb18cb0c32666c8668324eb574768658d930d9d18326ed78575730a15945c476ab61421ca65a66e08594658fa272508ae8c359c668658c33642ec59c5d8cd6e4c29da26628c5ccb29662ca36435e6c9425d9ca36660cc39d67f87c8518b33646586682a4cb3dc72aba0394a13f6b196628ced33c3449980c09323e9a27c9b21a21fe99830d371f450860cc32bab39ba09b91e1dd3309ba66619d6578ae9670f74cc2e26c82b640ac231aae855a667b8dc8cd3b5450e54551f)
(k 8 13 0x5d979226196758cf0a115615630d873fc06ea1e33ca30dd19e47c61ab6d187f91f09918c2cebebde16159dad07f91f56c3fd672ed730cf15d1f2ce86e99547d6351457430e5098156c5143b4c39bf56cb4961674575674f438ab38b9ac6156df856cb19f2678264539b2334344dd3fc56d3d474574578cf0beb3a061b3ad1acab78364689f23ad1d06399e30cd18645bf19e37e3fc1a26e5b747d6703fc8f9b2688584d13b55b5cc30c1b2c88ce8d7a3ec69a211f30c2f2366b9b3a68b460cf6755d065991584ed58c3e45587c9b21fe7584dcd13b5335142de7583363dd9d36432c1fece9b272a6603259d274609d61fe075b3ac1aca72aba19d065972b09ca11a30cc13b53d0ff0b986759b3fc879b299872aba0b3196dc8c1a1e33ced4e559)))
(br 193
(k 8 14 0x15b2de7f8b7ac6a4859c44c2acca9fec3a7234665458ccab0e0c39d6e0875acec09694f432a58d391632d29eaba27e226d4830e7591f4fd95137066b3ac3ac6a4aca0d159cc2861a6e4544dc2bad39710ceabab2a7e2ca11f33472afa156ae868cb29b23dc3fce5061b366bceb6756f52431cd39af16515d36d3f1170b29caae8ed59d390eb2d21b2b381c568dc11331fe2bd9d5bcb3b363da4e44fcb7860939285c102fd5d4fc1d6728d95bd9d0ff1b23ad67594182182ce8bb5bc36c6cace61a7aac859cd5076aceb2875b022d24dcb3a2626e1da1a75257511f5a53f0e51393b4aeaceac8575670768667241a23dc51b5e5f90f61d635345bcad85a4b29b630eada260899b619d36ceb4fc3ad6f56433ad78758ceb5e2f2594294aeb3a87b0e1756bd6f58d41)
(br 139
(k 7 12 0x51af2605cf33d632e60a28e2619730499f2b186e9a317d4cc33a5254d282654b0ac6292b99fec382d45155b30c29a58cb9b0e7f86195eb383e4d9050986334be86caca0dd30cac861cc358cf907fae617911ed198658cf55240dd30d650394ff186d1ab29e858ce55056f)
(br 127
(k 8 12 0x15956d455cc18531a6443b5b3534644ca8c8b6eb2ae69f8524d9aca11d1566754d0c6b4ea081b249a265cc6542d46c86cba6898bc9d35cdbf5955b0d52ca17963463a8211632c17edd85fba6499862fa2922face96135ea6b9616516118d6bd4d1790e5524b2a82e98bca66d9ac6c388e86c9690dd5f418666ceb19b2ba5f4e556461d655240f536472ab20a168cb1aca9e85e59b34658c30e2c6528b1b5a6c9d619676a82b78d38654c39ba1ba9eafa0b99aa2e67585cd9b3b5451634f49cab20b0b0e9e86accda8a0d93753944c16123edb85a9b12c2df81ba55b6ed3a8ab9aca1136ac574688ed5cc44c58d8772c3445655d1653b5a753567)
(k 7 11 0x59461cbf028ae7af2ac889aca878b9ade2265cd670b29ee14d61cbf0b28a343ccf0d7ab21875c4b2a92b7ac603ac43ab2df8d62fc32ab28b2b6e9f84749f9495cc2caa48b2a7a1d6a08565490a94f42ca75a82e9986b7818c32a9f9d6b98c30571651656ac7f44d67051b9e2263b643b7e0dd28d6f33d9b)))))))))
(br 84
(br 196
(br 160
(br 177
(k 7 13 0x2ba07f976c38a487fae6cba9a1971da3fd6f5d4196c881fe3665c5cd1f44ab2ea48284ff5cc12a474d9292f296636a5a41167f8db57432ea48b7ae6ba9d223abc85287f8a530e708fe8b99b575539067deb21ede9e25a46d465c45b321b365cd0ad28e8678bf99736c4cc61d973fc10f33d770cf6a5a15759d)
(k 8 14 0xb7847c87a9ab486399d57454c8f91e34419e8f9da19e54c4e54d29408736652aa60b78872955336c0750c317a87aa652aee758655830768db67465aee29a52d6905a57f33c272574cf0cf30d7756c1b62ea7699e65c5e58715d5fd5344c27247cbcab6296067ae6cea9ab48524ceb2aae8d981e25da9a47c5cccb5dc575951bd0bca9a26661cb9a3e2f247ccb5dc374aeb2aea8be16f29a524b99ca1969c82a6599961665bd4917f1335dc4cd6f1532962fa3eaeb5205257161d5311f1975c4bcab606cab699847ca4b52a9ade4583949c889aeaa98c2844ce169417e9999939437418632d775353956ca13fc2ee5bd5b2ea0c29b63fd7f04fcdb3ac70830a5e94274b56ae8a595b0ad97322dc10db0e91ba7fb0a0490e16654b0ff56d9d5a51d))
(br 166
(br 127
(br 179
(k 6 10 0x5d9da2d2ae8bc96975422e61d976e461cc1a07372614186ad99767d9d1730d130e6c8649d6908b48a9b7230e306d29696753d16918e2d26c8ba96937461cce9733ad1d)
(k 8 15 0x3420b9b02a98c886e99d5cd631cf18e6755b65c19f56c5d472ac6a4a3e0adb3a5e54b2e608fbbab485d8c30bb1867a87aaf247d5b17302ecd915d2f265b3aa58bedf8bc84e4bb15d2546bcbc8da7a8999632bc8f822e5759d2f2a597317c296bc89c8d7aea26652d5d3d4224cb0cda90f10709969c8b4a7abe831d331862eaa98ce91f58ca15dc52c3225cc0592ec8f65c32edc966e983954947c60c34a9c878aba1b660e0328c2ec5f9ca5a59d58c352bc8e5b3a0c765c5d4b9b5ef68197805ef0e7ae6488ba8e56bda909127a142b9b02e9865c3c472ba65999d2f27242ea5cdd333a488395a96bdb954c1165f82acbf2ec2ec8f05597e1f4508374c70ab2fc6715318e284cb0be97e47b3a0e55251f0f123a35267d395e55b61c30623ab988b5a53f))
(k 8 12 0x64814a9995e6382e8f514a0fe1695cc9995e649961ea30e5f81bd1f58c17eb1ace10e47c3846883457d2946acb484cce14f4c92bd7730c1868e8475575cc574b995b23a2b689810f30d9747d6360c166d98c3047c95344ae9921631a20ba619c2be8ed5dccf0ce88708730d57061a3a44c44dd705cbb630c8759c10f684cbac622658d6769c4fc4fd690c3b3ab18b1acec185e539142132344d906194232d0f15d1b22ba6599e47d7736c16724ceb0b32ba6d8574db2e45dc60d6315d44cc70e109321c539861c25dc32c638c358d1f0db2ae30e7091316723eb197e2d25745dc43876986c08688ed1722fa3b4c358c5dd1333d530f10b32ce5c82c6a495e7a82d26495e1ba0dd0fa274d9324f947517))
(br 142
(k 8 13 0xc31851815fc59c31d7f3d418e6d8af157095604cf384284ab84a8bfb9ac09d2a58302c19b69f8b78bcab60d39b6684374ff61c28c6743bb4e1d4e90c3981694ae82b6605a545c2422d59d61c3a55d754a158c33c6f46ea2e2943aab19b618758cff11714a2c66da2a1d26bc45d9d32a19d6943a4ceac67fb02b8861d5b30215b31c52cadb862b6d1ababea922ce0c34546cc45c619fe22e60b02ad8d99a33062d43666197755c2ce2d5831a33665c459d8345d5b5a53d)
(br 139
(k 8 11 0xd965c2ae6791e34230c5787057d5a415b2a6b8b666c85f8cb395810c1aee306a584cd811815c46057d56c196ae866c649b23958154cff14b059d995dc2b6deae2305810b399f070b3ebe97752cadad21fe0c098e708dd5fc31cce86a4ff6042b6e1b2ab8818131daf384ab9695dd5d3d427a5d459c5e4b48c719670afaa581725e82f45089333ce50c09966e9fe0c732c23c931da2e632d7d385534e41c2648c08375875d4ff031c7aaea6e82b67fb029eae21752b62b6ae870a662661bf32ead98ec099f3fc4cc6bd8117967cf55f549)
(br 158
(k 8 12 0x4cccbade9c831cf55741eace9a903fcf55746c43755d6a56f1b322a1d33d46745bdab6a55d5c513061cd96644e43d5995f443c3d41b67abba0b53d5a96bc16a8988791ec3ababb819b5bc6ad87455710325ab1962fe5bcf56a43d50f575951671671d2bf82945e8c136c61ade049a968999e2ba19ede8c3bda1d232e61d712dee68bf96714b28444dbb17f3d4ed075aba33cc97a41d2bf87a8ca9bd69d870cea1ebbb660ffb0e3b46f59d2845744cd6f2960d93d4574c961da90cab0eb39fe32e59cbb8bb90f1ea608e55f581)
(k 8 13 0x5f9fe181324eb0678db3fd4b0ed30a0db3d55d0c08cb3857d0b39972f2c28768769af5dc3b5675d42b66ad9d2f219e5e5970bb9b617736cf523d5d7cc1b67a865cbe86dabace9672f48706ac6788f36d5d06195d36c374ff5d435e374ff1791976a4c09d62e6604e15f4a14e432a35ec386185bd133023e86791607fb0eb791f6a5cd5d465447ccab7ac28689850e9654dd0c39633ac22d1305ea260b552d636159d0baa661756bd8705bd974cc43c284ff61d815f549))))))
(br 203
(br 160
(br 177
(k 8 13 0x2e2284bc830674a7a1453a5712f20b35c54d0734899d2bab8e6c8d894d2ea2ea508a68a6aa660cbab5e34a654655711831836c4d0aba16a15d755a75d4e911d5e5491a114d0e9574ed1a11752fe63a2e01f4b333c6585f75416618e126679d2ae859a9ad48a686cd915d4a13fc2ec638534a114d6a5170ae86c9d2d88575715357736d7301bcaf21e6186e8a51135741bd8315d2ee618bfa2ed0860cba8e133c2ea574cf30ced06bcdd9735dc6a5830f976c3851733c32c575a9065aea574a11792ea7cafe2d22f2cc9710bd574c1a1e6d869d7f0af0a15e5af031cdb45c664b8836df3392aeaeeb99873fd9d)
(br 142
(k 6 9 0x638ba9420a121c29aba9ba0b99b62f8af364f70b497231c17c509b228a16636647ad230aae9261b2a39c21a72f43845fd5d5241fe17444ad229219eb9aba5d82ded397156c0c320c5985d6f4166678c322569364e9)
(br 162
(k 7 11 0x31c1da1b63b5ab5dccf1910a1332e49febc8a6ae22f22fe6e8d4815a7f9ca1fe6cce15e54d03fd5328c3b67f8a994b36d7305aa8ebfb3ab48b985fc685876756956c2cc5080c71867495ebfb3a0ff2ee1ba18674b4ebfa3e19e3b4674d4859bfa7f85c8cb019e70aee5098e2ecdb5cd5d)
(k 8 12 0x2965bc614a69ca30a9c8ce8674cb1b254d4d0ce996a3ad20a9b3a51ccb029a5098e6782d46399e76ae6ae819f4e46cb0a5c55b1530ab5dc5dda10ba8e93645e4ce8cf15e65a8e2a651cdb5a451c57817c879b67086d82d59d0b55cccf0c8ae660c1b663ae2196bb9c2508708ed2cc30c186d08bf85cd834fcdb31c2040fa509b624c2e6c197643ccf3a55d44c2de19d4f46757f51c166d98618e15dd4d5a40cb1421e2365956156f01c2e4ae6bb86f4ceb2ac2ad2a98c288f0de8d9614e91691696159d56c5cc5cc66c5cca6ae2c38df8b7b3656c69de75fda905db3a14d6745999647c4ccb98618e11d4af5dc166674cb0adafea4831cb35cd95574ff))))
(br 166
(br 143
(k 8 13 0xed54c2ee6895d69c2a6768d9384186cd83457354caeb221c23b43b5b90618cf07ab22639da2a66eb520e130cd95c458ca995d0c71b2384c31770d136d731bf0c35dccd8c3b42c8ad20cd64419e66833cb33fce505d0639eac88dc8cf69ced0bbb3e0af32c54cc720415322c618ca674cf38431c15322c6899e72833c63b4e1eac89da15331c55c2ad5333ce182c674166ce9c21860c4709ea6caf21b2375210bead20c354d790156688c35a4e15dc0c33857158d151711832a6b48a99fe0c360c6bd5358d49)
(br 71
(k 7 10 0x558af5dcd10bb9326c8a99ee19a32416619251b0ea99d63062ce58d771834fc5dd0f0ae9123ac58d7707f04496628d8754cff36c0de21ebb9b645cc715b0a5aeea988bac62a658c931630b35dc5dcb18ff3445dc3fd535e4d91532c6a484396355ccf)
(br 188
(k 8 16 0x604638e532c1b2bb9860e131ca49b60ed44cc18708c91da2fa3c43c46533a1c2a59812843067091328e65aee068aee709130f11b260d475a430c1450b314ece88e8e12b43b4a11b2e7ae60379425a5730898de28c61b56d7870945070ae65083f8f732c6ca96bbaa612621c28ad798651d5733c60c1694cccb1a215d2cccf0c914a61aee2ce0c932cf91e28b87587899ea395e1695dc35ebba8e06cb22e49730c76bc1c2e78574b498ed7aee18e19131daf11d7258754c2d2e19871696e428a196aeae61455ccaf5dc3b62cd731b754c9c8ae8eb474c759cff)
(br 179
(k 7 10 0x1b26895d32c30e4748507695d5cd772ec1b62ed7321c54c5cced1711535a4d116930a4755d0c3926364c331c21c21ceb16936c3fcc74fc2ba6d861cd930d0f1831710ff1835dd69061b225c43848aad2d89a21830ff306bbad21773fc61a72ae8658c345caf)
(br 80
(k 7 14 0xa9aee33ab1824ce11e2618be94918622c28c302bb8de0de24cc331c272708bb8b3334e51e2ae815b6e4d4a8ac09da13323a30d8114975ce188bae61330cb5c4be973604c3b3a1915c422eb9b021c9322b98538e9b926bd7161d530c90cf3b46185d5c93225cd17065aa635e2a6ce98ec3ac67f85ccb19b62e20c730d6360c18133ced186272aeaee8782922e28e9b6aea7e0648ff30c2cc648c345d630eb1770cf51ce1574af)
(k 8 13 0x1735dc830b19862ad0f27e63844cdb0c711d2ee5d8ae8a9b0e659fe3f8ab8d90dd1a915a22e57549214186689b2238c09691a95748b8898b19baa499667830ccf1172662c65dcc33643fc22e574cb18c45c7f83fccb52483374af17708b9b632432c36481192384ff27a336c3ad234a3e4ae86c8e1196b48aeb06b886c96314e2ac574db08e8f936d3f0bb98645ca395e1b13448b95d0ad2ae7699ec086d8bb94533c30ea99773fc57aface82bc7fa2e03c46495ed9a2e0c32bc7fa66bb9870e78c766c38475a3a61c44c3d4e685f5fd1397347ab820af204679a9675735dd5d0658619b2bb85cd811e216931c2d263b5e32c31ce7ae6bb8768cb1b60728de6d94e14663b0e7faa61863b46a465aba19d5cd171912e61726a40a33347098e7a8cb5dc14639463aa6c39fe1e222e352334ff0cf30d772bc065aba6d8c35dd0f58cb3))))))
(br 163
(k 8 14 0x1492ba6480de4dc7f27e648cd21c2ea508c11b2334a70a2a665e42ee64874967182324dd574af0ae8833fc345130ed1a2a9854c832965189e88fa8a34654ce52ac52c899772d2296b384189954c2aed188f8ff06e8b35749954ca31133465dc2f48bad259c47d532ac87047c5b3fc3fd5313f0fe10e3395610e5dc45cff28c8f1530a98febf8ae9694fc1425e5911124193715d2a621d4b29cdb0e108992615d2f289a961532662f83954544cab5fc28a5755315b2ac179575532cecd9fe29c306b48c1aba15d60d17068ad21ba89870a665595e658d78ab068d7f6942b41fe44d533b6ceaf2b48b8851af2ab85f4384ed60424c8f33a3a55b076ab6302b8828c59a2eb4a7a2b615622618573cbf8fe30657b36b49575241660fed79fe44c5142bcc1890aa67f8102bfa8a5251366c3a51d028cbd1963f8d08669c21465e8a59af22665b9e2bd77574cf)
(br 169
(br 158
(k 8 11 0x3d42cccb6555d1952ce2f57d01e27fb0edc8d7b2a06dac6dcade28a1396a56f5f5490ff0cdade30e6cbd20c91ca11759dbd7a4d98cd829cb32ce132b1b0e7fb720e908b5bd9b0d8ace1d2bf87fadec3b2a2ce2b66787a9331d655d6f5f5810cb1cf13c2eea29811812eeae98e1e23be36d630f5715870674e5b02cd8ca9631ab32ae2b0e07aaba6d87591ed7ade16f6e42b58118118121ce915d1856047ab3abf8c88ae8b79b2525af11532a5741fe44cc96059b044c619b15bc44cc9604ab33d71)
(br 164
(k 8 12 0x2e20eb19ab88b8b6a7158103a470b9a37a714ad4742b49c99abc877cd98db58c0e51632b466b7269d795141f566d6f1875a460571115115804605bf03b3345bda75e51d674604619631af2e6ab8b48bca8a11d5c5873fc19b604c3ae25e57f65430c0bd30c46ac68f861d635fc5c43f6dc9a736c6bdc55bc3ae4199b08d061b7a5c56f6bc6c46fd9d1b10a137eceb922e212623d6375d873fd85053aae5fc8f86d8ca97933c870e90ab14eb7870a3e1e2384cf30c11d66436d871bc372e4ade7588f8e195b2e6c08b9b3219d2723f8c75a4675871bb3920eb3351d1c96a56f3fd7d)
(br 156
(k 7 11 0x2643ad5d16a30e539960d961cc31af30a574be8bc96930a575c1093076afa4197a1952fab495d28cc707fb0a0ed6555d1771fe1863acbd06bc55996bb890b0250afab78598e90e96543b55d1955e46742eeceae6beafe052b3abc8b98ca8ff5a43845ccad19a2e676af2a28384568cd5e5850cb1da35e5cdc557410e30d450bd0e132d7719b0cb6bcff5f4cf)
(br 162
(br 103
(k 7 10 0x1c9322d58e6b322e21a233276ae61966455b604156c89732d2f38b8ac64840ed69ce90d39d210a17157455d7d3a4657942fa334e511d3a411f69ce91f5cd0e51d236c6bccd9fe5f435631c36c7fb9ebbae6074abae29b369d9d1692fa0e217d385c952c18e7fae619a3a51d2b579)
(k 8 13 0x3844986c8419c25184987090629ccb1860cb1fcdb80de66cb9926bc8cd1bf604c759c1c939e6bccb1fc72432cae86ac65b92574836bc5e4d88ae9af6741d4509bf0b529dcf5ccc75dc1963dac8b0236e604b9865ababc832d812bab8833573167322c0b622d25e45e4ae98176419abc9812859d61c17c5dc8f066aba4385dce11fe658c30b89560768f65583b45720cc32c60b60791af085c114641828da35ccff31d1f1a92fa0ff2cc8f8e90a71a21d276bb256c52d770e91c2aeb023021f236479c7ab521c930eb983391d604b370455c604ab8d931ce90cdb9218e55a3eb88658ae97d3966f591070d1f57470d912ac5759b044db331c6748a9811fc44cff61c36c6ec8996331d4b5e57f))
(k 4 7 0x35e758dd02ee6d8e95fd810f14854b)))))
(br 142
(k 8 14 0xd9aae294186a4861aae0eb4fd5d1632bad39b62c64f456c384b78b999eb1a928b80c36acb9ace2e6b1a8a2c656d3d1b30d9302d38365a556c32d69524ff023d9d1d23aa1b25e4c0b4a614a108f335630cfb7e6a41d2d8b2a615691710284c358cb3b021b169459d855a53d0e918758c33c45caf52c0f5604c70c098e758ca859cf5604ff4fd5d60c0cf3a5a11631695cc3a459afe6d8579812b69e815d33cdb0b31c52bcad9feb98294cf0ceb5e1762ba57ae67f8688cb0d15ccdb58d455dc0e933cbfa9619d302ad81fe759320618fa254c73a55d17911e2cc15eed8bf94b2aee09d215b30d9d5a5490b39660af59c1d27fab66186d81d6374af654ad9fe2b667ae6a28619710dd1c22ae60b023a66ccbf861b0e68d694f57d)
(k 7 11 0x1691675d40cf4dca5ab61ea60d691ab07f94630d9b0b3b3652d835753d0768768c366d5d2b668c5e4adb660d95e433a67a96b1a8a1c20e12eeada7a0c09d2ad852d812d2cda92061b56bb96918111e366ceab6186b3a8abe830d670724ff3d5631331861835dd5d1952ee1373858156d3d0c0ade1fe30d5b19d19d30d6352571))))))
(br 217
(br 180
(k 8 15 0xeb2bd770ad85fa8ed28c914158d7f058cb999e4585cd4d2ac28e43d812fa1814f5770871472ad7f6747d0852fa10f4cca087f916a68116a68f20cf47467d4d44c1eaa6b023b85f445a9a688c08d114d194bf0c319e10e4cc30c8b6042824987f8c322cd12b433c2b4be8c3a9a688c097e3588e8689395f432c31cff08b33d4d1f57902c660c732fc44cc736c07fb0ea997e758a08f51872eea995618e45ca085044fcc3b52a68a294d5f4d124c8f05598e0de6185051d0b5292a290a1411411e455c8f31c6192622e2fc24cc7186579d213f5cc1f2504d0874962a3afe2c617d29a7faa6c38b994d1ee2e629abca961912e67faa60cb505475dcb3)
(br 177
(k 7 13 0x1f2be9490c31795c43e57d514604664c0b062fa17933c5cae2a28c0a7a8e83a42fcd3b3a2b42fc7688f95a5c8ce8ad3d57902b4ce8f55e54530aa483646599e61d3907fb0e3025fa7aa98ab845571087b0647c4ccc1b5ec0aee0bbb5e6d81bcbf30c266a99fec3a9a06959d3657106589d15ace91d5e541)
(k 8 15 0x14527acd8cc98118552d770a5a8a1b28a852d490a69b29eb02c3864468d815140674cf392bcb326440b333ced08f95668b02a281d530a6654b5e4cf4e5770d15fc0fe7f83fd452fd875cc17f5e42ee5fd795f54518509360c9f851d792faa2b4a0a0a964e58505fd4109999630d7728ea2830d414e57914d14d4557167c4e430c878cd1da0cb186bb8a999a21e764ad67445d7d515990619735e430ca58bfae65f5490a3afe2a6b997d0c71d6266658c35dd450cb18633ab897d4f40ed2ac61aee54d396055b17d0c35dc0c33a418674b82bf854c5095a3a5915c41868b94710f0bf5fc19d17c4399e10e5fae6126c3aa6bc81b28ab220d9644ce91d60467433d9130e51c10e6d8c3986bbaf2a6832c61aee9e856d7d0725950cf664bf8be91761d5328ebc817d66ccaaa6a28a6833cad33a669456057152557)))
(br 210
(br 160
(k 7 10 0x11f0659135dd8506193a474674344ad5157914d5c55b0a69455c44757958c3365dcff28e14d272598a10bb94744c68b3a6584fc68afea4aba14b2de2fe8b8bc8d923ebb8a48615b1272f18a4a9ac19b630a16f66d7f17f5dcff177095044d9b5fc32d77674850e50cb3acad51d69)
(k 8 14 0x3022ba52d694f456c19ebc96958c2b6bc96968d450ad0ad525710c71452926d8871493fc578d185e5631632d2d1a8a2e631c65a72bb8f90c093d3242bc9330d7d1570e915a8b845c429b222eb4833c7595aa285cce9574db1492ba1861d22b4cf66c1f45a8cd0525692ba639d20b5514ad181265175f42d2a58b4a7a19e0cb2ac2b4cf5f4356bf85e56333cdb5157705085699ab185a8ad95a3a5691810ab5a53d0e90e92d258c57a964fd5d60d1d0990ad3029e85695d06891d2b44cace19b1f25dd692ce9986585085caf251b46a286159f32a2d21a35a46055b2b4336bc8cab460b55a4aeb06428ae9328ea92a3847da30c0aae67861cff19f60c5a4c294566c8d1873e46146898747456c998ed099a2ad48f90f90d923a58da96044cc768578cb5753903c9025740fa8a9a2b4aee1712d259d9b061d1f58c58d6760c3242848f9da2d211f56d815f57730d4d))
(br 231
(br 166
(k 8 12 0x1ea1131a267ae628e765695dc58cbc8bc815e67aeece88eb42ae89e8cfb6a14767d791676856960c524d085cd152bab88d38eb0d117e61836c61a1ebb82ba5cd77204cf9febc866d5316360c3257717733e7fad2c3858dc9068b464cc5dd874546a55d06d93719e23c5cc459670ff33a669a2a2af20db66c365771771869e8c18352679a2bba2ab485dcb1a8a57541644099186bb861ac69c859cc71ea55c5ccb1a922c6e193f575850c717e1872b655cbf0bf0b995e3fccf22d790b12a63aa22c669695148e9a208f36c614c7050851aaebb99e768bb867af217733d690a395ea4858cbb86d9a16ec5e58331c2bcf74755d0c3aa660c7157730d81)
(br 160
(k 7 12 0x58d45019933d7730eb9867cd5852b3abb85287248fb7e68b4ead869d730db67563515790e52720ce94a3fd3956d851632f22e608f6fd796541775ccbfb3a37e15a8e81a26dbe611e70c2b4d16fd9d5e5450cf06f36c7f87f88a0de51c369bf2741472759d23abcb0a1d23365dd9d4f5691470a10a1674cb1872fe69c2c6bfb2a16336d835240a12d458cc73b40da32c9d17758cff0c1b3a27e7485f1771ee17760cc7284db5cd5d)
(br 163
(k 7 10 0x382614bc9810d1afe0d1b8abfae22ce2fea99a360419a4786c8669fe2bccb17f15e758ae8bbaa668ccf5e54518319b1835dd5d16a0d91d6a98b11835dd710a98e53fc578ed2bac0a7a1796140ad334ca9855e58117932a4f42d5855a41953359d1952342bd1d57549)
(k 8 12 0x27e195604b48285c51633a55d5246053d15d2d219e5a563034ebcac6a295d4e40c366d690adb02c1a7a192684b493727a2d219eb9a8a8eaee0ed38a428ad05dd9d5740d96758156d3d1455246ac59d7927a0a119ab18d15243a55d1690cead29e845c8515aa295d6851d5c40618ff655850c716a19e659731c130a32cb9b2aaea721d219e3344c85f9866d861ccdaf26042e6bc8d5b02ca8bf8748ad5e5713b42b635e5c579664ca8bcb0e15b604bc99503a4c71ed715fcff514324ca85c4244cab0e7f84c9b6a28b885fb0e264324b5615490cb05aa92c281a93fd876e43a4b78768575bf1167fb0ecab020ae91e60458cae9811759d063926524e91812b5714f553))))
(br 49
(k 8 14 0x2fe4394714703f99255aee19a2d2514b90535770ff60c8f19a1fe11ec185347f10eb9972518bf8ff2260fe0ff23e6690eb99666d8ab847b0605ca8ecd85dcc954cb30c92bceb0b99562cc2ae1b2c182b4851b215a324a15cca317c504a38a088b54c68cb9b8e15355c60573282bb90e2e62cc4e4a299a364ff1690ad306498575732ccaf15d1260ae942518935cc505491b28999e2de09354c2fe89a8e2e62cc22687956bb861ceb3fc7f13d0aeafe5bd1317321e3a253457444d4128429a3e88795abc9461ca59aee67814c3647360c1415bd171fe1422cccf5ccaf32c5f4768ab88316f3ac28a8f8bb9532850f21c60c534c92bcc3)
(br 63
(br 169
(k 7 13 0x3441722fc574b33dd810ab8aeafe7b87918128a528528574f7605c721c5bc574429396fc5fccf0b921c2925aa8e3b51314d08f22629a52a8226443cd119219e31ced13d15d0db1bb33d9d52c3dcab51c2b4ae94d3025a57d5dc5141969e9b21322cc2cd8714d2d2106a598127a4e56731cff0574a69b65c8c381e4935fcc7079126658264db0bfa92284872fceb)
(k 8 13 0x226ae8d5ae65bc21c49aae2fa10e0b917e43ace55d4d16f50417359d4d69cdb19b0d8b7e5bc5cd8757430ab99792e230ecaab62e659d4d3fc0659567fab61960a144c68ae6ae87b8688c92fa6785155d2826da3a0c0afa658c71570c91da5f459ae644ccf0638eb1ec15b5cc33ea5a264ccc72acff1ab19168c5e47b887b5647d7336d4d5dc2f25756705f9b624c32d4b04999ead8658ff2fe0a60d95057f5a4b796766d1306795636c22ccb067b360a132cab0f90d15a4a58ff10e6d946d1866c5597e15665a66a382bc2bab9ad20a09395cd771fe518a09266785cd772d224cc7064b462925057336d17))
(br 35
(br 245
(k 8 13 0x6c4aeace55d4d28233d9b0c397f2de29a28466c61da717d73504ff169068ae6ae84e5850618d15a591067b8a19ebe8ad9fec0a9a15b2ac67a3abb8be88f14a345170d185fb36998336b79776445058513d292c0a26a38be8b49395dc61c1eaceaee19559cc389caeeec91e28a2ee65539294514ae8aea82187514322a6aeeb49a22e26444e5850d38ff61da9036c7fb0a9c8c8ad2bb85049cabacaa2604c9b29e8ce85f53330eb4a9218710e274a68be3d23b4be8bf9873fde50a698e7aa8a0bf98e33ced1873fd3960553)
(br 259
(k 8 12 0x52d9d0abaf2a6a2a33e6c4d088ab2a19b6ac15754ca55257d1b133e23c1962fc6529433eb38beaae68af2a2854d45167306a681feada8233ea6b0a9c85fc3d5831851412e2bfb521a95c4bc85bd9d4e5771411414e4a4b2a898bf8a0b0a139655834fc5042fa8e9455e4d157466c3eecd8beb46bb8c1b3e0b522eec91e33660c59cb78a0afed48bf9835dc30c535791475059f44c614c1a7e2822fa5fd453456908b8c32a6be9391712fa2ee3642fceb17d0c33b50f54c68d475141da55d7716f2ae2fabb8c345c0d95bd9b0cf52d534f451cad8cd9535cc51c9e93960c5cc68c52af256c2b617d9f1cc3b47fa722669eaeea685fca68b495d60c5fca6bd26d844d777142ba7b8eb51c33c51caf1676bd7d47581)
(k 8 14 0xe5b46a99475c433aa08b4a9ac18d797f27e8e89e8c3ae22fea38c293d29ac182f2614bf96f1b961d3954c30e45a827f86bcbfa260f5574d127e8eb520b4b0e2d2bf8a685356723c528579a2bcb3628ed0859cabb225fc09331cff61d710c3ae25a468c8f061cff54c1873fd5317ca508e94d15abc9693457d51430c30d7d1491f2a38ab85f47698630e7f8ab97f3ad4519b2fa6c4aba7a18527adca72a980bf6fc4cd4755d9b13760d4d0cd89fb0613f66de936ce285fd9b0eb60d470cf15e2ae59daf5f51d6041562ccdb0c91662bceb17d1a21662822bcab5fc2850f0c09131a241854d332ccff31c23c36e68c430dbae68995615a2261da45d812846c9462a628a344b4953342b99666782bc67bee56c2ce56c9eafac08a094d44c504d130d77)))
(br 245
(br 21
(k 7 12 0x8b8166a09fe45c7b08bae618e17d0bf574ff10e59a6619e2de59d4744d9b08b9a72fc28247a26076aee899732ccdb061d7114d59d130a69fe45d7324c574b7823ecd9775356730c23e4387b8eb23c24c4599621e6181a2b392643c2ce30d8147c4798e2de1135bc2cd7752c24d0f33d53)
(k 8 16 0x4f4a2ad208515aa2ae20ad5a45a452a7a5257d0ae91736c45d7d15d2e22bab4aee8e83b4d88ad0a53a430cd588f88f19e76867866a3ebe83d4ddb6e166c39fec08be8ddaee362c3ad2a28568f51b217e33c1b24c9fec0a7a30a2ce1bf6755d74461423d5d6553907fb020e95145bcc391e1335bc6fc7fb0ec0afaa4aa630a604346bf8bb97d1c3346bfad21b21962e4eb6054515d1135a4c0a7a302a4a8e1391391caadb0a0a133a659490b30be1da50ae6ae8c284991d27a15a7c96619b61c70c89b0a5ddbb5a54119d2e256c392cd9a75cc23eb986799f56d7714511567c2ceb493f226b98b9b023021a2b4aeec88a2899973604bbafa2722824e55d6154d))
(k 8 15 0xbb97d7245dda96042fd694f422e7c8c0ad2a2824c5a4c32bac0a920659fe2fd5d0898d15fd6950417d52460cbb8ddb029ead23025046151d19d2b6a4aba18611d5e423c52afa28ec0b36302cf8c0b3a11e0c727476b02caa8a748a08226ceb3633a13acaa821ea8eaba0cb4cc31c65aa6a290a0c0afab4833ac2ad2a0860c55d775a4c0a7a1660af5e45f5693449f8be8eb21e1868e947605452b4514ae8514ad9fe32a76aa61692b6c2836d7315b306ceabaa0a721b60af5156711f2e6bb85dd5d1715a5830a3b061febb89b86dae628ec1b3a2d2cf8619c51da51d9b6042f25a4cea8a2d2bb8b98688ed67411e638af68d815f44e44e45dd4115b6055d6154d))))))))))
(br 203
(br 103
(br 156
(k 7 13 0x5e54558cae8bb95d5f45bcb183b4b30be96a3b5730408ed5dcb9ac6a28899632dea48be84988b3425f5790bb95676a9616a0558c35dda15743a4ed56d6502ad5b1af58cff1632942bab985aaca76a8218156c60d3715d0cb3b461aeea68b997f0b9a2e40858d170bbae6bc94a05a9660cb5757f0b333ab784766cff0e51732d416a5690a0a32b4cb3b432a2f2b4ade15632c44d73574356b98528a132d775f553)
(br 162
(br 89
(k 7 11 0x2a61cf0d96fd770af1b35dd6505a9b20932d4871792fe5cc2795eb48c68675775a41423e5775e56352c0b95cd770e516a2e5630d51722d43d0910a12fa7289eae8b49b30c354c2d457ae622e2bad08db58d150ab03fd792d476ae60ed5dc2aca5aa616a3b5735940d2bc9495745c41057958ccd)
(k 8 15 0x734658a980bea594615e428cd1a4ad1652ba2a658cbf852d652bab990a0ed5cc6bd63085332ae84f4b522e8a8ae8619b266ae21f20c31daa6972c085a83357d3028b8beabaa48a98674853e42c6454668b1a96ce9b214b2ba55d73022ccd302348a58853e4534d88a68b9b9229a32b9a1ca5759d1e55317c55c6c86915a24c6187f85b1771865594b54de50c314b54c1b2a68ae94d725cd14d14d214652e57928424c6185a86198e29631c52cb524c30c8b0b521d530a5aa6186bbac68f8574a08be986508458932e412622d5d0855046195e7482d4b4afa0872c649856946bc85caba156294568b96041fe58c9317717758c33eab9537942f9464285dca30beaf2a98b897958d150bb95658c2ae2257d30c0d452436434af2ce94606dafaa4830c695e4ad3348f))
(br 158
(k 7 10 0x312728c08c6a826c85754918d2bac496a3a42ee14222d413641645a5772d45dcc0aba5985986cd772826c85a4b32d41462ccd90b33956f03122bd652925996aae87a0ad142282574b3394153604a116f504619b2278a9855c57afa6185a4d92ae5a82e58157515)
(k 8 13 0x6385995e2d415e488b5624312508cd6054b0b551c3646680a325581324c488f8b316311e2cd915a461828431c953242842ccaf2e55d0abb021925f428c529a230d775e5155345342e22f2d38bc8cb60d6314755c474b2ade6c86885bd7d5e4474d90c316f2c68b86a86a96623a58cad5e4cd66428e5a8614c19652fa5aa962f216a8badeb48214a11795342842f211e2cc8b534d13945345982cd9d45c43cc3335810285650ab11e2cc36ca1534c70429423fc1aab496672855851d9d163122186c0a9a5086396666825489afa51cb55754905e4b96946bcbc9ca2b623aa3ad223a67460c2f2c6ae60bbae6c696558ce51690c19b6b18254b314d294a3aee6ca960cb0ed594594b9b1a728478a123a6cade0a4b7e3545098e0d5142599ca2d21aa594b9147524b557541))))
(br 97
(k 7 12 0xab5dcc18a69832ce0db284a69415dd0f1830668a286d97d5258120c2faa28a2949604ab54d1f04f4309391425a8a499a1bd6f05e54d153524cd47c870c0ab60f50c93654d5dc60c36c7685a9ea272a69415dd0f0a6a2a17954ca48b18c2aeea699a8f82b6d196345c2ac8b88754c0f52d46ca7a505775bc8f0a2ace1493256f05091f1bc15d1bd4d59d8304cd4d5f4534c95dcaf)
(br 109
(br 99
(k 7 11 0x47c2828791f2642745744f141214a10b1a822f25054502baa08f2279422a647452c5cd5d5049d24c29654cb190624c8f1791770ff58d3d087ac6a2858c9308b926a58b2850ae6aea82518179514ed53414d515791daa98a5824ca158d412942f2b2820d453b44fc16725450a7ec19532ee2ca7faba28a5a4514bba9606590f1f49d1772855d504ab)
(k 8 13 0x13d2827285048511f13210a508b98a11bc7f21c4fc29ac08ae93a364284624a991ed78e94f429613a57485284748b195323d451772c621c24c3fae62c6704bcaca2de594f705f1426ca8251824ca490a3341da504870a09ca10aa28c90d10d1514cd23ca32b41775749d08522a5c85047d1412841fc52454d415bc8708711e0ae926309151fc0bcaca5cd77504852e4e50a494654c3b487334ab06c8504d90a494136472ade1ee1772e4e55743d1451a252c163504e51b2b780ea2825097272aba27868a2a3f82823797205056f1425c9ca454a312222e6690e0f21ea47c9d1b232468915068917524cd23cb3))
(br 101
(br 67
(k 6 10 0x45ca38a98568ab51c07f2ad471bc5f424c59a8e8f8604bbaa62ee2b5175bce50b795d15d5cd53057b36a39d62ee524045aa651d79514a4a3e14b45c4cd472bc1565cc17c695e4166aea920b7b2aa9854d6f5f5393fccd)
(k 8 15 0x31a07910215b2ba5090a15d4e457420533534a0a1ebb9562ee8b82845704c8b115c2651f20c139142518b6162418574b30b30a16bcd1a261391342c8c894251b0e3228f9162722cc5097302055d2745cca511c634b991f20c930c194608998d146c3aa64586bc8faa660c8309d14a0a6b7660d871bc41926b1820c55b06093635531532ba9e8b989c9810b120c61c41916a9a8ab385284189c926508a68932c654d6756cff0b31131b2a591f0a5afea3827a89afe2ba2154715d2822ba5146753d1534e57f04f57d54d6f5dc17d44d7f0235dcc72ac574166ae9021674e45749d22c166534a0aba13a0b32755d10aa28b18cd8ab5dc0b1132c6aa6b3a72638c68a9a9a504d93fc7f0cd916147514d10b197359c59aba50420c5bca38a394559c71cbbaba508378632cd170c1850831aceb9817d2855d535335dc205472acaf))
(br 117
(k 6 9 0x418588a29392d49305c8c9574af15d1922926696614229470cb995e2ba4e4648cd2cd4d0c09912ba1ab294470c8ace459fe0fe356a4857469c7f5fc930cd21cb354c32427e6690e04990a2ccc92bd47)
(br 99
(br 139
(k 7 11 0x5ccb181422f89e8431392c48354c3ae4185b2e6b19fe23c28209d1ed77574b195e09115d2c637afe18954ca28b1a922a6285391530a9916a499a7f8575732c61415740d586e4e8f6bb9634ccaf2cc1372e614230ebc8deb1afe05986631a23b0e31a418a485754919d2f2a28aea82c3ac606f08ec3ab62ba163575415ccff1630418ae966a483fd5d505732bc93)
(br 127
(k 8 13 0x15d15d28c2d233628d7924c142bc9b26058d0116c4966ae82840f4e092622c574a361d814f42844185cc832c4272239ab294284a3051b0e19d3d55d19a0509467aa7259a8a38208b2cc498a361c2ccf51816ad4918305198d66c126c68ae946c3aa609361c24cab56c574166589da2ba25450859d392ccb55143362ac24d872d459c59b0205c946354b307496a2723a4b924c59caf5753d1530b3575495941874e42e63d8c398554ca51670b3abab995e4982f25c8fa284a30ae8b3a72c4850aca102142ad9675dcab0a9b0e0662924084f5740d9b5ebb98758c31ac3aa69c8116a987b15c4e457549274cd2cd4d1630498ab56cb1b4a2c6364156ad9f92eeb2a720a312658cb9889a9213a2e44595e748675731635245dcb99632bcb357541)
(k 6 8 0x574599410a2ab6b28505732662b623aaea263f8418a69ea28250a1e14d324534a0ae628c17d2854d4ccaf1bf1d731ab18166bb85dd392fa898fe1391395f5bf2c647c935fd53)))
(k 4 8 0x4799a05754b2de47cb50a294947ccd21d53)))))))
(br 196
(br 156
(br 139
(k 7 10 0x1670c717e33d6319d0c75cd590cf1ca31832d6f2ce29210e2fa50b3ab18a5860d4b32c5a4a99b2bbb5a18e2c60b397e7faa6142ac9b22ce564b18b1bdeb285bd635248f15917e2e46ccac9662b23e86193a2b2578ce9730ce8b9bd24a9995645fd53292638508cb13d31c588bf39581)
(br 169
(k 8 13 0x1775bc8f0bc97d3fc3fd670599febf98e08b0b55f4b30b32f2bf97733c604ac8518b514a5642958111cbf08f0ed366bc8bc8659dab383fd9d0cf5e419e6e8cb165196bcafe1feb38a6f98678b7867aee5987f817e599feb791606355d674d7afe0fa23c3b4ac8589fe59ade18618ec68c39b230e2cccb5dda91872ee1335242cccb5bd7d0bea666c4c3ace9e84cd9d14930a5ccb30ff0cb5f5790618cb1f4244518b52cc1662e4a313a2d5795fc33a5e475996bb8658e516ab390e18d56421c2d4cf5f44cc635793fc4ccb28b2aba282594c6831d59575c115d0ff2fa99b3a1ad266b787aabad78595132c6bcafe18633cbe831c9910f30cdb0a68364536354126619e5a94a0cb6bc5e54b3fd7717d0ce9fe33abeaf20bbb3abea66b388785594a186574eb9775f40c769cbb9320e623c639866d81632344c9b22d4bf08b1b92cac68a331cff61ca1)
(k 8 14 0x59c2ceb1b4e6d858d5d047972768b18b1ace618cf60c18331c3b59d59c12a5f822cbf3941562659f0991672c6528ae63b0e7f8574769b62666046049914a36c14a244f518114a5795663814a5795609d31c6c9fe6586c8b496743c579861863b4cf5dc58c2b6c68b1a9a6c8ad96316361cb7818ead9632957732c2c66d82957733d735041ea604229420fe5bc43cc7099ace579962ba1731ea5c863996769b61b61133d416676b026384e9963025f9fe0af60cc695d1da6785fc634d944c59c11a508bb9c32759d23c66c37eb3b0621e3469baeec0986ac85f476ade18e2fc5c9d70b921c2e4ed16f30c18e6193f17f2cec0b4e6d8605591813b42baac8ed33c2f259cb906393218e604c3284db60c17d44d870955742c4ed14b18756c4782ccc74fcb53fd65)))
(br 138
(k 8 12 0x74aba6786786795e0932bc33c6db361962bd835854b27e15730c30657865ab6366ab86c8cb0af23d770adb662bad08adafac0a2e19655c5bc659576545f4658d95dc5bc5bd873665f58154d3d1732c62bab38b99670c0aae67b3627e3661814dccf6fc5e4688c316333da916359d830c08b3ac65f8ab99ea986791f133294254c90cf32c47c294af345775342fa6396f15d0a55f4bf0725f10d9694574c28b392a64aae16f6bcb38d1b82172728bf967575814f431abc8ababaa593f07549530cbc95d53559)
(br 174
(k 8 14 0x1fe598a99412e41f450829250ade478af30ceb0504db2e4604b33dc0ff59d591631597854923a2963d40f49b91d124475691832a647458d49135ad0bb9633068b90f23c9f83fd530bfb7e59d5907fa9a1862feceab2a485f4952fe4fd1d604c70b797717755cc0aa60bf55c2ce5c899605590b31b1302508b78b796659cb9594a0836ca10cf1633fcb31830d13fcab524e50f516727e17289aca2ee172618cf3b42a6595952ee6494117d067a964fcc9474192c18be8ccb5a2fa47a2ea496a16630cc180bf284db55c7aaa61126a4ca9815945dcb78bf0c33ac1562cc9d0cf12a2fee484e8b326ece84a87f13ca131d5915950460cb285f8eb0b196561cbf98e7f85f8c18bf3ac27458ca131cdb08b94230655845c66cc19d25092a22e2bc2bc9517f2de55bbe2ae2cabf96f306ceab2a485f8524a131c13a748c1a923ada147491)
(br 114
(k 8 12 0x2fa5942fc6da9a16f0ceb0eb2868ab2beb320cb53412a7f8990995f4d16042c6196bba9a11a7344ab1a2c25a4794142638b11563288f92ac68665776154b0659da0b1b8e6c82f2a99668f8ca9635cd8d5bd4106d9b227e306b397e1562fccb06397219633d131690cf55c65aeea586c99f22616655c2cccb5dc15632cb917e26659ab2b78d89571532ca638cb0399422c42b2d79672e5170659320a12cc284a316f1531fccb0b315359cc72e4ed6053d)
(br 90
(k 6 9 0x4789e992618ff04f4b33247fade09e9262e42ca8e93d2cccf52c33c3643645cc6ca9649a822b62fc22e6492a614167254599925f56f02e4ff2ee6385dcb333d4b4f569)
(k 8 16 0xff181185564c30bba968b82bd4b1868e865833acf87fa7e23cc752c32d6f50456423c6495925430a9eaee0b1b064789902858358d4136c163505ad036c8d2fc8f45c133284bf3fc534598284ce8b30b3665490cf0d9aee598c19772bd3d45cbc85349308b12665845ccb2bc33c27431a2c94a63851858c592944e9b60ac942d791f254b905295933c2c6509b659a82a588b96503fdad27e12a4eb1aa08ab8c18a094a44d4930a6b422cb3ad235a33ab8b1a9e8163504b917e282524c336c524c94756f0ff0d39b617e7fb0e06d830b664aae2584c30db0bf3fc55cad8adb0654c1b54b0bf196398d18d784eb3a0e650b061776ccb36fc35e6749513a2e2f482fd5b2a6d9b521962fd6745c54c0732fca13fd330a9ade13a648bb8bf15e185b31673820b7916b0a92ac9869e80cf1f4c328430c990a4a2e292534c32751d604d9))))))
(br 217
(br 156
(k 8 13 0xac926306b18b1959059ab258caf5cc33e8b95b07691733d7315b0c343c30caf061b02186ac96333d834dc07f18ea0ae62ca18e6db069f82e6b193f0ff56d65018e559fead836c7facab1a822820e5594cf15b30c5cd175641612f2cd9736042ca498b28638fe16a6795619d7447aae6c6aa6bf82823f8d919a3dcb3016324cdb5cd410b9049a96126b19feb286d849a1e31a7faa66381b6a98fe43c2ca126a9860c6f58cc73fccb049a1e2c647986c382a61ec1dca531cdb0b191719e508578cf21ccb0ce8579d2165504999533741fc595411594cc43d53284c70ed33c5f44cca0b3a3065a45cd5b26654d790adaf22b6a0933284cb2ac18e55843a1e2b258cad91e074ab29995e0ce1d2284364564cd9424798e29a564af33cc30b529a1692d4335a1153635170cb3b452ca69530a994ab9839ea9ae63ca5343b54b5960f5e433cb085a4cf52c3fd536ac504f72cd77)
(br 138
(br 172
(k 6 8 0x17764455cb9824c59afea997745c19a32212abfafaa282fe599b22ee55caf4f415ebb8abb46a69860beb8219ab8a8a17733ebe98d52c60cab8728679422e57753579)
(br 166
(k 7 12 0x31a30c47d870c31b111f725872e42cc5dcc336416608f24ca130c284688c332571056cc734454c3447d7345f4d792a15e9e86393306392a2a672b0e35e3942543e9a2d497206392a99831c9530c54c47c9510a2bcd13241776c4950db08f23e61b0e0a9ae25f8af4ccd96040c3966728bb98e2ee579a22ee61ad205c8bf55c24cd3b0ea986053714b61d830c30ab1868f8cf09995630caf5dd79)
(k 8 13 0x6782d4cf0bea2e57a961572d547061d9959419d664d15dc58451d5b0c3ae6a983326e85c92a61acac0830d1715b15745d7d06c5cd5f42fa329022fa2d4669a217d5dd9954c0cd195c11e505099aceb32b2af22f21bf2fec3aca0b35fd4705e4cf0af5fdd50e911edfaee1655fd7d5a458415e618b53a42848e85099a6c851d7f5a429437e8e98d7942aec68cd6d5795c5450578bb9b24a8e5060cc32a6b1854cd909315ef48e55858105aa2e15b45d83061a2ebb85aa8eb48584b195e15e2940eb2d449116598c397f0bf56c67563284d95c53d)))
(br 102
(br 162
(k 8 12 0x2848f31c21ccb0cb2fc1796357f30e1b13b45aaee55832cff1b61163184583b5770d12fc5e51f2ad535cc3ac6d88fb8eb1861c3d84fca121cbf0a990e6585e46055356c5dd592ad3305f59b33c5fcc3aa615e23d770bf56c47c61cbfaa656c230bf99e0cf23ebf98754c2c25e4711b2bb8bbab62f8142a6af236c0a1355491572b6bcafaf298615e3fc45d7f11f61c5dc7f856ae20d1186bbab21dab280a024acaa485dd171daac8a3977067ab2768b29472d56171c5dc22ebb95358cb29492c233a5342d5616d4165665492b4410bf856b0eb2827ea3afe5dd61794b3)
(k 7 13 0x5e4595e114d72422e2b2a5b0a19d285653642bce08cfb3a58c2b660da330e6182a65585997e488a99162e268cc391e6882e654cabbaa6b4ad1572b6ceaf228e2a661863a2ec28ab9732b61a2b0afac0830d830d3ac6bc8618db1fec3854cb2b7a2cad38bc9aa1222d5610cfac6ceb0a33e44c345593022a645d575f5990a39aa17111760d636740cf30c6895a1171a24788b122ceb022e659460d6366430c68a9a122344458478a395ecc98d5851d))
(br 192
(k 8 14 0x5786f30c53445cbe87fa9a54d4931c18e999ee0a9932bc84c87d13a618618a9a9633a30651c994742fc54d87052ba21664eaf215315b60c7330d4d5240a12bcc30579869b859b0e14d061a9a675b12845997e0a522c610b330ea5a7a6c82a665a9a11f18e15361c8b535790658ab3aabc842b5230e458a9afa688658659da17e8ba7a7285f89d06593a758af0d11471a245cbf08f8bf54ccb3942e42bcc304cd4d254bf3642fe56c2ac65aee9988798707299e568879720e52b4244a52fc0c692632d793945fcc397731cab54c1b10e51f2a691d5e4990569ca23e489a218e3a4ed5cc13a558eb02f299ab2bb95e0952bcd930c610ce8c3af2a9815e658a998e22d790c70cf15636d1f2f2688678c73b573033caf5e45dcbc8ed5ccc3966a581a7534db1fe1da345775cc2fc6c82f24c97e7585589331d53054c931772acc715b18754cbf0bfaa60c72ad7732d3321545)
(br 165
(k 8 15 0x5982e6498b333c2accb2bc17d19b5e49305c58d58c5e5772cccf2d4156a986bd790bcb3e2f2c3ac605a86c553285873fd7324c2a6b185e4cf5dcb331c08f36cb302cc790b322d7927a17d5e54933c2c633c8732c5ccb08498bb966bc80b905c8d161d795ccff2c6498b350418759461d535f54931ce51530cb50423a0a131d4124c2a6638bc99e459721265a8b9850a820c630639af224caf1732ee0af5dd4118531a2eea6af20a08fe23cdb61cb336451c5cd770cf9772cc728162cf9262ee5998e8b8a49453441b231a4eaee2aea4876468aeea2af20ab0c1a8e55c9306caee5999e1664fcab8504ab5dcc72d569)
(br 66
(k 8 13 0x524b2a3a3943648eb1a159344564ed0cf8639426da8227e19e3fd61634534635530b19fe54d6561c2ac5cc15e68b22ac861d635857716118d1171a2ceab2bf867849b7e31a52468a1e0af344790ab0c630e4987cac61e5e105246895aca868b1a1915348e868b1a308797242e45a8bf36451c634ce9422a6df824c6c99e2bcf9665795145a4c386c8b55942ee565330bf196b182e4658a697eb19b215a33a2745e4ad634a6ad2a08a485c88b99d2fd630a093a15a2fca096ab4a3a0a3afe56c2ac21c55996bba6619d45c2825957f30e22c7a9fe17231c5f9b6b181bf5e4ab9265dccf0ed1a26d87694d3fd73515a5)
(k 7 9 0xf70cb1867593a17d2ee6196a0479863dc30c599d64e82acc30932fcb55a45cc284bf05f926a385cccb0b19422c64797e7f8598a097e6d88b8c1ab61ad5dcaf18708bac6c188f95b5dc8f30cd90b19661b223e568b1a9a5f8ac8bbad258ccb1830bf3fc32cdb524149504b297e33a2fccb4f4e5)))))))
(br 224
(br 49
(br 97
(k 7 10 0x17d045942ac8b788fa662de4181a4ad1a32850f21c1792b28fa8a2ae1816756f5241dc564a14e48f0a9ade0a10eeb791e7582cd5904e4cd0db2345243886156f4e49d2844e4b91532cc8f3642de8b8648574ab99e2b2b7b46bb85656f0b495d5356760caf)
(br 103
(k 8 15 0x59891085122bb81dab2ade2d2595470bc94a10f1f45cd41285770309395cc17352c932445cc5cc9321444c60d770871495e56f3022921ac5dd790f45cca490a1795bc2e68baee9c94656810a2857728c899620d11395fc34476adecd9c30a5aeeb99667285285cca0aee599b2045aba3b4a11621731395dca32b445c7694b04e57345d7703b5532e69c88ba92b79666683a40cd5e4472b455c238ab8a650b460a145c6885a4aea8e49b060b3116ae8bb8d950451417d5dd4d454d10ceb6e4dc5656f14955d175ccaf)
(k 7 12 0x21cbb857a8e16f3342824e56f0a13fc11ebb8ff60c5e41f4a103f9426c8f75ccb902f22857307d594e52e42264799a55876d6f047d9b5fc7fb8619b21c47d771feb99666d85c870c0fe5ca8ecd823cc954cb3059992579d61663645bccd1411660ad1667f9d60b30205a35bcab5dc044d7f284ab68d473947f08b9475fc68c5048bae6b78b78ff3ac09d1669c8bc95d5256f23e6690e0b7947285a30348ff5bd7311f28e1a27f86c8a145d832bccb)))
(br 63
(br 169
(k 8 12 0x1721465f8bf96613a3245fccf21c2e45982b2b990a1a24899ebb85fc2e4508b321c5bcff09c96621451c42aaebb99e2262de5757d2fcb50ff01658d4e4b919d23e19e89859d4b3624e5772cc1792345aa265f9b21bf61c1261392ada36fd7f1412726785e5453024e4514515810b514a2159d0b914a0b33523c89914ac6a72c39fe1392cc14b284b31566785cc231db34655afebb98e18143c324b303c89d2cc5bc15922c4e4b35bd7321c27456926658bb9870d3926bf98e09936c0992048514722c872fceb)
(br 185
(k 8 14 0x508a31a2ae98115d37ebf844cbfabad58504769652b289b9e0af1661b289ab2b78688ae8d124d570a098e44c758ac863a2617e758638599d61fb7e33c3dc11aac83e8b9594a09ca4385956f0cdab22cea6b3e28a534eb69cdb02c4b298eb398729205f574c38d8adea08b396516f504a4b360bea9663852cc7196b398729215d61c5756f505a73fc1422ccc71965042cc2d4272569ca0ad5e4d105097d52cb31eccf072996050902518b333c4e43d48a844d5d1da9cab22661a22cccf0998d120caf5340d15e45f0a52854131cab0cb18e2cc5754d27255c36463a966daee02c456af24dc7b14966c2d4cd9661592aecf926678a485f49d1ec3fc579266389c859c732cc234bf0bf39424cc736d17)
(k 8 13 0x14552cf966cbea8e0cf28ecdab21d61b645ca39425f55d30e10e69c7f91714b2baa3ace2ce2e2595870acace61dcb036ca4b56b7833d5b67c474365415fd470b298e15d2b26788e8674d9505475fc292b28879690bf1b6758d95656f0aca725347f8758cb51d6766c0d91565c9b61fe36c51cab32c36c2caad9566383955d0284ab31c11a5588513909c8f6519425aaca1422b4cb0b5364cf5dd1309e9412b60509ca55a8e3fccb07315e45cbf0af2e256c10e2bd5906c8767fade0811a20e93e4204a151caf14767d7f0abb3608e3d8c08a115e0f1adeb291e14d394cb2ad7733c1e4c094719214129a3e8f53221ea2823eafe5c9b62b22922d2365595bc4f4a49b62ca16a16adf9595bcff016abea9216a9eade06d9b2a0afea380f65199e31c33c4f42854732c5a8c72ad7744da306e4e51b956ccb18e07a82ad596057731cff0c745c30216f66ceb2fc2fe498284e52accb51d33)))
(br 231
(br 87
(k 8 12 0x564c355cb7850468ab22de598ab926b9833c564c35bc30d6745c2feb98282aeae235a605650d1302acade7f819eb7850afed185757f1a299a8e1fe2b21fe5659d2ac34420cc930c1ec324c36ac4cc1ec14b3347b2cccf034559196998f717905a9022f268a9667956b9aee04f5ad1413455d1ef1a2acaee0408bc9a2b9aee1795657f1590d10becf92614247ccb52c604a495d15d2e227aceab2b78498cb0ae9025083644999e7ca8e2ba18645d9d031cc35653d0bb986a694759d83)
(br 71
(k 8 12 0x19a5fb0e21e61c2b8ff3ac2e4364c71662ac1856754b15667aeea98758ff0b78ff3ad5368c0d9604a119a1812b2b88126679f243d6967c334364c89852e420c504a32ac36cc70768a6aca364a333d7716f2ce14624d531fe75b060b38cd2ccdb0b7b0654c15624d5b3fcbf059c6f2ee6d98e16960c3642ac598a318eb2aee1491665a8a4946b799e8985056f0df9d715d870564cf55c4e4a08ac99eb7b3618756c678acade8b833e47d8756c1b22d53d0ac97e9cace2b230e9c9415bd830acade6acad85656f19ea989e9410f51b2d586799f1dd835dcc3)
(br 95
(k 8 11 0x16f0991a2b98344618ae1855e42b261aae15944d6f33d9b1f70ae9423786c8eb5bcb382f29ca265bccf15915929ab3868ab661b060c710a3644cccd324214264599d614a264c736c69c139604cd30c604eb0cf44d5954c2cecf82d4931a2604c345c594b8866aba0a530212ca31161b65745e4d9089aca5a926c38ac82cd45049b7e504a4b0ea9ae60cd302cf81ccab126bf824d531532266056561d5b15d045af22cc3345aaca565390b505096ab29594f43945a99514a345415bcff)
(br 103
(k 8 13 0xb982858351c2e6272c19260b999aa99662e654ca4852ca1504a35fc1956b45294927a5185a9732cd6f023a535791d2b48b4843d6952c37ea58c0a1ead926c18ac860c9356c345575cd9f0c0831c498ac946dfabacd85a455b06a3852ca3a3a06ca96b485aabaa086395d16a16a0acaba5098e5582d5532cd395fc2d4292292b299a19a1a23b49113cb31490b54f4a35bd130b296a09c941574a131c19a0a0aba5098eacaa60ae9412846595608166cad8f614b1812856514b3642824f4e532d8305aa962ac55d0f54c142a691d0d11423a41a23a4ad5e5451790d11b23954b1131a22d55d5057328c28c272bcbee076acaa6b560f6a583643da96a983e54b0ed3348e852a72b9966bb86c8d092609caca5a9da09c8fa5082e250a7a6c8598508ad604cd564c3)
(k 8 13 0x15621e282378669562cc2eea988b89c9726d822ceb0aea921569c99a659fe3b84cc4cc4ccdfab636d735dc5742b64cd7718624d39292c1869d530bc9260508ae49afe1530ac926c1a72b398613a0a154ca306d959284519862a614232d410ac9810acb06b294215b60c999969c956bba1e19b24cb98518504a133e55b069f80bc99a336c0aa6a294d28261a3e30e1831415cd595dc594595734fc6045986fd812ba2d8a29495cc0cd30ad7906356505735dc16c4580b55748b11c9361d5319f1735dc4e4930a9b0e4585cd59049ae6b28b2a922baa0832d770a1595392ad5b3fcc7)))))
(br 245
(br 21
(k 8 14 0x598cf22e031d732ccff22e3d8504a49175cc31c0639161dc3f3fc45c2fcff21cb34cc32c17e32c8751c2d2a385aade67a26cd82b6c3865ace7f8c38c722e2fea3a6605656780dbf0bf1d629263b4e1068bae64981265c8498b791e568bf44c34e44cbf0ff0504c70d12fd9b16769e0324d7318d0679dabb852d6770c21c5fae6599b610e0cd0cd3acff05aa3e4387b8eb23cb30599b21da66852cb31265a99e1b633c23d771d61732443d82d4adace418c3916139302768d12fe1336050184361c933fcc754c08743d7f06391366c5f4ae95945c1068f82b58127287aa6b385653d2921b233d9b22e19e2825248f54d6f16f16f44c11f66c874cc1b63242b55943d535dcc3)
(br 35
(br 169
(k 7 13 0x4e4936fcab90f19e30e59c302edafe618167275392cc30e9c94a7f87f8b999ebb85986785598e2cd773dc5dc22cff17e28219ebb9661422746755909d324c336409cb0e5bcff2fc24cbb85fd5d0b32ca9c9fe638272b7a263fc2cd7733c3b4524c930cb5021cb309c966639fe1868785bcc318e4782b5810a144c1fec396f23c2d4a52fceb)
(k 8 12 0xc723e6ac604d5ade56c30e638cf1672de69ca3861aeed5830e5598e2fca385586059f2de61aeead830e9c94759c2b215d285914f4a4adecda2630e2ee13d5656f2aece8c09690aca7a5056f11755d9107a8d6a926055d2aebf82fc870bfa8e498c36ac30c18724ce597e7f817ec3b5a8bab699819d302bea921166341cac0afa9e81b2aca7a505915bc33e5bca10d916f2847d0578ff2842b2c0874ad2bea7a1dd1b2518c306ca8a2ae302eea9a505e50605dd5343653d28289b22bb87f9171575dd8709f941374504ad1d20bbaba6e8e96a43dc21ccf1f428e28eb4956998b7986bfb462822fc2fc89bae0932148f90e0bf24c8fb4e1451815641a23b5595bd9b33c47c1ee5791f2ac33e558658769423a4a303da9667c52da92cccf5dc52c66861da717c31cf50b50c72de50861cb7b4e2fa821a35fc2cad3b0ea49fe2825642b29c9412942ca5a4aea92d68d145d73))
(br 169
(k 8 13 0xbf10e5dcb310f05090ae38478cf5dca314d1453e4325710bb8b31776ed9d22aac8c385bcc366430e61b02a485f88f1da1463b46199e9c99a1862fc10e6589997e4086688f18d2fcb33ac2cc7f859859a2e30ccf04c96630c8f061c4c92630e4794228c5997e6c823d771d611e618a385091f126be84982cc9361cff2fc5cc30c4e4ff5fc52428cff5bc52c518ab5dccf2d412628cd783ae9c92612661a1e01422d97f019af24cff61c13943cc30c3b024f461d393fd67020cb313328cff5dcc7)
(k 8 14 0x24c4786189331c30dd70b7a2623e5bcc315c21eb78b7b4644c23e7684fd5d2dea0ae64386b5451b75641265aaae0b99136e455cb4b46acade67b361732de2e62faba1b23ac5ccc756c61cb38a4ade2822fea4ae61135bda35942bab28b797f504355cb1333461816dccf949282b9b7e11f59c32c28ccf15eb7b36ac82acd393f5cc5cd67534ff027ab7946d188fae62662cc15ed19733ac66ccb16f36cff09c89ca821da508a09d20505bf1ed4b2cd7308f137296598a344ccf0594c756c99827aaeade4cda307fa9a19e39433cf715eac8528d10cf23ac0847d8153433d3915d505b70ff0f72823023dd4d47c0a6d18a35fddb30eb9956bb89986d84799e13933c2723c94218e74ae60fa9994601ed4b33c29468adeb99332cc564574acace1b2ad9868b8658b30d91666d867cb386788711eb7a260b790621cb34cd9b16705face5fd3324d47))))
(br 35
(br 259
(br 193
(k 7 11 0x65851c9333c474ac8b38675595bd810dbab615eb38565815be0330c1566686196a0ae9569f8272564a15742f24e55d2d255afe63a260535714545bd39564302678c356c47cad82d4336a46c4a69f228287ad2cf828e5096a1a229a4095e1393347c8d12ac1b22bccf09c942142678d095e5598e0b389d2bcab0af33ccb0ad0cd17f31cab36c2a69e9410c716932476a9a19a31c568b789d28c344af564c35dc18663859cc31812bace8ed36ceb)
(br 169
(k 7 10 0xb782accf166bb8604cd8cf28444c5197e16f2ee479666c81395bd131fe166bb99e11e0beaded197744cc32d41262cc0935753944c33c12651a1e61afe0a12fab98ff02cd7333d7f0999ab30d0f5dcc7021cb318e7f8604c343c266568a1226294bf10f2ce5dc30d6f23ceb)
(br 209
(k 7 10 0x15b1131862267f8564c345c226be85953d292c0a8eb78578b7a2634e6d8b79fe0db67c7fa2eb980a321ddb1b6cd821ddb33e8b8999fe0b52ac28caf51d7f0678569961982b4cf1ec14728cad36c2fa18ec0ab63025bd651131cd5ccce8bfb02ae85bd7d1f2b495611f55c26eacade1376055b30d77)
(k 8 12 0x2825656f66c17733dcb0bf19f51c67cf1aeead86bc5f9fe17f2cc5fcbf51c36c61aeed58d59470575594e42bab2a8219e51c61c26bf96714905a8bf57476aca1da2fc61ab2b7b368985f9170c3156bb8a38a2afa302cf88bb1ad587157d2ae18615e3fcc70a397eb7af22fa27e3d4c0aba55d7f66d33031cc0a26df82ba51bb6bf83b559282b7843cab9ee1da564a0b3e1da758565b914131d130acb3ed39b61ee47c1b731d5b0d798e3dcaf23e55867cab0ad0b51ec7ecab26e156ad94619f046a596667aee33e5a45e5650579a26055917f52434e2f8c68c6ade50a827f85f86d8bf8ac96667aee17e292564cf67c57467c52981524ff45d73))))
(br 187
(k 8 13 0xfa2725084798116506d102b990a569466781a223ca3294c7050468b0667831cff3acaf0565650d12bc3b45fcb7aca2bda30a10d12bd7314116aa984e4335816dc5956f44ccf08998113914aa09421812264cca10899812825099ebf8c1819ee5a96898274a14ccff07b860468a96c19060d17fcaca665798e558d586384395e99857831d332827f8d59bf05585795adf8c2b5ea599eb9831cff0b51b267aa6598a089b9221468784dd6f21e438c18a0ade29a5051f23c2b26383e8b51da1dd6523e2b26c99e14d3240f960cd1b02345592bcc3)
(br 192
(k 7 12 0x9f957075ae617e3ac564b3986c1843c274d930c5fc1b6478bf365131730c32fc879d6a9b7e2fe15e1595bcc366c5bd8333c2fc18e2726694211e4e9868b88984cc3e58380caf0bf3ad4705bd591471a59b1831d31736fc45b0e1f324d7f16f3ac2fcd954c0b33b48b94230e3b4ad594ff)
(k 8 12 0x17d3fcb38ce9395bcbfaa62fea385fda309cbc6d789c9476dc2e6d7baec1857451d4d6bc9f87a9495fd1d017eabaa6b9854c2f94a4fd7f15e08f31cab8b38cf1a35fd1716710f61c1654e4b53b413a8a8d696abeaa66189f8879572fea99473ac09327263834457af2b9ace0b992615d54cb331c57afe0a524c594ab0aeaa65988f16504996a575532fd873fd451870a4b7e6c56f2fe2de5fd470a0a7e5fc2ce61cb7aa6df94716f33d830b30b2b625a97115b2ca30e45a8219d5bcc19870cdaba2957f524336a0831cb30b31b25aaa60b797f5048b94218359cb797f2d5654e4ff0a99ad1a2ae93f1b20b30810e25f96a27569475a90af1422e65a4b302bcff60d3f15722e54c5fda315e0c73b45bd413aca51672e61863fd7f282688d785754115d4e57f0a39535bc51d7f68c3321bf24c5fcab79c33db731d8344d59))))
(k 8 14 0x2fe45c050aa6a5afe2fa28250ae67f8b999f28e0b3a8a525733fcbf043d7f54c56c56c2d25aa8e898c09472bd8333c930cdae651c1267f98e28e24caf3ac0cd2b5130ad24c24c2eea983fd7324ca531c45c365a719d60c142cea262ba33a428d918e4997e6d85f8ff1330cf39454ceb21c1b231d5322c1165f88988b90e728eb0878fa0531c43389d2ae5091f31c931832bccb0bb9b628e5fcb3875adecd85dccf52c51dc30bf9fe9988f8bf22e099ab2524cd3fd7317f2de21c5fcc70c70b50cd6048747c5bc21cbba966788f54cb3043afe2a61595fc614bf82b44eb02cead2292614cf97f5c59b55c29a272a9a1e0c1a728791e22e60cbf1832bd670ac94227423c8996a0a121c478b33ac60caf5bc47c2e241b5e2b219a11e509b631d0f15d1595bd375dcc3))))))
(br 210
(br 49
(br 97
(k 7 11 0x518ae21d6f0d921e19a3656f33c2ca508c92b258c6785bcc3a926689b95e8b8b785093a0a113a8f8564d69854f56f051ab2679b205f1b6a299a2b247c1429e9415bc0b32557d06f5648f89e9415bd63068ab2192cda6657aee19d5bc3b8a68534a13651f0a499a6785357d14d3245bcb38b7a3e13927ac08d15dd592bd83)
(br 103
(k 8 12 0x5096616551c2f25289c9412857716f2c62eeb98524a505e56350476942519662922921e8504a12fe5dd3913d2926045dd391fc2f2a0824b1a282a690a569ca08b504214272a092622ca1014a5657758d412ccd90459421da2c68b966149514ad33451c2b47488b88b0aeaee238bb95714ca168c0ac92a6c8cd0d132c3448b88793771c45ca0b5251aeeb1822a68aee1a2cd88e9372921af1af52d774e5175cc234508ab0d1070d9d45c565412841ec2725091a215791d25184546ca6e51c9360caf)
(k 8 13 0xbf93351c08f28ea48d13341fe37851c7f1fe5087f96323c748a586f14114158d6f1febc972050579394b908991e6695616327470cb197339427ab7941099324d90b191e2c623eb990e669666d81ec595412e44cca09471925785056f0a4ade70d9b0b7ac67f82bd9b51cb33ac2cc6c8a499a2de1415bc394b309eade55aee2ee364ff06c96f66c0a12fe559cad1a8e3f8a387f0a0af22cd6f23e3ac51c292b9a2e2cccd21c27a5056f0d160c1415dd6f2e623ec19561715bd170a28abbb2604a10ab60d472bccb)))
(br 231
(br 163
(k 7 12 0x5c8b794b0e52ac598fe0f960c19ac195a1ca146669560ed44cb323cdb0c09453341492ace51fc106508ff133306378668812acaf32c1fe65824c7f0de5984995e758ae8ff0b797f0cd942bc95e2fe7fb460ce97966c334ab5dc27a505692babf8518db0528b51b23f85991e14a51b3629255ade8982d4ab16f3022ee5048ebaa23a6682d57715e7c9462ba195302b495d75423ab49813e49360ccf)
(br 139
(k 8 12 0xb7869d6309332cf90cf9a758c23c5face27ab79860af186b78a499d58d410db2b23025bcbf8638c33a65bd8758c1da2deac85646b541292b79fe5185bd5930da35940bc986ab83d43fcd8b4ebcac604997e61acea28474d916a1aa163614c0b3a66a92058d653fcb50b1b1a6ca82b88518c70a3296282b79b60cf564c398633604195e3d94632c61a66bb856c56d6916f0bf15eb3ab29e81b22bd675642bd4b4e4163284db19d565411810cb2bc31c678c39261b2334db58c24c578b498558d9f52583)
(br 127
(k 8 10 0x14527e27ab78b98ce97927ab7b3613f514d502bd9d574344b9868a66a2899a72bb89993f13f1732c2c391a0d918e2cd8735419a285af0d91331a2334af1332859d5dd4d09cb0e1922e42f25c9ca18e514cd57419aa29393b415d31c5f9d219a6c8b4a7a19e31cbf856cbf61c9fa725aaca0a11872755b0bf055ab66396a0bf56cd90bf8748a12f2b7946d183363657731c61cbf8c695d5bcbf4cc2e25096f0bc9d524c2fc65aded387585bca136d7758d41)
(br 187
(k 8 12 0x14129623cb9847b0616323cad28c3dc43cb3b061465298e14b2de3f86c91d16f44c8f2cc16329456a2632c1ec1423785046695a6dac62b266c2b4db5cc1b2a082bdaf4f58328c52c2ba5e4a10a61ca334db58c1b236d4b19a14d3251d1594e5732cccf0508cb3966787dd4b14b5bd9b16514131d5b0a099666d3311d1594e4594c0a9a1653b4675595058313923a0c95747691d0d7a9ae286895d564cf02954d7142d232d330cf574334d1564af5ccab03b55b4e416a5a55d4f432c60cb79b6a082bcc918321e33c57b8aa68c181563bb06282b791e1422f26c8cd33c1bcb78334d14cc4e4c08d160caf564c3)
(k 8 11 0xa696f2960639265f865579302678a58c38d95256f58c6447c88eae22ba61d4d0b1b5a44d655cc0d15cc7584f4a0ade618ae07685858130aac986ab8565130a494d67d575cc11513d68d5930c31a3655944d6f33d9b08e94131c4e4a6ace5bc29a769413ac1416fd6967c2fe6383946c90a282264c72fd6305f8af5641695756516f5653d0ed0ed5fcad8769595bd410c8b0e56c474b195959d4d30c3945a8af18658c67c4744759f56c524b29411aab1afe30227aac8282508deb189ea2630d6f33d83)))))
(br 63
(br 163
(k 7 12 0xbc9810578439d6cd8ab5fc2742ba9e82f2cdadea49ca17f2cc2cd6911d5e4d9024d6917f2f22ee5bde35942f2b7a926796a89822cbf1772ac6c8b50cb0cf196d78678ad96f2fc44c2ac6daeed791e09e9416c56f014c6f33c52ccb11322e2acbf6745c4be97f0c095636d776bca119d14b594264e2a920cf2d42d2a09b28e8678bf17233a2b44cbcaa2af251b4619b2825f85fc930bf977394ab32d33)
(br 139
(k 7 12 0xa0ac62725689c96a2820c9674b52142c65f9b21d20da1ac29942578594a129233e2e6cd95e11d58cd92cc0b352d9f137296d385fd651592348eae64999e23a1cb5e5412fe33ec38a0b4e4cc5f4b2ae60ff5cc07b575335dc2743c94b09319f1ed3958cb331c2c65bc4757928c296524730a0adeb196608d58cbf16331c27a2c6a0972282284bf394db)
(br 127
(k 7 10 0x16f09e93959c1b29eade2e646b3619d574266c08d15142b699a72bb8b38d38c29876fc8d0d91691b2a28769334e57753419631d87061d392e55d0eb0b931ced13d28a5bc0c23c93d17730e9c98e5aaca0b298e68cad818e32c9369d6361c35a65933065b4eb1ade18e56cd183d8509b6b19335dd41)
(k 8 12 0x1daa083a4af55c474f783b565068a924f46cab289ade04998144dbf2fe1d2ab8564b2a92b7ae61733ac29ab396f44c2e67584f56f2ce898272b3a261fb7e1b24f45bd9f33c3ac2644f45caca534a09ca4383ad670345495bc09c9dacdab25359f14d3ad730bf1655fc4f45e5495bc2deb2887a9ac3ac6d39b614d0e9282b781b2a0adeb197328c638282b7ac65ccb30a51961392827281ec851391da5096a0b51633447b2bca316f2962fa6041ca2bc7b4dc36d4b58c1b236d4b0ed2ba9cae65999e13d5bcad8b50504a133cc715918e66d330ad9961421415bcaf0a123c56ccb33c27ab7a261ca31d3368c36c33d7d27222a19e9cab20db5151d1af1331a25791f535732ad77))))
(br 245
(br 21
(k 8 13 0xb319e45c58c3ac18eb99667f8396b199e8b8f630e18731d330bf18e525731330d9292b9b4e2c659cc3b9617e0ff34e41ae619e61d6345c2fe99a8e4985849f9495cc525130b397eac8bb96f504266598899fe24d470419668b816ab7a2667b3604997219a568bf44c1b244cbf03459b34f01926b988b8b39c311f5cccd17723e3864793a599b62de18e44c33d6f66c126565670b19372bd6f45c5bcd582ba9e9415bda30a0ade0af19aac8ed33d6305a8cd21d335dcc3)
(br 7
(br 163
(k 5 8 0xd19962cc2fc364b336c33e17d6756f2ce8985dcb34cd9b1671674cc93)
(k 8 14 0x23c24cc711375c3dc8f8524a091eb7889bae1a2226478504a131dbf15c5bc4286199a438a29810768508e928d7355c1a2a485a8ed4f4a0ade67b3614b2c61dab99660a0a965cc1a23a5736fcd18f634627ab7b36518578669ee1b72de8983455b5cccf056d132668789995e6395635627a282b78b7a26d186791f5ccdb5dc5bc515731672decd81332ac5699a26657a8a19e9caee0d915ea49aa1ca334ae81b2a4b0e3226145cd876fc8d09335418e3d8db06799a394ab5dd4d0cd1d61726384e4b957418752caea7a08a20458dad27ea296ab2852824d652d45dc126568ab56cb784c824d652d5a912461c31d3317c0b36147b0ad96361cbf9262decd8ea2b65bcb1942a09fe18e16628ccf028aa58f215e4688f33c1da2c642868902679463d8b785c5495cc31c59a66cd82ee67b460cd0285774e4a49466788e9495bd7336c5bc524c90b78af5855930d17))
(br 163
(k 5 8 0x2ce24dab0cf56c0aeadeceaee59d9b02eec0b3a3aebfb369982accb0b797e1965dcab44da3)
(k 8 14 0x56431d131d6b9844d672ae1da17e69c43a1eb98bf89e868a925056f33d9b0f723e2822748788f96f1812828790e2de47c8f05049eb5e66c5049eade346344a0a3eac95e61816a4e4ed1635042b2b7963226d78e928c52c1ed630ed5ccb30a6afa272768518cd1632bd5930ccf16f2660c099e89ab60c74cc0679caaca7a5056f68c37e5797f23eb9956bb8b797316f2e6cd8b797328a6a85985595e15e9e9395dc34419f27eb98b9b0edf91a1666a85ccb30ad97331cab5dd4d0c715a19a598334b315eae85fd691694f424c56cbf19e9c96ab2861cbba2617f2ee638c397f2de5fa6658d413fc2cc18e334b33fc186508a30acae658cb333c58c284658639667f8ad96315b16324c372fc5ccb199ed68334871b61631ec282498b33fcc70ad9fe126b197e1632cc4999e5286788e949282ce83d44996a334b32ce688b396f18758c1635dccf0c35bda323d17))))
(br 35
(br 259
(br 193
(k 8 12 0x4fc36459c2d4ab5a53d18550433e19e2ba61adea486c9493029e82b2a4b02302282429b228244d5d78c5bcae9aace8a58b2a7a19f2c6b48d952433ea48498d9504d51792824cafe16a1493346c9460b196a498a08879865185dd5d2acc70c0a921b22d4aea7a504bf69c52431c47cc35a41a24ccaea92668998b48b48cd6b458cadb02619b21734cc6042bd693451553431c59cbf11313315e32d772ac2fd17057ace2eecf90f2fe618499631634dc2ca18ed3ac6bf8ac84a88f74421e3e4a32057733d39)
(br 163
(k 6 8 0x8f067ca35fc66d6f33c2decd95b2fc5fcbc8bfb569980965f85595ecf832cab0cf36d770bf4cc08b336b797e0cb5bcab44da3)
(k 8 13 0x16714519eb183e55911f5345fccaacab9889957141346bf831cbf11f21c5249c96529a87ae611368c3028997f5cc2cccf876857857b46ac9860b55f432476aca1463655944d6f33d9b16f2e62de2e646b362de2e6a29aa30a2346aa9a19d2feb98b7b462ce5fcb7b361da2d4b197369d650b1ade3462c6d399b5fd413fc13928420468c20573214ad1ec2bccb0f18f60f63eecda260d7a964e47b5ccb30af0af32c18e3d8b7b36599fe0334cf1ee5195a1da364669ab1ee599b613d5bcad9331b7099b5e47d4d06d8c933d1d5cc33ead8a0ade18e99b465584ccada8a2ba9e867a722b61da678398d915919257a3ea6847c6cab236d4130d770b198e186b78b98a519618e599fe0c95bc8f16f04dd7728da302fa9c91d52ca4b3e19f0c7565391fe598cf926b98b7867cb3126a58bf8474a4bc6cf878db70d918e36da72cc18ed3926b9ac6678b99670bf98667d572fd17)))
(br 163
(k 6 8 0x126126598bf6ac302ce9790bf1d6bfa660ab5fcbb83fcbf4cc36c196b795689b4605f96a8983565bd9d28c2acdb5dc126578bf3ad83)
(k 8 13 0x28c5cceb16730dbf0b9afe1663021a36055930d6f33c61c2ce49b5609e9412ad6f68c156b797f30e35e5fc9f8b2b0ea2ae61415bc3545c54161dcb033aacade998a4ae6cd9fe063a7e8996316723e2c6bf98617e3ac33aac89e889a9ab3986df8df830d636bc44c186dbac6bf8898a49412b261ade6789c89fb3637ea68ac9aa1da2d5653fd830a115e1393d4cd9660b995a3d8c09731733565bd9d0af3a5830dbac636eb999b2cccf033ca32b43647f9666d8284504af0a115ed18d7ae62cc5bd1333c6d85085091321456c284b9b062e61d2b299ebf89984cca1114a09fe28209ea96c190613d565332bcc72ac80cb18ada721695753d068d811a2a28c18cf2de9e887a72ac8678679b20cf5646495e47d4d11f087a26345591b6a0986bb8bf8b395719e28a60467afe1925656f30c5bc60d7f58c60c6acb32de1731d2518b996667aee17e32c5fc2358724c3342feb996331cb33fd17)))
(k 8 14 0x1410b55bd1303b5132cd770bf99f2b60de354d3ac649b061260c195e4998e18e5dc2fc57ace1f4599968b85bc999d62cc14518eb9966fd8998b30eb12dcb1332262e62e6a285a8e55bc59d392cd9b16726635eb1831cb52b20d945d495cc933fc0b79667f85999ecd9830cf17e1672fd330af60c9351c3344781dab988d1f2594a09832e42827289d2b49304a8eb1b2428c72fc50411e8b8ed33426e4793a599b60508af5646d967159282b7b362de4dc266b397e8b8478af0b515eb789e857a9ab3b062de47c181564950d91ea478a0906d785a9392828782deac9b218e7a83796f2bd375dcc3))))))
(br 103
(br 97
(k 7 10 0x9e96314d60c56c2ba6059b306d09260a13344f4a285fc934e4b53b42725bc1f58122c2de4596608a91e4a9461562cc2cc9117222a4e426e1f5812aeae942638cd98315d21e352379835dcaf05fc2315317d450578a16753933559)
(br 137
(k 7 12 0xbc9491da149272508244a12fc3440fa488378ed28ca12cd5d09509523c5f9b229a524066565284ab4e5411652f222a5c8688951662e44e4a0942bf81595345cd39159504ab06f2cca15dd5d31c284524b31da6685e5652922ca3640ad675850bf5e54915d2f22baa4942518ae82c64a8c19af5cd411792c2192b9aa62ba3543fd795957f0bcad25754724c51ca482ba9e9fe2ba5fcb7a8e3b5652ccb5)
(br 177
(k 8 17 0xcd2b43f91e06caa64581bd830a65799618d302d38c2aa61915bd8314d11632263445a822d42d4ed0c1b021622d4d88ad6547d1770bbb02525e32ae47b5e07b69c27a5c4b98f6bb8524a5adea9845caf10f08c22e5f90f71d8314515d302a48504d92b20c1abaa4b5a1da45d8108c1811fd0f1774dc6b445d812fdc71650a4b5aae88ab0a6343b5816a4a10b797716f60c60e0308c5dda923c2b45a8face88a85754531ce902b5171d91a223d77514605490ceafe29250422c204a10ddad1571535bcbb98323c11e7f8768ff0a15dc7b06695a6d8a0b07018460e9524a08fa6a57928c282bf8295cb3762f25f99f45c6346bc87b2aa9852d1706f10f0dc2e4791a217443ca58530a5915284878de6aafec19a724c19a5945c59f45c5fd5305c4acb22126c0a6e2ca564292b994b36c52d535bda71812e615d6046f0d4aba0af52cb9bf61375748e85a8d94e56f67474808266a8a11e1fe684a14e5795dcb3)
(br 187
(k 8 14 0xbcaae76c59afe0b30e92e2504a35e59905a9460b5364364cb2cd8552c55d0f05985657928ccb2ac2ac52c52d1d068a2aa685a54b2de33a3455d5045bc15d604a16bc604b4a969e946c18504a10ae8d12bc10abc9ca33428abcaa655852d4106d8a55047682c48515e68a9a23a1a23b54d3241592855d4dc32428460cc29531ad4d6bc192ae9d210a45416a3b54b19aec9ad14523a56476b0214b504ad076a8a504cb0b4a820f2a28a59d52348785a9f268af25186fd9d17933e16a3459d52c3b4cd0c94743b5392cd73)
(k 8 13 0xb985a4c08ae9814f58351c1732d4930a9973334b305a8c08a2941574bf54c2d45688112aa59460c0942bc8b30931466c85999a278518aeae616623849ab663afe06caf21b22945e5815242d53d28c16a11d9b1492fcb9966b782d25aa962726055b0ed05360c66c47d8317c7fae628e3fcad82ad8118156c24c478ff0bea5b0614d55d7328c59b3e19b51c604b88e90ae819a56af2e2a8ebf82043186895666c475bda30688cd5741a24289560417974d472fea58648c09423a56f15933e15d3444a8a58be3e54724d830bc85759d5fc5355702baf7916345595bd9b0474c95fc292504a35bd835ccaf)))))
(br 97
(k 8 15 0x56c9985955d2821269cb060a11ad0bf96754d8124d451592ee16959ce3b0605097915d7f0d3aa660d6724d3943c10636ccf8abab2a683342fecdb02a9a8a5051f08b1665bc24c5c4b7939159604a116f159605671832e26b41b6a988fb06c0a9a4a828a3988b9165084a946468598cb1420d9324244db6b42b2a984ab06c09d60bf97908b45d451a218338e48b02ac99a2d4bf09c9415bc126c386059b2ce13917e49b0e141106768db37eb78aea9824d3927a0932c656d87049a72b389c9415bc5710f2b60b54f4564364bf4e5671592725056f1bd830b8942302b389c8a32345a8cd0c91061469b8b519ab7a2e13960c2b6c1b3e01dd9d565390a116a19d284d94f4a0adebb91e09badeac89c841ace4981716045655d4f41bd4d59c5656f60c10f2ce1a2b7b060cd34533564534604b79334f4c95dcaf)
(br 109
(br 95
(k 7 10 0xb2983284214214ad07329437a82050aca142a0ac68b823ab194216f08b98358d871bd410a690a2cc993642845284881bc430fe20c85264eb0a102c650b0637a820a158d1703fa2610a2ce559061792fe7f82854158c93264c7)
(k 8 13 0x1722ac27a504b9156b78282379720a30a336475972334ff1dc2c67289e89eac65345345048e8fabc83e8a595d534504852847494616f2842ee5946f2e47b84f4a69392e4759da2c68b8489a25982849d1720da10a4e4a104e5413b45055d05e5415ccb2a9a5c9ca558fe02b9a26683b54d10a3a42baa991d2823021d5156bc5148e850965505792e42a6bb8768931771feb29ca324344cd2ac2ca7687a9462ce58ca98f523e4e89c9b209e9326c9923442b26c8689175248f99a5991e23e2e62ee32d0f18147c990a090a04eb0687a725081fd130c1aee1836050f23e4191e14d2a63d91d15d5045cc9e9451635942e658da91eca09322ba2ca505392849315d21e4fc5748a85e3dc302142aeac6499461461462b83b48b9262f2518f61772c614249a72a094a037a82bf837450b0615d60d414fc5059f1fe2e63dc54ca694160d772acc7))
(br 127
(br 95
(k 8 13 0x4e4514a698134e8f872c282595d369c9315d27a534594a699ac18266558c18c7181364935342ac1162d5ad0df96aae98124d6556c5242d2558bca92a685595d5057309999a16a5088f09eb064cca306694656c4b05958d4e4c083658177c4e4c08634a13645a8e618d4e48d0b9166394594b55749354d8705958358c0cd1ccab1630b196a7497924d5b09996614960c5c46ca66518308d916a77c1b22d5392342cc728b55749354d7f181132574b282a95d179166c68614b5594aca720d95c4c08272575ad2d5650e5302aca7a1652d44a8e50b8ba21cabcb2a0f612ae58bc94954d630bc9ca528d15056f)
(k 8 13 0x18d03d8d62ac5fcb9926a2856456441ae613f284a30a99731e42a6cd868ae6ac8ce9ab524b3514cd0ab1d25e45e42d5690a9b0e458cd2cc2ee126bf9662ee578cd8b4b0eb2a7a352049b7e4e8b1aca748748429565945dcaf675411733061bf50459b0e1656b468afea4aba0ad926c38610af049849b0ea9966ae85dcacae61461265cd7f19561d535141ec58822efc8f561d53525810bf8284358476344ccc185c87a942b18dec39260a15e42ca4cc2849361d5b1834fcab02cac3aa630eb19262fe15917930ea99eabba6659a723065ccc088b139187604931653023245243199a598266bb98e324af3ac51422cbba7236408b5e44e4b33ac28e56d79045af2575490ab4e4cd1dc3344584088b28418cb31452828f95e15d24c27227452926c38c1aee1e72fe498a4a3e15d5245653960d6309c85cd772c483037b0e5cc930932ad5b31ccb))
(k 8 16 0x10f5fcc71d617e2fe3aec3830eeb97e65ac63ac570b3ac647c324ac97ed382bceb04cc6f296bf996a385fccb0bfab25f832c5faded38282bf98e16f2fda744c282302504a4afe10257996a382baa28ac8acafe9c85bd795044e4a08c1ae614160d332bccb159336042ab27aaa62baa081532b22959d2ce7a92a3064cc2ba6055954ca1041b062b2999969c84cd4502e660d13575594e419676831a89a7226eaeab2a0afe1ee0d15358302959d0ee28251969565332bcc75dcab1832ca2cecf80c61bd832845995e0335831663d6302c88d09715749361ccf8604bf0508bace85f85745d28579050af21423a4334aeaf25f9462cd7f58c0febfaee33e55c5744cc20c4dc6b28c7b5dcaf31d17))))))))))))))))

theorem result : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
    [(129, false), (130, true), (131, true), (141, true), (181, false), (175, false), (189, false), (197, false), (75, false), (77, false), (79, false), (201, false), (199, false)]
  have hm : (mask true l, mask false l) = (0x20200d00000000000000000000000000000000, 0x2a020208000005c0012000000000000a8000000000000000000) := by unfold l; decide +kernel
  refine close_prescribed (l := l) ?_ (not_goal ha) (hm.symm ▸ closed0)
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [h132, h146, h128, h150, h149, h148, h147]
  · exact hq p hp

end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 :=
  OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1.result
