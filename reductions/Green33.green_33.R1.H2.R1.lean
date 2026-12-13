import OMAReductions.R_Green33_green_33_R1
import Mathlib

/-!
A sparse exceptional set of sums can be repaired at square-root cost if it
has bounded doubling and lies in a progression of comparable volume.
The two inputs concern almost bases and the structure of small-doubling
sets separately. The repair is independent of the rank of the progression.
-/

namespace OMA.R_Green33_green_33_R1_H2_R1

open Finset
open scoped Pointwise

/-- Number of parameter tuples, counting repeated values separately. -/
private def volume {G : Type} : List (ℕ × G) → ℕ
  | [] => 1
  | (n, _) :: ds => n * volume ds

/-- Sums of multiples with each coefficient in the corresponding range. -/
private def box {G : Type} [AddCommMonoid G] [DecidableEq G] :
    List (ℕ × G) → Finset G
  | [] => {0}
  | (n, d) :: ds => (range n).image (fun i => i • d) + box ds

/-- Almost bases with a uniform doubling bound on their missing sums.
The density of the missing sums and the relative error in size may both
be made arbitrarily small. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ L : ℕ, 0 < L → ∀ Q : ℕ, ∃ q : ℕ+, Q ≤ (q : ℕ) ∧
    ∃ A : Finset (ZMod q),
      let D := univ \ (A + A)
      L * A.card ^ 2 ≤ 2 * L * (q : ℕ) + q ∧
      2 * L * (q : ℕ) ≤ L * A.card ^ 2 + q ∧
      L * D.card ≤ (q : ℕ) ∧ (D + D).card ≤ K * D.card

/-- A progression containment theorem for cyclic groups. Only a volume
bound is required. The progression need not be proper. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ C : ℕ, 0 < C ∧ ∀ (q : ℕ+) (D : Finset (ZMod q)),
    D.Nonempty → (D + D).card ≤ K * D.card →
    ∃ (a : ZMod q) (ds : List (ℕ × ZMod q)),
      D ⊆ {a} + box ds ∧ volume ds ≤ C * D.card

variable {G : Type} [AddCommMonoid G] [DecidableEq G]

private lemma box_card (ds : List (ℕ × G)) : (box ds).card ≤ volume ds := by
  induction ds with
  | nil => simp [box, volume]
  | cons nd ds ih =>
    obtain ⟨n, d⟩ := nd
    rw [box, volume]
    exact card_add_le.trans (Nat.mul_le_mul (card_image_le.trans (card_range n).le) ih)

/-- Cut the list of coordinates at a prescribed capacity. In the one
coordinate that straddles the cut, use a quotient and a remainder. -/
lemma split_box (ds : List (ℕ × G)) (t : ℕ) (ht : 0 < t) (hv : t ≤ volume ds) :
    ∃ B C : Finset G, box ds ⊆ B + C ∧ B.card ≤ t ∧ t * C.card ≤ 3 * volume ds := by
  induction ds with
  | nil =>
    refine ⟨{0}, {0}, ?_, ?_, ?_⟩ <;> simp [volume, box] at * <;> omega
  | cons nd ds ih =>
    obtain ⟨n, d⟩ := nd
    rw [volume] at hv ⊢
    rw [box]
    by_cases h : t ≤ volume ds
    · obtain ⟨B, C, hsub, hb, hc⟩ := ih h
      let E := (range n).image (fun i => i • d)
      refine ⟨B, E + C, ?_, hb, ?_⟩
      · rw [add_left_comm B E C]
        exact add_subset_add (Finset.Subset.refl _) hsub
      · calc
          t * (E + C).card ≤ t * (n * C.card) :=
            Nat.mul_le_mul_left _ (card_add_le.trans
              (Nat.mul_le_mul_right _ (card_image_le.trans (card_range n).le)))
          _ = n * (t * C.card) := by ring
          _ ≤ n * (3 * volume ds) := Nat.mul_le_mul_left n hc
          _ = _ := by ring
    have hw : 0 < volume ds := by
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz, mul_zero] at hv
      omega
    let m := t / volume ds
    have hm : 0 < m := Nat.div_pos (by omega) hw
    let B := (range m).image (fun i => i • d) + box ds
    let C := (range (n / m + 1)).image (fun j => (m * j) • d)
    refine ⟨B, C, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
      have hi' : i < n := mem_range.mp hi
      refine mem_add.mpr ⟨(i % m) • d + b, mem_add.mpr
        ⟨_, mem_image.mpr ⟨i % m, mem_range.mpr (Nat.mod_lt _ hm), rfl⟩, b, hb, rfl⟩,
        (m * (i / m)) • d, mem_image.mpr ⟨i / m,
          mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hi'.le)), rfl⟩, ?_⟩
      rw [add_right_comm, ← add_smul, Nat.mod_add_div]
    · exact card_add_le.trans ((Nat.mul_le_mul (card_image_le.trans (card_range m).le)
        (box_card ds)).trans (Nat.div_mul_le_self t (volume ds)))
    · have ht' : t ≤ 2 * m * volume ds := by
        have hdiv := Nat.lt_mul_div_succ t hw
        change t < volume ds * (m + 1) at hdiv
        nlinarith [Nat.mul_le_mul_left (volume ds) (show m + 1 ≤ 2 * m by omega)]
      calc
        t * C.card ≤ t * (n / m + 1) :=
          Nat.mul_le_mul_left _ (card_image_le.trans (card_range _).le)
        _ = t * (n / m) + t := by ring
        _ ≤ 2 * m * volume ds * (n / m) + n * volume ds :=
          Nat.add_le_add (Nat.mul_le_mul_right _ ht') hv
        _ = 2 * (m * (n / m)) * volume ds + n * volume ds := by ring
        _ ≤ 2 * n * volume ds + n * volume ds := by
          gcongr
          exact Nat.mul_div_le n m
        _ = _ := by ring

/-- The translate can be absorbed into one summand. -/
private lemma repair (D : Finset G) (a : G) (ds : List (ℕ × G))
    (hn : D.Nonempty) (hs : D ⊆ {a} + box ds) :
    ∃ R : Finset G, D ⊆ R + R ∧ R.card ^ 2 ≤ 169 * volume ds := by
  have hv : 0 < volume ds := by
    have h := (card_pos.mpr hn).trans_le
      ((card_le_card hs).trans card_add_le)
    rw [card_singleton, one_mul] at h
    exact h.trans_le (box_card ds)
  let t := (volume ds).sqrt
  have ht : 0 < t := Nat.le_sqrt'.mpr (by simpa using (show 1 ≤ volume ds from hv))
  have ht2 : t ^ 2 ≤ volume ds := Nat.sqrt_le' _
  have htop : volume ds < (t + 1) ^ 2 := Nat.lt_succ_sqrt' _
  obtain ⟨B, C, hbc, hb, hc⟩ := split_box ds t ht (by nlinarith)
  have hc' : C.card ≤ 12 * t := by
    apply Nat.le_of_mul_le_mul_left _ ht
    nlinarith [Nat.pow_le_pow_left (show t + 1 ≤ 2 * t by omega) 2]
  refine ⟨({a} + B) ∪ C, hs.trans ?_, ?_⟩
  · have h := add_subset_add (Finset.Subset.refl ({a} : Finset G)) hbc
    rw [← add_assoc] at h
    exact h.trans (add_subset_add subset_union_left subset_union_right)
  · have hb' : ({a} + B).card ≤ t := by
      apply card_add_le.trans
      simpa using hb
    have hsize : (({a} + B) ∪ C).card ≤ 13 * t := (card_union_le _ _).trans (by omega)
    exact (Nat.pow_le_pow_left hsize 2).trans (by nlinarith)

private lemma scale_error {u v x y e : ℕ} (huv : u ≤ v) (h : v * x ≤ v * y + e) :
    u * x ≤ u * y + e := by
  have aux := Nat.mul_le_mul_right (x - y) huv
  rw [Nat.mul_sub, Nat.mul_sub] at aux
  omega

/-- The extra terms in the square of the final cardinality fit in the
remaining error once the repair has size at most √q / (8k). -/
private lemma budget (k q L a b r : ℕ) (hk : 0 < k) (hL : 8 * k ≤ L)
    (hlo : 2 * L * q ≤ L * a ^ 2 + q) (hhi : L * a ^ 2 ≤ 2 * L * q + q)
    (hr : (8 * k * r) ^ 2 ≤ q) (hab : a ≤ b) (hbr : b ≤ a + r) :
    (k : ℤ) * |(b : ℤ) ^ 2 - 2 * (q : ℤ)| ≤ (q : ℤ) := by
  have hpos : 0 < L := by omega
  rw [mul_assoc 2 L, mul_left_comm 2 L] at hlo hhi
  have lower := scale_error hL hlo
  have upper := scale_error hL hhi
  have ha : a ^ 2 ≤ 3 * q := by
    apply Nat.le_of_mul_le_mul_left _ hpos
    nlinarith [Nat.mul_le_mul_right q hpos]
  have hcross : 16 * k * r * a ≤ 4 * q := by
    have hsq : 2 * (8 * k * r) * a ≤ (8 * k * r)^2 + a^2 := by
      exact two_mul_le_add_sq _ _
    nlinarith
  have hr' : 8 * k * r ^ 2 ≤ q := by
    nlinarith [Nat.mul_le_mul_right (r^2) (show 8*k ≤ (8*k)^2 by nlinarith)]
  have bup : k * b ^ 2 ≤ k * (2 * q) + q := by
    nlinarith only [upper, hcross, hr', Nat.mul_le_mul_left k (Nat.pow_le_pow_left hbr 2),
      Nat.zero_le q]
  have blo : k * (2 * q) ≤ k * b ^ 2 + q := by
    nlinarith only [lower, Nat.mul_le_mul_left k (Nat.pow_le_pow_left hab 2), Nat.zero_le q]
  rw [← abs_of_nonneg (Int.natCast_nonneg k), ← abs_mul, abs_le]
  constructor
  · have h : (k : ℤ) * (2 * q) ≤ k * (b : ℤ) ^ 2 + q := by exact_mod_cast blo
    linarith
  · have h : (k : ℤ) * (b : ℤ) ^ 2 ≤ k * (2 * q) + q := by exact_mod_cast bup
    linarith

theorem main : H1 → H2 → OMA.R_Green33_green_33_R1.H2 := by
  rintro ⟨K, almost⟩ structure_bound k hk Q
  obtain ⟨C, hC, contain⟩ := structure_bound K
  let L := (8 * k) ^ 2 * 169 * C
  have hL : 8 * k ≤ L := by
    calc
      8 * k ≤ (8 * k) ^ 2 := by nlinarith
      _ ≤ (8 * k) ^ 2 * 169 := Nat.le_mul_of_pos_right _ (by decide)
      _ ≤ L := Nat.le_mul_of_pos_right _ hC
  obtain ⟨q, hq, A, hA⟩ := almost L (by omega) Q
  let D := univ \ (A + A)
  change L * A.card ^ 2 ≤ 2 * L * (q : ℕ) + q ∧
      2 * L * (q : ℕ) ≤ L * A.card ^ 2 + q ∧
      L * D.card ≤ (q : ℕ) ∧ (D + D).card ≤ K * D.card at hA
  obtain ⟨hhi, hlo, hsmall, hd⟩ := hA
  have patch : ∃ R : Finset (ZMod q), D ⊆ R + R ∧ R.card ^ 2 ≤ 169 * (C * D.card) := by
    by_cases hn : D.Nonempty
    · obtain ⟨a, ds, hsub, hv⟩ := contain q D hn hd
      obtain ⟨R, hR, hr⟩ := repair D a ds hn hsub
      exact ⟨R, hR, hr.trans (Nat.mul_le_mul_left _ hv)⟩
    · rw [not_nonempty_iff_eq_empty.mp hn]
      exact ⟨∅, empty_subset _, by simp⟩
  obtain ⟨R, hR, hr⟩ := patch
  have hcost : (8 * k * R.card) ^ 2 ≤ (q : ℕ) := by
    calc
      _ = (8 * k) ^ 2 * R.card ^ 2 := mul_pow _ _ _
      _ ≤ (8 * k) ^ 2 * (169 * (C * D.card)) := Nat.mul_le_mul_left _ hr
      _ = L * D.card := by dsimp [L]; ring
      _ ≤ _ := hsmall
  refine ⟨q, hq, A ∪ R, ?_, budget k q L A.card _ R.card hk hL hlo hhi hcost
    (card_le_card subset_union_left) (card_union_le A R)⟩
  apply eq_univ_of_forall
  intro x
  by_cases hx : x ∈ A + A
  · exact add_subset_add subset_union_left subset_union_left hx
  · exact add_subset_add subset_union_right subset_union_right
      (hR (mem_sdiff.mpr ⟨mem_univ x, hx⟩))

end OMA.R_Green33_green_33_R1_H2_R1
