import OMAReductions.R_oeis_a354420_R2

-- Step oeis-a354420.R2.H1: hypothesis H1 of reduction oeis-a354420.R2
-- Credit: @benfavre

namespace OeisA354420R2H1

open OMA.S_oeis_a354420

private def nextVal (a b B : ℕ) : ℕ :=
  a * (1 + b * 2 ^ (a + b + B + 1))

private lemma nextVal_props {a b B : ℕ} (ha : 1 < a) (hb : 1 < b)
    (hg : Nat.gcd a b = 1) (hand : a &&& b = 0) :
    let c := nextVal a b B
    B < c ∧ b < c ∧ 1 < c ∧
      1 < Nat.gcd c a ∧ c &&& a ≠ 0 ∧ Nat.gcd c b = 1 ∧ c &&& b = 0 := by
  dsimp only [nextVal]
  set r := a + b + B + 1
  set c := a * (1 + b * 2 ^ r)
  have h2r : r < 2 ^ r := Nat.lt_two_pow_self
  have ha_lt : a < 2 ^ r := by omega
  have hb_lt : b < 2 ^ r := by omega
  have hB_lt : B < 2 ^ r := by omega
  have hc_gt : 2 ^ r < c := by
    have h1 : 1 * (1 + 1 * 2 ^ r) ≤ a * (1 + b * 2 ^ r) :=
      Nat.mul_le_mul (by omega) (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) 1)
    dsimp only [c]
    omega
  have hc_eq1 : c = a + 2 ^ r * (a * b) := by dsimp only [c]; ring
  have hc_mod : c % 2 ^ r = a := by
    rw [hc_eq1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha_lt]
  have hca_eq : c &&& a = a := by
    calc
      c &&& a = (c &&& a) % 2 ^ r := (Nat.mod_eq_of_lt (Nat.and_le_right.trans_lt ha_lt)).symm
      _ = c % 2 ^ r &&& a % 2 ^ r := Nat.and_mod_two_pow
      _ = a &&& a := by rw [hc_mod, Nat.mod_eq_of_lt ha_lt]
      _ = a := Nat.and_self a
  have hcb_eq : c &&& b = 0 := by
    calc
      c &&& b = (c &&& b) % 2 ^ r := (Nat.mod_eq_of_lt (Nat.and_le_right.trans_lt hb_lt)).symm
      _ = c % 2 ^ r &&& b % 2 ^ r := Nat.and_mod_two_pow
      _ = a &&& b := by rw [hc_mod, Nat.mod_eq_of_lt hb_lt]
      _ = 0 := hand
  have hgcd_a : 1 < Nat.gcd c a := by
    have hdvd : a ∣ c := ⟨1 + b * 2 ^ r, rfl⟩
    rw [Nat.gcd_eq_right hdvd]
    exact ha
  have hgcd_b : Nat.gcd c b = 1 := by
    have hc_eq2 : c = a + b * (a * 2 ^ r) := by dsimp only [c]; ring
    have hmodb : c % b = a % b := by rw [hc_eq2, Nat.add_mul_mod_self_left]
    rw [Nat.gcd_comm, Nat.gcd_rec, hmodb, ← Nat.gcd_rec, Nat.gcd_comm, hg]
  refine ⟨by omega, by omega, by omega, hgcd_a, ?_, hgcd_b, hcb_eq⟩
  rw [hca_eq]
  omega

private def tailSeq (a₀ b₀ M₀ : ℕ) : ℕ → ℕ × ℕ
  | 0 => (a₀, b₀)
  | t + 1 =>
    let p := tailSeq a₀ b₀ M₀ t
    (p.2, nextVal p.1 p.2 (max M₀ p.2))

private lemma tailSeq_inv {a₀ b₀ M₀ : ℕ} (ha₀ : 1 < a₀) (hb₀ : 1 < b₀)
    (hg₀ : Nat.gcd a₀ b₀ = 1) (hand₀ : a₀ &&& b₀ = 0) :
    ∀ t : ℕ,
      1 < (tailSeq a₀ b₀ M₀ t).1 ∧
      1 < (tailSeq a₀ b₀ M₀ t).2 ∧
      Nat.gcd (tailSeq a₀ b₀ M₀ t).1 (tailSeq a₀ b₀ M₀ t).2 = 1 ∧
      (tailSeq a₀ b₀ M₀ t).1 &&& (tailSeq a₀ b₀ M₀ t).2 = 0 := by
  intro t
  induction t with
  | zero => exact ⟨ha₀, hb₀, hg₀, hand₀⟩
  | succ t ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have hp := nextVal_props (B := max M₀ (tailSeq a₀ b₀ M₀ t).2) h1 h2 h3 h4
    refine ⟨h2, hp.2.2.1, ?_, ?_⟩
    · rw [Nat.gcd_comm]; exact hp.2.2.2.2.2.1
    · rw [Nat.and_comm]; exact hp.2.2.2.2.2.2

private lemma tailSeq_step {a₀ b₀ M₀ : ℕ} (ha₀ : 1 < a₀) (hb₀ : 1 < b₀)
    (hg₀ : Nat.gcd a₀ b₀ = 1) (hand₀ : a₀ &&& b₀ = 0) (t : ℕ) :
    let p := tailSeq a₀ b₀ M₀ t
    let c := (tailSeq a₀ b₀ M₀ (t + 1)).2
    M₀ < c ∧ p.2 < c ∧ 1 < c ∧
      1 < Nat.gcd c p.1 ∧ c &&& p.1 ≠ 0 ∧ Nat.gcd c p.2 = 1 ∧ c &&& p.2 = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := tailSeq_inv (M₀ := M₀) ha₀ hb₀ hg₀ hand₀ t
  have hp := nextVal_props (B := max M₀ (tailSeq a₀ b₀ M₀ t).2) h1 h2 h3 h4
  refine ⟨lt_of_le_of_lt (le_max_left _ _) hp.1, hp.2.1, hp.2.2.1,
    hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2⟩

end OeisA354420R2H1

theorem OMA.solution : OMA.R_oeis_a354420_R2.H1 := by
  intro s hs i m hi hm hfresh hgcd1 hand1 hgcd2 hand2
  have hs_i1_gt1 : 1 < s (i + 1) := by
    have hstep := hs.2.2 (i + 3) (by omega)
    have hsub : i + 3 - 2 = i + 1 := by omega
    rw [hsub] at hstep
    have hle : Nat.gcd (s (i + 3)) (s (i + 1)) ≤ s (i + 1) :=
      Nat.gcd_le_right _ (hs.1 (i + 1))
    omega
  have hgcd_sym : Nat.gcd (s (i + 1)) m = 1 := by rw [Nat.gcd_comm]; exact hgcd2
  have hand_sym : s (i + 1) &&& m = 0 := by rw [Nat.and_comm]; exact hand2
  let M₀ : ℕ := (Finset.range (i + 2)).sup s + m
  let ts : ℕ → ℕ × ℕ := OeisA354420R2H1.tailSeq (s (i + 1)) m M₀
  let u : ℕ → ℕ := fun n =>
    if n < i + 2 then s n
    else if n = i + 2 then m
    else (ts (n - (i + 2))).2
  have hu_lt : ∀ j, j < i + 2 → u j = s j := fun j hj => by
    dsimp only [u]; rw [if_pos hj]
  have hu_eq : u (i + 2) = m := by
    dsimp only [u]; rw [if_neg (by omega), if_pos rfl]
  have hu_tail : ∀ t : ℕ, u (i + 2 + t) = (ts t).2 := by
    intro t
    cases t with
    | zero => simpa [ts, OeisA354420R2H1.tailSeq] using hu_eq
    | succ t =>
      dsimp only [u]
      rw [if_neg (by omega), if_neg (by omega), show i + 2 + (t + 1) - (i + 2) = t + 1 by omega]
  have hu_prev : ∀ t : ℕ, u (i + 1 + t) = (ts t).1 := by
    intro t
    cases t with
    | zero => simpa [ts, OeisA354420R2H1.tailSeq] using hu_lt (i + 1) (by omega)
    | succ t =>
      have hfst : (ts (t + 1)).1 = (ts t).2 := rfl
      rw [hfst, show i + 1 + (t + 1) = i + 2 + t by omega]
      exact hu_tail t
  have hstep := OeisA354420R2H1.tailSeq_step (M₀ := M₀) hs_i1_gt1 hm hgcd_sym hand_sym
  have hmono : StrictMono (fun t : ℕ => (ts (t + 1)).2) :=
    strictMono_nat_of_lt_succ fun t => (hstep (t + 1)).2.1
  have hu_prefix_le : ∀ j, j ≤ i + 2 → u j ≤ M₀ := by
    intro j hj
    by_cases hlt : j < i + 2
    · rw [hu_lt j hlt]
      have hle : s j ≤ (Finset.range (i + 2)).sup s :=
        Finset.le_sup (f := s) (Finset.mem_range.mpr hlt)
      dsimp only [M₀]
      omega
    · have hj_eq : j = i + 2 := by omega
      rw [hj_eq, hu_eq]
      dsimp only [M₀]
      omega
  have hu_tail_gt : ∀ n, i + 3 ≤ n → M₀ < u n := by
    intro n hn
    have hEq : n = i + 2 + (n - (i + 3) + 1) := by omega
    rw [hEq, hu_tail]
    exact (hstep (n - (i + 3))).1
  refine ⟨u, ⟨?_, ?_, ?_⟩, hu_lt, hu_eq⟩
  · intro n
    by_cases h1 : n < i + 2
    · rw [hu_lt n h1]; exact hs.1 n
    · by_cases h2 : n = i + 2
      · rw [h2, hu_eq]; omega
      · have := hu_tail_gt n (by omega); omega
  · intro a b hab
    by_cases ha : a ≤ i + 2
    · by_cases hb : b ≤ i + 2
      · by_cases ha' : a < i + 2
        · by_cases hb' : b < i + 2
          · rw [hu_lt a ha', hu_lt b hb'] at hab
            exact hs.2.1 hab
          · have hbe : b = i + 2 := by omega
            rw [hu_lt a ha', hbe, hu_eq] at hab
            exact absurd hab (hfresh a ha')
        · have hae : a = i + 2 := by omega
          by_cases hb' : b < i + 2
          · rw [hae, hu_eq, hu_lt b hb'] at hab
            exact absurd hab.symm (hfresh b hb')
          · omega
      · have hle := hu_prefix_le a ha
        have hgt := hu_tail_gt b (by omega)
        omega
    · by_cases hb : b ≤ i + 2
      · have hle := hu_prefix_le b hb
        have hgt := hu_tail_gt a (by omega)
        omega
      · have ha' : a = i + 2 + (a - (i + 3) + 1) := by omega
        have hb' : b = i + 2 + (b - (i + 3) + 1) := by omega
        rw [ha', hb', hu_tail, hu_tail] at hab
        have hteq : a - (i + 3) = b - (i + 3) := hmono.injective hab
        omega
  · intro n hn
    by_cases h1 : n < i + 2
    · rw [hu_lt n h1, hu_lt (n - 2) (by omega), hu_lt (n - 1) (by omega)]
      exact hs.2.2 n hn
    · by_cases h2 : n = i + 2
      · subst h2
        rw [hu_eq, show i + 2 - 2 = i by omega, show i + 2 - 1 = i + 1 by omega,
          hu_lt i (by omega), hu_lt (i + 1) (by omega)]
        exact ⟨hgcd1, hand1, hgcd2, hand2⟩
      · set t := n - (i + 3)
        have hn0 : n = i + 2 + (t + 1) := by omega
        have hn1 : n - 1 = i + 2 + t := by omega
        have hn2 : n - 2 = i + 1 + t := by omega
        rw [hn1, hn2, hn0, hu_tail, hu_tail, hu_prev]
        have hs' := hstep t
        exact ⟨hs'.2.2.2.1, hs'.2.2.2.2.1, hs'.2.2.2.2.2.1, hs'.2.2.2.2.2.2⟩
