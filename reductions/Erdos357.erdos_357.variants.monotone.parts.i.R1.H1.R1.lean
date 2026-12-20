import OMAReductions.R_Erdos357_erdos_357_variants_monotone_parts_i_R1

/-!
# Localizing the strictly increasing consecutive-sum problem

Choose an endpoint maximizing a linear reward for rank minus its value.
All backward offsets at this endpoint are bounded linearly in their rank.
Taking a short consecutive run therefore gives an arbitrarily narrow
multiplicative interval. The open input is a resonance of two separated
blocks of the offsets. This refines the fixed-ratio shell suggestion
in the problem desk notes and uses the parent reduction by @LordMike. Equal sums in the original values force a strictly
longer earlier block, with a quantitative upper bound on its excess length.
-/
-- Credit: @ihor-sokoliuk

open Finset Filter Asymptotics

namespace OMA.R_Erdos357_erdos_357_variants_monotone_parts_i_R1_H1_R1

/-- For each slope one can choose the thickness parameter R. The offsets
start at zero and satisfy the linear bound at every index. -/
def H1 : Prop := ∀ M : ℕ, 1 ≤ M → ∃ R B : ℕ, M ≤ R ∧
  ∀ b l : ℕ, B ≤ b → M * (R+1) * l < b → b ≤ M * (R+1) * (l+1) →
  ∀ d : Fin (l+1) → ℤ, StrictMono d → d 0 = 0 →
  (∀ j, d j ≤ (M : ℤ) * j.val) →
  ∃ u v w z : Fin (l+1), u ≤ v ∧ v < w ∧ w ≤ z ∧
    (∑ j ∈ Icc w z, d j) - (∑ j ∈ Icc u v, d j) =
    (((Icc w z).card : ℤ) - (Icc u v).card) * b

/-- The terminal run can be taken for any chosen thickness parameter.
The embedding reverses a consecutive interval of indices. -/
def H2 : Prop := ∀ n k A R : ℕ, 1 ≤ A → n < A * k →
  ∀ a : Fin k → ℤ, Set.range a ⊆ Set.Icc 1 (n : ℤ) → StrictMono a →
  ∃ (b l : ℕ) (e : Fin (l+1) ↪ Fin k), n < 2 * A * b ∧
    2 * A * (R+1) * l < b ∧ b ≤ 2 * A * (R+1) * (l+1) ∧
    (∀ j, (e j).val + j.val = (e 0).val) ∧ a (e 0) = b ∧
    (∀ j, (b : ℤ) - a (e j) ≤ ((2 * A : ℕ) : ℤ) * j.val)

/-- A consecutive reverse embedding takes every interval to an interval. -/
theorem reverse_image {k l : ℕ} (e : Fin (l+1) ↪ Fin k)
    (he : ∀ j, (e j).val + j.val = (e 0).val) (u v : Fin (l+1)) :
    (Icc u v).map e = Icc (e v) (e u) := by
  ext i
  simp only [Finset.mem_map, mem_Icc]
  have hu := he u
  have hv := he v
  constructor
  · rintro ⟨j, ⟨huj, hjv⟩, rfl⟩
    have hj := he j
    omega
  · rintro ⟨hvi, hiu⟩
    let j : Fin (l+1) := ⟨(e 0).val - i.val, by omega⟩
    have hj := he j
    have hjv : j.val = (e 0).val - i.val := rfl
    exact ⟨j, by omega, Fin.ext (by omega)⟩

/-- In a shell R b < (R+1) a ≤ (R+1) b, two separated equal sums
have unequal lengths. The shorter length exceeds R times the difference. -/
theorem length_window {k : ℕ} {a : Fin k → ℤ} (ha : StrictAnti a)
    {R b : ℤ} (hb : 0 < b)
    (hl : ∀ i, R * b < (R+1) * a i) (hu : ∀ i, a i ≤ b) (hr : 0 ≤ R)
    {u v w z : Fin k} (huv : u ≤ v) (hvw : v < w) (hwz : w ≤ z)
    (hs : ∑ i ∈ Icc u v, a i = ∑ i ∈ Icc w z, a i) :
    ((Icc u v).card : ℤ) < (Icc w z).card ∧
    R * ((Icc w z).card : ℤ) < (R + 1) * (Icc u v).card := by
  let I := Icc u v
  let J := Icc w z
  have hi : I.Nonempty := ⟨v, mem_Icc.mpr ⟨huv, le_rfl⟩⟩
  have hj : J.Nonempty := ⟨w, mem_Icc.mpr ⟨le_rfl, hwz⟩⟩
  have hwpos : 0 < a w := by
    have h := hl w
    by_contra! h'
    exact (mul_nonpos_of_nonneg_of_nonpos (by omega : (0:ℤ) ≤ R+1) h').not_gt
      ((mul_nonneg hr hb.le).trans_lt h)
  have hleft : (I.card : ℤ) * a w < ∑ i ∈ I, a i := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_lt_sum_of_nonempty hi fun i h => ha ((mem_Icc.mp h).2.trans_lt hvw)
  have hright : (∑ i ∈ J, a i) ≤ (J.card : ℤ) * a w := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun i h => ha.antitone (mem_Icc.mp h).1
  have hmass : (J.card : ℤ) * (R*b) < (R+1) * ∑ i ∈ J, a i := by
    rw [← nsmul_eq_mul, ← sum_const, mul_sum]
    exact sum_lt_sum_of_nonempty hj fun i _ => hl i
  have hcap : (∑ i ∈ I, a i) ≤ (I.card : ℤ) * b := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun i _ => hu i
  change (∑ i ∈ I, a i) = (∑ i ∈ J, a i) at hs
  constructor
  · exact (mul_lt_mul_iff_left₀ hwpos).mp (hleft.trans_le (hs.le.trans hright))
  · apply (mul_lt_mul_iff_left₀ hb).mp
    calc
      _ = (J.card : ℤ) * (R*b) := by ring
      _ < (R+1) * ∑ i ∈ J, a i := hmass
      _ ≤ (R+1) * ((I.card : ℤ) * b) :=
        mul_le_mul_of_nonneg_left (hs.ge.trans hcap) (by omega)
      _ = _ := by ring


/-- An offset resonance rules out each fixed positive density. -/
theorem density_bound (h1 : H1) (h2 : H2) (A : ℕ) (hA : 1 ≤ A) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ k : ℕ, ∀ a : Fin k → ℤ,
      Set.range a ⊆ Set.Icc 1 (n : ℤ) → StrictMono a → Erdos357.HasDistinctSums a →
      A * k ≤ n := by
  obtain ⟨R, B, hR, hopen⟩ := h1 (2*A) (by omega)
  refine ⟨2*A*B, ?_⟩
  intro n hn k a hr ha hd
  by_contra! hden
  obtain ⟨b, l, e, hscale, hlo, hup, he, he0, hstep⟩ := h2 n k A R hA hden a hr ha
  have hBb : B ≤ b := by
    by_contra! hh
    exact hscale.not_ge ((Nat.mul_le_mul_left (2*A) hh.le).trans hn)
  let y (i : Fin (l+1)) := a (e i)
  let d (i : Fin (l+1)) := (b : ℤ) - y i
  have hy : StrictAnti y := by
    intro i j hij
    apply ha
    have hi := he i
    have hj := he j
    omega
  have hdmono : StrictMono d := by
    intro i j hij
    exact sub_lt_sub_left (hy hij) _
  have hd0 : d 0 = 0 := by simp [d, y, he0]
  obtain ⟨u, v, w, z, huv, hvw, hwz, hres⟩ := hopen b l hBb hlo hup d hdmono hd0 hstep
  have hsum : ∑ i ∈ Icc u v, y i = ∑ i ∈ Icc w z, y i := by
    simp only [d, sum_sub_distrib, sum_const, nsmul_eq_mul] at hres
    linear_combination hres
  have hb : 0 < (b : ℤ) := by exact_mod_cast (show 0 < b by omega)
  have hhigh (j) : y j ≤ (b : ℤ) := (hy.antitone (Fin.zero_le j)).trans he0.le
  have hlow (j : Fin (l+1)) : (R : ℤ) * b < ((R : ℤ)+1) * y j := by
    have hsmall : (R+1)*(2*A*j.val) < b := by
      rw [show (R+1)*(2*A*j.val) = 2*A*(R+1)*j.val by ring]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (show j.val ≤ l by omega)) hlo
    have hcast : ((R : ℤ)+1) * (((2*A : ℕ) : ℤ) * j.val) < (b : ℤ) := by
      exact_mod_cast hsmall
    have hh := mul_le_mul_of_nonneg_left (hstep j) (show 0 ≤ ((R : ℤ)+1) by omega)
    unfold y
    linarith only [hcast, hh]
  have hlen := length_window hy hb hlow hhigh (by omega) huv hvw hwz hsum
  have conn (s t : Fin (l+1)) : (↑((Icc s t).map e) : Set (Fin k)).OrdConnected := by
    rw [reverse_image e he, Finset.coe_Icc]
    exact Set.ordConnected_Icc
  have hequal : (Icc u v).map e = (Icc w z).map e := by
    apply hd (conn u v) (conn w z)
    change (∑ i ∈ (Icc u v).map e, a i) = ∑ i ∈ (Icc w z).map e, a i
    rw [Finset.sum_map, Finset.sum_map]
    exact hsum
  have hcard := congrArg Finset.card hequal
  rw [card_map, card_map] at hcard
  exact hlen.1.ne (by rw [hcard])

theorem main : H1 → H2 → OMA.R_Erdos357_erdos_357_variants_monotone_parts_i_R1.H1 := by
  intro h1 h2
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  obtain ⟨A, hA⟩ := exists_nat_gt (1 / ε)
  have ha1 : 1 ≤ A := by
    have hApos : 0 < (A : ℝ) := lt_trans (by positivity) hA
    exact_mod_cast hApos
  obtain ⟨N, hN⟩ := density_bound h1 h2 A ha1
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have hf : Erdos357.f n ≤ n / A := by
    unfold Erdos357.f
    apply csSup_le'
    rintro k ⟨a, hr, ha, hd⟩
    rw [Nat.le_div_iff_mul_le ha1, Nat.mul_comm]
    exact hN n hn k a hr ha hd
  have hfn : Erdos357.f n * A ≤ n := (Nat.le_div_iff_mul_le ha1).mp hf
  have hreal : (Erdos357.f n : ℝ) * A ≤ n := by exact_mod_cast hfn
  have hεA := (div_lt_iff₀ hε).mp hA
  change ‖(Erdos357.f n : ℝ)‖ ≤ ε * ‖(n : ℝ)‖
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  calc
    _ = (Erdos357.f n : ℝ) * 1 := by ring
    _ ≤ (Erdos357.f n : ℝ) * (A * ε) :=
      mul_le_mul_of_nonneg_left hεA.le (Nat.cast_nonneg _)
    _ = ε * ((Erdos357.f n : ℝ) * A) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hreal hε.le

end OMA.R_Erdos357_erdos_357_variants_monotone_parts_i_R1_H1_R1


