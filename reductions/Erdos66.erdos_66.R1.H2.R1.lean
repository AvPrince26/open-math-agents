import OMAReductions.R_Erdos66_erdos_66_R1

namespace OMA.R_Erdos66_erdos_66_R1_H2_R1

open AdditiveCombinatorics Finset Filter
open scoped Topology

/-- Fine grid initialization. Round down on a mesh of size 4^(-k)
with 2^k at least the number of coordinates. -/
def H1 : Prop := ∀ (p : ℕ → ℝ), (∀ i, 0 ≤ p i ∧ p i ≤ 1) →
  ∀ N : ℕ, ∃ (k : ℕ) (x : ℕ → ℝ),
    (∀ i, ∃ m : ℕ, m ≤ 4^k ∧ x i = (m : ℝ) / 4^k) ∧
    ∀ n ≤ N, let d := fun i ↦ x i - p i
             |∑ i ∈ range (n + 1), d i| ≤ (1/2 : ℝ)^k ∧
             |sumConv d d n| ≤ (1/2 : ℝ)^k

/-- One base-four digit elimination. The correction u moves each coordinate
by at most one coarse mesh width. Only the increment in quadratic error
needs to be controlled, on inputs satisfying the current scale bounds. -/
def H2 : Prop := ∃ a : ℝ, 0 < a ∧
  let p := fun i : ℕ ↦ a * Real.sqrt ((1 + Real.log ((i : ℝ) + 1)) / ((i : ℝ) + 1))
  (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧
  ∃ b : ℕ → ℝ, (∀ n, 1 ≤ b n) ∧ Tendsto (fun n : ℕ ↦ b n / Real.log n) atTop (𝓝 0) ∧
  ∀ (N k : ℕ) (x : ℕ → ℝ),
    let d := fun i ↦ x i - p i
    let r := (1/2 : ℝ)^(k+1)
    (∀ i, ∃ m : ℕ, m ≤ 4^(k+1) ∧ x i = (m : ℝ) / 4^(k+1)) →
    (∀ n ≤ N, |∑ i ∈ range (n+1), d i| ≤ r ∧ |sumConv d d n| ≤ r * b n) →
    ∃ u : ℕ → ℝ, (∀ i, |u i| ≤ 1 / (4 : ℝ)^k ∧
      ∃ m : ℕ, m ≤ 4^k ∧ x i + u i = (m : ℝ) / 4^k) ∧
      ∀ n ≤ N, |∑ i ∈ range (n+1), u i| ≤ r ∧
        |2 * sumConv u d n + sumConv u u n| ≤ r * b n

theorem initialization : H1 := by
  intro p hp N
  let k := N + 1
  let M := (4 : ℝ)^k
  have hM : 0 < M := by unfold M; positivity
  let m := fun i ↦ ⌊p i * M⌋₊
  let x := fun i ↦ (m i : ℝ) / M
  let d := fun i ↦ x i - p i
  have lo (i : ℕ) : (m i : ℝ) ≤ p i * M :=
    Nat.floor_le (mul_nonneg (hp i).1 hM.le)
  refine ⟨k, x, fun i ↦ ⟨m i, ?_, rfl⟩, fun n hn ↦ ?_⟩
  · have h : (m i : ℝ) ≤ (4 : ℝ)^k :=
      (lo i).trans (mul_le_of_le_one_left hM.le (hp i).2)
    exact_mod_cast h
  have hd (i : ℕ) : |d i| ≤ 1 / M := by
    have hx : x i ≤ p i := (div_le_iff₀ hM).mpr (lo i)
    rw [abs_of_nonpos (show d i ≤ 0 from sub_nonpos.mpr hx)]
    change -(↑(m i) / M - p i) ≤ 1 / M
    have h : p i * M < (m i : ℝ) + 1 := Nat.lt_floor_add_one _
    field_simp
    linarith
  have bound (g : ℕ → ℝ) (hg : ∀ i, |g i| ≤ 1 / M) :
      |∑ i ∈ range (n+1), g i| ≤ (1/2 : ℝ)^k := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (fun i _ ↦ hg i)).trans
    rw [sum_const, card_range, nsmul_eq_mul]
    have h : ((n+1 : ℕ) : ℝ) ≤ (2 : ℝ)^k := by
      exact_mod_cast (show n+1 ≤ 2^k from le_trans (Nat.succ_le_succ hn)
        (Nat.lt_two_pow_self (n := k)).le)
    apply (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 1 / M)).trans
    unfold M
    rw [one_div, ← inv_pow, ← mul_pow]
    norm_num
  refine ⟨bound d hd, ?_⟩
  rw [sumConv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply bound
  intro i
  change |d i * d (n-i)| ≤ 1 / M
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) ((hd _).trans
    (div_le_one_of_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4)) hM.le))).trans (hd i)

theorem main : H1 → H2 → OMA.R_Erdos66_erdos_66_R1.H2 := by
  intro seed step
  obtain ⟨a, ha, hp, b, hb, hlim, move⟩ := step
  let p := fun i : ℕ ↦ a * Real.sqrt ((1 + Real.log ((i : ℝ) + 1)) / ((i : ℝ) + 1))
  refine ⟨a, ha, 1, zero_le_one, fun n ↦ b n / Real.log n, hlim, fun N ↦ ?_⟩
  let P := fun (k : ℕ) (x : ℕ → ℝ) ↦
    (∀ i, ∃ m : ℕ, m ≤ 4^k ∧ x i = (m : ℝ) / 4^k) ∧
    ∀ n ≤ N, let d := fun i ↦ x i - p i
             |∑ i ∈ range (n+1), d i| ≤ (1/2 : ℝ)^k ∧
             |sumConv d d n| ≤ (1/2 : ℝ)^k * b n
  have descend (k : ℕ) : (∃ x, P k x) → ∃ x, P 0 x := by
    induction k with
    | zero => exact id
    | succ k ih =>
      rintro ⟨x, hx, h⟩
      obtain ⟨u, hu, he⟩ := move N k x hx h
      apply ih
      refine ⟨fun i ↦ x i + u i, fun i ↦ (hu i).2, fun n hn ↦ ?_⟩
      let d := fun i ↦ x i - p i
      have eq : (fun i ↦ x i + u i - p i) = fun i ↦ d i + u i := by
        funext i
        dsimp [d]
        ring
      have hu' : (fun i ↦ d i + u i - d i) = u := by funext i; ring
      have hr : (1/2 : ℝ)^(k+1) + (1/2 : ℝ)^(k+1) = (1/2 : ℝ)^k := by
        rw [pow_succ]
        ring
      dsimp only
      rw [eq, sum_add_distrib, R_Erdos66_erdos_66_R1.conv_expand _ d, hu', add_assoc]
      constructor
      · exact (abs_add_le _ _).trans ((add_le_add (h n hn).1 (he n hn).1).trans hr.le)
      · apply (abs_add_le _ _).trans
        exact (add_le_add (h n hn).2 (he n hn).2).trans (by rw [← add_mul, hr])
  obtain ⟨k, x, hx, h⟩ := seed p hp N
  obtain ⟨y, hy, hy'⟩ := descend k ⟨x, hx, fun n hn ↦ ⟨(h n hn).1,
    (h n hn).2.trans (le_mul_of_one_le_right (by positivity) (hb n))⟩⟩
  let S := (range (N+1)).filter fun i ↦ y i = 1
  refine ⟨S, filter_subset _ _, fun n hn ↦ ?_⟩
  let f := fun i ↦ (if i ∈ S then (1 : ℝ) else 0) - p i
  have hf (i : ℕ) (hi : i ≤ n) : f i = y i - p i := by
    obtain ⟨m, hm, hm'⟩ := hy i
    simp only [pow_zero, div_one] at hm hm'
    have hi' : i < N+1 := by omega
    interval_cases m <;> simp [f, S, hm', show i ≤ N from hi.trans hn]
  have hs : (∑ i ∈ range (n+1), f i) = ∑ i ∈ range (n+1), (y i - p i) :=
    sum_congr rfl fun i hi ↦ hf i (Nat.le_of_lt_succ (mem_range.mp hi))
  have hc : sumConv f f n = sumConv (fun i ↦ y i - p i) (fun i ↦ y i - p i) n := by
    simp only [sumConv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply sum_congr rfl
    intro i hi
    rw [hf i (Nat.le_of_lt_succ (mem_range.mp hi)), hf _ (Nat.sub_le _ _)]
  have hl : 0 ≤ Real.log (n : ℝ) := by
    cases n with
    | zero => simp
    | succ n => apply Real.log_nonneg; exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  change |∑ i ∈ range (n+1), f i| ≤ 1 ∧ |sumConv f f n / Real.log n| ≤ _
  rw [hs, hc, abs_div, abs_of_nonneg hl]
  have ht := hy' n hn
  simp only [pow_zero, one_mul] at ht
  exact ⟨ht.1, div_le_div_of_nonneg_right ht.2 hl⟩

end OMA.R_Erdos66_erdos_66_R1_H2_R1
