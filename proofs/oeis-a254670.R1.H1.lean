import OMAReductions.R_oeis_a254670_R1

/-!
# Proof of `oeis-a254670.R1.H1`: Surjectivity of the Yellowstone Permutation (A098550)

Proves `OMA.R_oeis_a254670_R1.H1`: every positive integer occurs in the Yellowstone
permutation `OMA.S_oeis_a254670.yellowstone` (Applegate-Havermann-Selcoe-Shevelev-
Sloane-Zumkeller 2015, Theorem 1), reusing the core invariants from `oeis-a254670.R1`.
-/

namespace YellowstoneSurj

open OMA.S_oeis_a254670 OMA.R_oeis_a254670_R1

private theorem escapes (B : ℕ) : ∃ N : ℕ, ∀ i : ℕ, N ≤ i → B < yellowstone i := by
  induction B with
  | zero =>
    exact ⟨1, fun i hi => yellowstone_pos hi⟩
  | succ B ih =>
    obtain ⟨N, hN⟩ := ih
    by_cases h : ∃ j : ℕ, max 1 N ≤ j ∧ yellowstone j = B + 1
    · obtain ⟨j, hj, hjeq⟩ := h
      refine ⟨j + 1, fun i hi => ?_⟩
      have hB : B < yellowstone i := hN i (by omega)
      have hne : yellowstone j ≠ yellowstone i := yellowstone_distinct (by omega) (by omega)
      omega
    · refine ⟨max 1 N, fun i hi => ?_⟩
      have hB : B < yellowstone i := hN i (by omega)
      have hne : yellowstone i ≠ B + 1 := fun heq => h ⟨i, hi, heq⟩
      omega

private def frequent (p : ℕ) : Prop :=
  ∀ N : ℕ, ∃ i : ℕ, N ≤ i ∧ p ∣ yellowstone i

private theorem avoids_of_not_frequent {p : ℕ} (h : ¬ frequent p) :
    ∃ N : ℕ, ∀ i : ℕ, N ≤ i → ¬ p ∣ yellowstone i := by
  simpa only [frequent, not_forall, not_exists, not_and] using h

private theorem successor_avoids {p i : ℕ} (pp : Nat.Prime p) (hi : 2 ≤ i)
    (hp : p ∣ yellowstone i) : ¬ p ∣ yellowstone (i + 1) := by
  have hc := yellowstone_coprime_succ hi
  exact fun h => Nat.not_coprime_of_dvd_of_dvd pp.one_lt h hp hc

private theorem greedy_at {i x : ℕ} (hi : 2 ≤ i) (hx : 0 < x)
    (hu : x ∉ reversedPrefix (i - 2))
    (hc : Nat.Coprime x (yellowstone (i + 1)))
    (hs : ¬ Nat.Coprime x (yellowstone i)) :
    yellowstone (i + 2) ≤ x := by
  have h1 : i - 2 + 2 = i := by omega
  have h2 : i - 2 + 3 = i + 1 := by omega
  have h3 : i - 2 + 4 = i + 2 := by omega
  have hgcd_gt : 1 < Nat.gcd x ((reversedPrefix (i - 2)).getD 1 0) := by
    rw [reversedPrefix_getD_one, h1]
    have hpos : 0 < Nat.gcd x (yellowstone i) := Nat.gcd_pos_of_pos_left _ hx
    have hne : Nat.gcd x (yellowstone i) ≠ 1 := hs
    omega
  have hgcd_eq : Nat.gcd x ((reversedPrefix (i - 2)).getD 0 0) = 1 := by
    rw [reversedPrefix_getD_zero, h2]
    exact hc.gcd_eq_one
  have hadm : admissible (reversedPrefix (i - 2)) x := ⟨hx, hu, hgcd_gt, hgcd_eq⟩
  simpa [h3] using yellowstone_greedy hadm

private theorem frequent_transfer {q p : ℕ} (qq : Nat.Prime q) (pp : Nat.Prime p)
    (hq : frequent q) : frequent p := by
  by_contra hf
  obtain ⟨N, hN⟩ := avoids_of_not_frequent hf
  let B := (reversedPrefix N).sum
  let x := p ^ (B + 1) * q
  have hx : B < x := by
    have hpw : B < p ^ (B + 1) :=
      ((Nat.lt_two_pow_self (n := B + 1)).trans_le' (by omega)).trans_le
        (Nat.pow_le_pow_left pp.two_le _)
    have hmul := Nat.mul_le_mul_left (p ^ (B + 1)) (show 1 ≤ q by have := qq.two_le; omega)
    simp only [mul_one] at hmul
    exact hpw.trans_le hmul
  have hpx : p ∣ x := dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) q
  have hqx : q ∣ x := dvd_mul_left q _
  obtain ⟨M, hM⟩ := escapes x
  obtain ⟨i, hi, hqi⟩ := hq (max 2 (max (N + 3) M))
  have hu : x ∉ reversedPrefix (i - 2) := by
    rw [mem_reversedPrefix]
    rintro ⟨j, hj1, hji, hjx⟩
    by_cases hjN : N ≤ j
    · exact hN j hjN (hjx ▸ hpx)
    · have hmem : x ∈ reversedPrefix N := mem_reversedPrefix.mpr ⟨j, hj1, by omega, hjx⟩
      have hle : x ≤ B := List.le_sum_of_mem hmem
      omega
  have hc : Nat.Coprime x (yellowstone (i + 1)) := Nat.coprime_mul_iff_left.mpr
    ⟨(pp.coprime_pow_of_not_dvd (hN (i + 1) (by omega))).symm,
      qq.coprime_iff_not_dvd.mpr (successor_avoids qq (by omega) hqi)⟩
  have hs : ¬ Nat.Coprime x (yellowstone i) :=
    Nat.not_coprime_of_dvd_of_dvd qq.one_lt hqx hqi
  have hle := greedy_at (by omega) (by omega) hu hc hs
  have hgt := hM (i + 2) (by omega)
  omega

private theorem avoid_small (B : ℕ) (h : ∀ p : ℕ, Nat.Prime p → ¬ frequent p) :
    ∃ N : ℕ, ∀ i : ℕ, N ≤ i → ∀ p : ℕ, p ≤ B → Nat.Prime p → ¬ p ∣ yellowstone i := by
  induction B with
  | zero =>
    exact ⟨0, fun _ _ p hp pp => by have := pp.two_le; omega⟩
  | succ B ih =>
    obtain ⟨N, hN⟩ := ih
    by_cases pp : Nat.Prime (B + 1)
    · obtain ⟨M, hM⟩ := avoids_of_not_frequent (h (B + 1) pp)
      refine ⟨max N M, fun i hi p hp hpp => ?_⟩
      by_cases e : p = B + 1
      · subst e
        exact hM i (by omega)
      · exact hN i (by omega) p (by omega) hpp
    · refine ⟨N, fun i hi p hp hpp => hN i hi p ?_ hpp⟩
      by_contra hgt
      have e : p = B + 1 := by omega
      exact pp (e ▸ hpp)

private theorem frequent_two : frequent 2 := by
  by_contra h
  have hall : ∀ p : ℕ, Nat.Prime p → ¬ frequent p :=
    fun p pp hp => h (frequent_transfer pp Nat.prime_two hp)
  obtain ⟨N, hN⟩ := avoids_of_not_frequent h
  let B := (reversedPrefix N).sum
  obtain ⟨M, hM⟩ := avoid_small B hall
  let K := max 2 (max (N + 3) M)
  have prime_late : ∀ i : ℕ, K ≤ i → Nat.Prime (yellowstone (i + 2)) := by
    intro i hi
    have hgcd := yellowstone_gcd_add_two (i := i) (by dsimp [K] at hi; omega)
    obtain ⟨q, qq, hq⟩ :=
      Nat.exists_prime_and_dvd (by omega : Nat.gcd (yellowstone (i + 2)) (yellowstone i) ≠ 1)
    have hqa : q ∣ yellowstone (i + 2) := hq.trans (Nat.gcd_dvd_left _ _)
    have hqi : q ∣ yellowstone i := hq.trans (Nat.gcd_dvd_right _ _)
    have hqB : B < q := by
      by_contra hle
      exact hM i (by dsimp [K] at hi; omega) q (by omega) qq hqi
    have hu : 2 * q ∉ reversedPrefix (i - 2) := by
      rw [mem_reversedPrefix]
      rintro ⟨j, hj1, _, hjq⟩
      by_cases hjN : N ≤ j
      · exact hN j hjN (hjq ▸ dvd_mul_right 2 q)
      · have hmem : 2 * q ∈ reversedPrefix N := mem_reversedPrefix.mpr ⟨j, hj1, by omega, hjq⟩
        have hle : 2 * q ≤ B := List.le_sum_of_mem hmem
        omega
    have hc : Nat.Coprime (2 * q) (yellowstone (i + 1)) := Nat.coprime_mul_iff_left.mpr
      ⟨Nat.prime_two.coprime_iff_not_dvd.mpr (hN (i + 1) (by dsimp [K] at hi; omega)),
        qq.coprime_iff_not_dvd.mpr (successor_avoids qq (by dsimp [K] at hi; omega) hqi)⟩
    have hd : ¬ Nat.Coprime (2 * q) (yellowstone i) :=
      Nat.not_coprime_of_dvd_of_dvd qq.one_lt (dvd_mul_left q 2) hqi
    have hle := greedy_at (by dsimp [K] at hi; omega) (by have := qq.pos; omega) hu hc hd
    obtain ⟨k, hk⟩ := hqa
    have hkpos : 0 < k := by
      by_contra hz
      have hk0 : k = 0 := by omega
      rw [hk0, mul_zero] at hk
      have hpos := yellowstone_pos (i := i + 2) (by omega)
      omega
    have hk2 : k ≤ 2 := by
      by_contra hgt
      have hmul := Nat.mul_le_mul_left q (show 3 ≤ k by omega)
      have hq2 := qq.two_le
      omega
    have hk1 : k = 1 := by
      by_contra hne
      have hk_eq : k = 2 := by omega
      exact hN (i + 2) (by dsimp [K] at hi; omega) (hk ▸ hk_eq ▸ dvd_mul_left 2 q)
    simpa [hk, hk1] using qq
  have pi := prime_late K le_rfl
  have pj := prime_late (K + 2) (by omega)
  have hgcd := yellowstone_gcd_add_two (i := K + 2) (by omega)
  obtain ⟨q, qq, hq⟩ :=
    Nat.exists_prime_and_dvd (by omega : Nat.gcd (yellowstone (K + 2 + 2)) (yellowstone (K + 2)) ≠ 1)
  have hqj : q ∣ yellowstone (K + 4) := by
    simpa [Nat.add_assoc] using hq.trans (Nat.gcd_dvd_left _ _)
  have hqi : q ∣ yellowstone (K + 2) := hq.trans (Nat.gcd_dvd_right _ _)
  have ei : q = yellowstone (K + 2) := (Nat.prime_dvd_prime_iff_eq qq pi).mp hqi
  have ej : q = yellowstone (K + 4) := (Nat.prime_dvd_prime_iff_eq qq pj).mp hqj
  exact yellowstone_distinct (i := K + 2) (j := K + 4) (by omega) (by omega) (ei.symm.trans ej)

private theorem occurs_prime {p : ℕ} (pp : Nat.Prime p) :
    ∃ i : ℕ, 1 ≤ i ∧ yellowstone i = p := by
  by_contra h
  obtain ⟨M, hM⟩ := escapes p
  obtain ⟨i, hi, hp⟩ := frequent_transfer Nat.prime_two pp frequent_two (max 2 M)
  have hu : p ∉ reversedPrefix (i - 2) := by
    rw [mem_reversedPrefix]
    rintro ⟨j, hj1, _, hjp⟩
    exact h ⟨j, hj1, hjp⟩
  have hc := pp.coprime_iff_not_dvd.mpr (successor_avoids pp (by omega) hp)
  have hd := pp.dvd_iff_not_coprime.mp hp
  have hle := greedy_at (by omega) pp.pos hu hc hd
  have hgt := hM (i + 2) (by omega)
  omega

theorem occurs (m : ℕ) (hm : 1 ≤ m) : ∃ i : ℕ, 1 ≤ i ∧ yellowstone i = m := by
  by_cases e : m = 1
  · exact ⟨1, le_rfl, yellowstone_first.1.trans e.symm⟩
  by_contra h
  have missing : ∀ n : ℕ, m ∉ reversedPrefix n := by
    intro n hmem
    obtain ⟨i, hi1, _, him⟩ := mem_reversedPrefix.mp hmem
    exact h ⟨i, hi1, him⟩
  obtain ⟨M, hM⟩ := escapes m
  have propagate : ∀ i : ℕ, max 2 M ≤ i → ¬ Nat.Coprime m (yellowstone i) →
      ¬ Nat.Coprime m (yellowstone (i + 1)) := by
    intro i hi hd hc
    have hle := greedy_at (by omega) (by omega) (missing (i - 2)) hc hd
    have hgt := hM (i + 2) (by omega)
    omega
  obtain ⟨p, pp, hp⟩ := Nat.exists_prime_and_dvd e
  obtain ⟨i, hi, hpi⟩ := frequent_transfer Nat.prime_two pp frequent_two (max 2 M)
  have tail : ∀ j : ℕ, i ≤ j → ¬ Nat.Coprime m (yellowstone j) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact Nat.not_coprime_of_dvd_of_dvd pp.one_lt hp hpi
    | succ j hj ih => exact propagate j (hi.trans hj) ih
  let B := (reversedPrefix i).sum
  obtain ⟨q, hq, qq⟩ := Nat.exists_infinite_primes (max B m + 1)
  obtain ⟨j, hj1, hjeq⟩ := occurs_prime qq
  have hij : i ≤ j := by
    by_contra hjlt
    have hmem : q ∈ reversedPrefix i := mem_reversedPrefix.mpr ⟨j, hj1, by omega, hjeq⟩
    have hle : q ≤ B := List.le_sum_of_mem hmem
    omega
  have hmq : m < q := by omega
  apply tail j hij
  rw [hjeq]
  exact (Nat.coprime_of_lt_prime (by omega) hmq qq).symm

end YellowstoneSurj

theorem OMA.solution : OMA.R_oeis_a254670_R1.H1 :=
  YellowstoneSurj.occurs
