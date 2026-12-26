import OMAReductions.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1

-- Step: every j in 1..L has some prime p with p^2 | v + j. If j is not large, then p <= L/8, so j
-- lies in the union over 2 <= m <= L/8 of the sets {j : m^2 | v + j}. Each has at most L/m^2 + 1
-- elements (multiples of m^2 in v+1..v+L), and the sum of 1/m^2 over 2 <= m <= M is at most
-- 3/4 - 1/M (telescoping 1/m^2 <= 1/(m-1) - 1/m). Hence the non-large j number at most
-- 3L/4 + L/8 <= 7L/8, which gives L <= 8 * #large.

open Finset

namespace Sol145
theorem cnt_mult (v L q : ℕ) (hq : 0 < q) :
    ((Icc 1 L).filter (fun j => q ∣ v + j)).card ≤ L / q + 1 := by
  have h1 : ((Icc 1 L).filter (fun j => q ∣ v + j)).card ≤ ((Ioc v (v + L)).filter (fun x => q ∣ x)).card := by
    apply Finset.card_le_card_of_injOn (fun j => v + j)
    · intro j hj
      simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hj
      simp only [Finset.coe_filter, Finset.mem_Ioc, Set.mem_ofPred_eq]
      exact ⟨⟨by omega, by omega⟩, hj.2⟩
    · intro a _ b _ h
      simp only at h
      omega
  have hsplit : ((Ioc 0 (v + L)).filter (fun x => q ∣ x)).card =
      ((Ioc 0 v).filter (fun x => q ∣ x)).card + ((Ioc v (v + L)).filter (fun x => q ∣ x)).card := by
    rw [← Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le v) (Nat.le_add_right v L), Finset.filter_union]
    apply Finset.card_union_of_disjoint
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hx hx'
    omega
  rw [Nat.Ioc_filter_dvd_card_eq_div, Nat.Ioc_filter_dvd_card_eq_div] at hsplit
  have hdiv : (v + L) / q ≤ v / q + L / q + 1 := by
    have e1 := Nat.div_add_mod v q
    have e2 := Nat.div_add_mod L q
    have e3 := Nat.div_add_mod (v + L) q
    have m1 := Nat.mod_lt v hq
    have m2 := Nat.mod_lt L hq
    by_contra hc
    push Not at hc
    have := Nat.mul_le_mul_left q (show v / q + L / q + 2 ≤ (v + L) / q by omega)
    rw [Nat.mul_add, Nat.mul_add] at this
    clear hc h1 hsplit
    generalize q * (v / q) = X at e1 this
    generalize q * (L / q) = Y at e2 this
    generalize q * ((v + L) / q) = Z at e3 this
    generalize v % q = r1 at e1 m1
    generalize L % q = r2 at e2 m2
    generalize (v + L) % q = r3 at e3
    omega
  omega

theorem sum_inv_sq (M : ℕ) (hM : 2 ≤ M) :
    ∑ m ∈ Icc 2 M, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 3 / 4 - 1 / M := by
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ M hM ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hM0 : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    have e : (1 : ℝ) / M - 1 / ((M : ℝ) + 1) = 1 / ((M : ℝ) * ((M : ℝ) + 1)) := by
      field_simp
      ring
    have h2 : (1 : ℝ) / ((M : ℝ) + 1) ^ 2 ≤ 1 / ((M : ℝ) * ((M : ℝ) + 1)) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    push_cast
    linarith

theorem sum_floor (L M : ℕ) : 4 * ∑ m ∈ Icc 2 M, L / m ^ 2 ≤ 3 * L := by
  rcases Nat.lt_or_ge M 2 with hM | hM
  · rw [Finset.Icc_eq_empty (by omega)]
    simp
  have hR : (∑ m ∈ Icc 2 M, ((L / m ^ 2 : ℕ) : ℝ)) ≤ (L : ℝ) * (3 / 4) := by
    calc (∑ m ∈ Icc 2 M, ((L / m ^ 2 : ℕ) : ℝ))
        ≤ ∑ m ∈ Icc 2 M, (L : ℝ) * ((1 : ℝ) / (m : ℝ) ^ 2) := by
          apply Finset.sum_le_sum
          intro m _
          have := (Nat.cast_div_le (α := ℝ) (m := L) (n := m ^ 2))
          push_cast at this
          rw [mul_one_div]
          exact this
      _ = (L : ℝ) * ∑ m ∈ Icc 2 M, (1 : ℝ) / (m : ℝ) ^ 2 := by rw [Finset.mul_sum]
      _ ≤ (L : ℝ) * (3 / 4) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg L)
          have := sum_inv_sq M hM
          have : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
          linarith
  have : ((4 * ∑ m ∈ Icc 2 M, L / m ^ 2 : ℕ) : ℝ) ≤ ((3 * L : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast this

theorem main145 : ∀ v L : ℕ, (∀ j ∈ Icc 1 L, ¬ Squarefree (v+j)) →
    L ≤ 8 * ((Icc 1 L).filter fun j =>
      ∃ p ∈ Ioc (L / 8) (v + L), p.Prime ∧ p ^ 2 ∣ v + j).card := by
  intro v L hL
  have hsub : (Icc 1 L).filter (fun j => ¬ ∃ p ∈ Ioc (L / 8) (v + L), p.Prime ∧ p ^ 2 ∣ v + j) ⊆
      (Icc 2 (L / 8)).biUnion (fun m => (Icc 1 L).filter (fun j => m ^ 2 ∣ v + j)) := by
    intro j hj
    rw [Finset.mem_filter] at hj
    obtain ⟨hjS, hnP⟩ := hj
    have hns := hL j hjS
    rw [Nat.squarefree_iff_prime_squarefree] at hns
    push Not at hns
    obtain ⟨p, hp, hpd⟩ := hns
    have hpp : p.Prime := hp
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hjS).1
    have hjL : j ≤ L := (Finset.mem_Icc.mp hjS).2
    have hle : p * p ≤ v + j := Nat.le_of_dvd (by omega) hpd
    have hp1 : p ≤ p * p := Nat.le_mul_self p
    have hpM : p ≤ L / 8 := by
      by_contra hc
      exact hnP ⟨p, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hpp, by rw [sq]; exact hpd⟩
    rw [Finset.mem_biUnion]
    exact ⟨p, Finset.mem_Icc.mpr ⟨hpp.two_le, hpM⟩, Finset.mem_filter.mpr ⟨hjS, by rw [sq]; exact hpd⟩⟩
  have hsmall := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hA : ∑ m ∈ Icc 2 (L / 8), ((Icc 1 L).filter (fun j => m ^ 2 ∣ v + j)).card ≤
      ∑ m ∈ Icc 2 (L / 8), (L / m ^ 2 + 1) := by
    apply Finset.sum_le_sum
    intro m hm
    exact cnt_mult v L (m ^ 2) (by have := (Finset.mem_Icc.mp hm).1; positivity)
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one] at hA
  have hF := sum_floor L (L / 8)
  have htot := Finset.card_filter_add_card_filter_not (s := Icc 1 L)
    (p := fun j => ∃ p ∈ Ioc (L / 8) (v + L), p.Prime ∧ p ^ 2 ∣ v + j)
  rw [Nat.card_Icc] at htot
  omega

end Sol145

theorem OMA.solution : OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1.H1 := Sol145.main145
