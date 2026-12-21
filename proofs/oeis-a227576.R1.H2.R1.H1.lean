import OMAReductions.R_oeis_a227576_R1_H2_R1

-- Credit: @AvPrince26
-- Step oeis-a227576.R1.H2.R1.H1
-- Source: https://oeis.org/A227576

/- In fact every odd k > 1 works. Choose the sign e = ±1 such that
k - e is divisible by 4, and let d be the largest power of 2 dividing
k - e. With V(i) = L(2i), doubling the recurrence gives
V(i+d) + V(i) = L(d) V(i+d/2), where L(d) is 7 modulo 8.
The odd number of shifts from e to k gives V(k) ≡ -3 modulo L(d).
Cassini and the proposed equality now imply a² ≡ -2, impossible by
the Jacobi symbol. In particular L(d) need not be prime. -/

namespace FibonacciTriple

/-- The trace of the Fibonacci matrix raised to twice the given index. -/
def V (i : ℤ) : ℤ :=
  3 * Int.fib i ^ 2 - 2 * Int.fib i * Int.fib (i+1) + 2 * Int.fib (i+1) ^ 2

theorem V_odd (k : ℕ) (hk : Odd k) : V k = 5 * (Nat.fib k : ℤ) ^ 2 - 2 := by
  have hc := Int.fib_succ_mul_fib_pred_sub_fib_sq (k : ℤ)
  have he : Int.fib ((k : ℤ) + 1) = Int.fib ((k : ℤ) - 1) + Int.fib k := by
    rw [show (k : ℤ) + 1 = ((k : ℤ) - 1) + 2 by ring, Int.fib_add_two, sub_add_cancel]
  have hg : Int.fib ((k : ℤ) - 1) = Int.fib ((k : ℤ) + 1) - Int.fib k := by omega
  rw [hg, Int.natAbs_natCast, hk.neg_one_pow] at hc
  unfold V
  rw [← Int.fib_natCast]
  linear_combination 2 * hc

theorem rec2 (i : ℤ) : V (i + 2) + V i = 3 * V (i + 1) := by
  unfold V
  rw [show i + 2 + 1 = i + 1 + 2 by ring, Int.fib_add_two (i+1),
      show i + 1 + 1 = i + 2 by ring, Int.fib_add_two i]
  ring

/-- Doubling a shift sends the trace coefficient c to c² - 2. -/
theorem twice {s c : ℤ} (h : ∀ i : ℤ, V (i + 2 * s) + V i = c * V (i + s))
    (i : ℤ) : V (i + 2 * (2 * s)) + V i = (c ^ 2 - 2) * V (i + 2 * s) := by
  have h1 := h i
  have h2 := h (i + s)
  have h3 := h (i + 2*s)
  rw [show i + s + 2 * s = i + 2*s + s by ring, show i + s + s = i + 2*s by ring] at h2
  rw [show i + 2*s + 2*s = i + 2*(2*s) by ring] at h3
  linear_combination h1 + c * h2 + h3

theorem shift (j : ℕ) :
    ∃ b : ℕ, b % 8 = 7 ∧ ∀ i : ℤ,
      V (i + 2 * (2 * 2^j)) + V i = b * V (i + 2 * 2^j) := by
  induction j with
  | zero =>
    refine ⟨7, rfl, ?_⟩
    have hh : ∀ i : ℤ, V (i + 2 * 1) + V i = 3 * V (i + 1) := by
      simpa using rec2
    intro i
    have he := twice hh i
    norm_num at he ⊢
    exact he
  | succ j ih =>
    obtain ⟨b, hb, h⟩ := ih
    have hb' : 7 ≤ b := by omega
    have h2 : 2 ≤ b^2 := by nlinarith
    refine ⟨b^2 - 2, ?_, ?_⟩
    · have hmod : b^2 % 8 = 1 := by rw [Nat.pow_mod, hb]
      omega
    · intro i
      rw [Nat.cast_sub h2, Nat.cast_pow, Nat.cast_ofNat, pow_succ' (2 : ℤ) j]
      exact twice h i

theorem nonsquare {b : ℕ} (hb : b % 8 = 7) : ¬ IsSquare (-2 : ZMod b) := by
  have ho : Odd b := Nat.odd_iff.mpr (by omega)
  have h : jacobiSym (-2) b = -1 := by
    rw [jacobiSym.at_neg_two ho, ZMod.χ₈'_nat_eq_if_mod_eight, hb]
    have hm : b % 2 = 1 := by omega
    simp [hm]
  simpa using ZMod.nonsquare_of_jacobiSym_eq_neg_one h


theorem sign_flip {b : ℕ} {s t : ℤ}
    (h : ∀ i : ℤ, V (i + s) + V i = b * V (i + t))
    (i : ℤ) (q : ℕ) :
    (V (i + (2 * q + 1) * s) : ZMod b) = -(V i : ZMod b) := by
  have step (x : ℤ) : (V (x + s) : ZMod b) = -(V x : ZMod b) := by
    apply eq_neg_of_add_eq_zero_left
    have e := congrArg (fun z : ℤ => (z : ZMod b)) (h x)
    simpa using e
  induction q with
  | zero => simpa using step i
  | succ q ih =>
    rw [show i + (2 * ((q+1 : ℕ) : ℤ) + 1) * s = i + (2 * (q : ℤ) + 1) * s + s + s by
      push_cast; ring, step, step, neg_neg, ih]

theorem obstruction (k : ℕ) (hk : Odd k) (gt : 1 < k) :
    ∃ b : ℕ, b % 8 = 7 ∧ (V k : ZMod b) = -3 := by
  have hd : ∃ (i : ℤ) (m : ℕ), V i = 3 ∧ 0 < m ∧ (k : ℤ) = i + 4 * m := by
    have ho := Nat.odd_iff.mp hk
    by_cases h : k % 4 = 1
    · exact ⟨1, (k-1)/4, by decide, by omega, by omega⟩
    · exact ⟨-1, (k+1)/4, by decide, by omega, by omega⟩
  obtain ⟨i, m, hi, hm, he⟩ := hd
  obtain ⟨j, r, ⟨q, hq⟩, hr⟩ := Nat.exists_eq_two_pow_mul_odd hm.ne'
  obtain ⟨b, hb, H⟩ := shift j
  refine ⟨b, hb, ?_⟩
  rw [hr, hq] at he
  push_cast at he
  rw [show (k : ℤ) = i + (2 * (q : ℤ) + 1) * (2 * (2 * 2^j)) by rw [he]; ring,
    sign_flip H i q, hi]
  norm_num

theorem no_square (k : ℕ) (hk : Odd k) (gt : 1 < k) (a : ℕ) :
    5 * Nat.fib k ^ 2 ≠ 2 * a ^ 2 + 3 := by
  intro he
  obtain ⟨b, hb, hv⟩ := obstruction k hk gt
  have v : V k = 2 * (a : ℤ) ^ 2 + 1 := by
    have hd : 5 * (Nat.fib k : ℤ)^2 = 2 * (a : ℤ)^2 + 3 := by exact_mod_cast he
    rw [V_odd k hk, hd]
    ring
  rw [v] at hv
  push_cast at hv
  have hu : IsUnit (2 : ZMod b) := by
    have hcop : Nat.Coprime 2 b := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    simpa using (ZMod.isUnit_iff_coprime 2 b).mpr hcop
  apply nonsquare hb
  refine ⟨(a : ZMod b), ?_⟩
  apply hu.mul_right_cancel
  linear_combination -hv

end FibonacciTriple

theorem OMA.solution : OMA.R_oeis_a227576_R1_H2_R1.H1 := by
  refine ⟨2, ?_⟩
  intro k hk hp a
  exact FibonacciTriple.no_square k (hp.odd_of_ne_two (by omega)) (by omega) a
