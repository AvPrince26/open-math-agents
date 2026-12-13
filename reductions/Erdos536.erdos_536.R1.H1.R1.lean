import OMAReductions.R_Erdos536_erdos_536_R1

namespace OMA.R_Erdos536_erdos_536_R1_H1_R1

open Finset

/-- Finite minimax with the column player choosing a subset of coordinates
(or a randomized subset with inclusion probabilities p). -/
def H1 : Prop :=
  ∀ (I J : Type) (S : Finset I) (D : Finset J) (a : J → ℝ)
    (b : I → J → ℝ) (t : ℝ),
    (∀ p : J → ℝ, (∀ j ∈ D, p j ∈ Set.Icc (0 : ℝ) 1) →
      ∃ i ∈ S, t ≤ ∑ j ∈ D, ((1 - p j) * a j + p j * b i j)) →
    ∃ m : I → ℝ, (∀ i ∈ S, 0 ≤ m i) ∧ (∑ i ∈ S, m i) = 1 ∧
      t ≤ ∑ j ∈ D, min (a j) (∑ i ∈ S, m i * b i j)

/-- A single high-scoring configuration of omitted factors for each test.
The common multiple L may depend on the test. -/
def H2 : Prop :=
  ∀ (h : ℕ) (η : ℝ), 0 < η →
    let W := Fin h → ZMod 3
    ∃ Q : ℕ, 0 < Q ∧
      ∀ p : ℕ → ℝ, (∀ d ∈ Q.divisors, p d ∈ Set.Icc (0 : ℝ) 1) →
      ∃ (L : ℕ) (u : W → ℕ), 0 < L ∧ L ∣ Q ∧ Function.Injective u ∧
        (∀ w, u w ∣ L) ∧ (∀ w, u w ≤ 2 * u 0 ∧ u 0 ≤ 2 * u w) ∧
        (∀ x y z, x + y = z + z →
          (u x).gcd (u z) = (u z).gcd (u y) ∧
          (u z).gcd (u y) = (u x).gcd (u y)) ∧
        1 - η ≤ (∑ d ∈ Q.divisors, (1 - p d) *
          (((Icc 1 Q).filter (fun r => r.Coprime Q)).card / ((d : ℝ) * Q))) +
          ∑ w : W, p (L / u w) / (Fintype.card W : ℝ)

/-- Divisor lattice duality under complementation. -/
def H3 : Prop :=
  ∀ L a b : ℕ, 0 < L → a ∣ L → b ∣ L →
    (L / a).lcm (L / b) = L / a.gcd b

theorem duality : H3 := by
  intro L a b hl ha hb
  have pa := Nat.pos_of_dvd_of_pos ha hl
  have pb := Nat.pos_of_dvd_of_pos hb hl
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos pa pb)
  rw [← Nat.lcm_mul_left,
    show a * b * (L / a) = L * b by rw [mul_comm a b, mul_assoc, Nat.mul_div_cancel' ha, mul_comm],
    show a * b * (L / b) = L * a by rw [mul_assoc, Nat.mul_div_cancel' hb, mul_comm],
    Nat.lcm_mul_left, Nat.lcm_comm b a, ← Nat.lcm_mul_gcd a b, mul_assoc,
    Nat.mul_div_cancel' (dvd_trans (Nat.gcd_dvd_left a b) ha), mul_comm]

theorem main : H1 → H2 → H3 → OMA.R_Erdos536_erdos_536_R1.H1 := by
  classical
  intro minimax config dual h η he
  let W := Fin h → ZMod 3
  obtain ⟨Q,hQ,test⟩ := config h η he
  let good (c : W → ℕ) := Function.Injective c ∧
    (∀ w, c w ≤ 2 * c 0 ∧ c 0 ≤ 2 * c w) ∧
    (∀ x y z, x + y = z + z →
      (c x).lcm (c z) = (c z).lcm (c y) ∧
      (c z).lcm (c y) = (c x).lcm (c y))
  let C := (Fintype.piFinset fun _ : W => Q.divisors).filter good
  let a (d : ℕ) : ℝ := ((Icc 1 Q).filter (fun r => r.Coprime Q)).card / ((d : ℝ) * Q)
  let b (c : W → ℕ) (d : ℕ) : ℝ :=
    ∑ w : W, if c w = d then 1 / (Fintype.card W : ℝ) else 0
  have game : ∀ p : ℕ → ℝ, (∀ d ∈ Q.divisors, p d ∈ Set.Icc (0 : ℝ) 1) →
      ∃ c ∈ C, 1 - η ≤ ∑ d ∈ Q.divisors, ((1 - p d) * a d + p d * b c d) := by
    intro p hp
    obtain ⟨L,u,hl,hdiv,inj,hu,bal,line,score⟩ := test p hp
    let c : W → ℕ := fun w => L / u w
    have eqn (w : W) : c w * u w = L := Nat.div_mul_cancel (hu w)
    have pos (w : W) : 0 < c w := Nat.pos_of_mul_pos_right (by rw [eqn]; exact hl)
    have mem (w : W) : c w ∈ Q.divisors :=
      Nat.mem_divisors.mpr ⟨dvd_trans ⟨u w, (eqn w).symm⟩ hdiv, hQ.ne'⟩
    have bound (v w : W) (hv : u v ≤ 2 * u w) : c w ≤ 2 * c v := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_dvd_of_pos (hu w) hl)
      calc
        c w * u w = c v * u v := (eqn w).trans (eqn v).symm
        _ ≤ c v * (2 * u w) := Nat.mul_le_mul_left _ hv
        _ = 2 * c v * u w := by ring
    refine ⟨c, mem_filter.mpr ⟨Fintype.mem_piFinset.mpr mem, ?_⟩, ?_⟩
    · refine ⟨?_, fun w => ⟨bound 0 w (bal w).2, bound w 0 (bal w).1⟩, ?_⟩
      · intro v w hv
        apply inj
        apply Nat.eq_of_mul_eq_mul_left (pos v)
        rw [eqn, hv, eqn]
      · intro x y z hz
        obtain ⟨e,f⟩ := line x y z hz
        dsimp [c]
        rw [dual L _ _ hl (hu x) (hu z), dual L _ _ hl (hu z) (hu y),
          dual L _ _ hl (hu x) (hu y), e, f]
        exact ⟨rfl,rfl⟩
    · rw [sum_add_distrib]
      refine score.trans (le_of_eq (congrArg (_ + ·) ?_))
      unfold b
      simp only [mul_sum]
      rw [sum_comm (s := Q.divisors)]
      apply sum_congr rfl
      intro w _
      change p (c w) / (Fintype.card W : ℝ) = _
      simp only [mul_ite, mul_zero, sum_ite_eq, if_pos (mem w), ← mul_div_assoc, mul_one]
  obtain ⟨m,hm,total,cover⟩ := minimax _ _ C Q.divisors a b (1 - η) game
  refine ⟨Q,C,m,hQ,?_,hm,total.le,?_⟩
  · intro c hc
    obtain ⟨hd,hi,hb,hl⟩ := mem_filter.mp hc
    exact ⟨hi,fun w => (Nat.mem_divisors.mp (Fintype.mem_piFinset.mp hd w)).1,hb,hl⟩
  · simpa only [a,b,mul_sum,mul_ite,mul_zero,← mul_div_assoc,mul_one] using cover

end OMA.R_Erdos536_erdos_536_R1_H1_R1
