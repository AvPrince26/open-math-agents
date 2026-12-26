import OMAReductions.R_mo_501564_R1_H1_R1_H1_R1_H1_R1

-- Step: the rank of apparition of m in the Pell sequence y_n = (f ^ n).y.
-- Pigeonhole on (x_n, y_n) mod m for n = 0..m^2 gives i < j with f ^ i ≡ f ^ j, so
-- y_(j-i) = x_i (y_j - y_i) - y_i (x_j - x_i) is divisible by m: the set is nonempty and its
-- least element r satisfies 0 < r ≤ m^2. From y_(n+r) = x_n y_r + y_n x_r and x_r^2 - d y_r^2 = 1,
-- m | y_(n+r) iff m | y_n; so m | y_n iff m | y_(n mod r), which by minimality of r means r | n.

namespace OMA.Mo501564Rank

open Pell Pell.Solution₁

theorem y_sub {d : ℤ} (f : Solution₁ d) (m : ℕ) (i j : ℕ) (hij : i ≤ j)
    (hx : (m : ℤ) ∣ (f ^ j).x - (f ^ i).x) (hy : (m : ℤ) ∣ (f ^ j).y - (f ^ i).y) :
    (m : ℤ) ∣ (f ^ (j - i)).y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Nat.add_sub_cancel_left]
  have hk : f ^ k = (f ^ i)⁻¹ * f ^ (i + k) := by rw [pow_add, inv_mul_cancel_left]
  rw [hk, y_mul, x_inv, y_inv]
  have e : (f ^ i).x * (f ^ (i + k)).y + -(f ^ i).y * (f ^ (i + k)).x =
      (f ^ i).x * ((f ^ (i + k)).y - (f ^ i).y) - (f ^ i).y * ((f ^ (i + k)).x - (f ^ i).x) := by
    ring
  rw [e]
  exact dvd_sub (dvd_mul_of_dvd_right hy _) (dvd_mul_of_dvd_right hx _)

theorem exists_rank {d : ℤ} (f : Solution₁ d) (m : ℕ) (hm : 0 < m) :
    ∃ k, 0 < k ∧ k ≤ m ^ 2 ∧ (m : ℤ) ∣ (f ^ k).y := by
  have : NeZero m := ⟨by omega⟩
  let g : Fin (m ^ 2 + 1) → ZMod m × ZMod m :=
    fun n => (((f ^ (n : ℕ)).x : ZMod m), ((f ^ (n : ℕ)).y : ZMod m))
  have hcard : Fintype.card (ZMod m × ZMod m) < Fintype.card (Fin (m ^ 2 + 1)) := by
    rw [Fintype.card_prod, ZMod.card, Fintype.card_fin]
    nlinarith
  obtain ⟨a, b, hab, hg⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
  have hx : ((f ^ (a : ℕ)).x : ZMod m) = ((f ^ (b : ℕ)).x : ZMod m) := congrArg Prod.fst hg
  have hy : ((f ^ (a : ℕ)).y : ZMod m) = ((f ^ (b : ℕ)).y : ZMod m) := congrArg Prod.snd hg
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hx hy
  have hab' : (a : ℕ) ≠ b := fun h => hab (Fin.ext h)
  have ha := a.isLt
  have hb := b.isLt
  rcases Nat.lt_or_gt_of_ne hab' with h | h
  · exact ⟨b - a, by omega, by omega, y_sub f m a b h.le hx hy⟩
  · exact ⟨a - b, by omega, by omega,
      y_sub f m b a h.le (dvd_sub_comm.mp hx) (dvd_sub_comm.mp hy)⟩

theorem step {d : ℤ} (f : Solution₁ d) (m r n : ℕ) (hr : (m : ℤ) ∣ (f ^ r).y) :
    (m : ℤ) ∣ (f ^ (n + r)).y ↔ (m : ℤ) ∣ (f ^ n).y := by
  have hy : (f ^ (n + r)).y = (f ^ n).x * (f ^ r).y + (f ^ n).y * (f ^ r).x := by
    rw [pow_add, y_mul]
  have hp := (f ^ r).prop
  constructor
  · intro h
    have e : (f ^ n).y = (f ^ r).x * (f ^ (n + r)).y -
        (f ^ r).y * ((f ^ r).x * (f ^ n).x + d * (f ^ n).y * (f ^ r).y) := by
      rw [hy]
      linear_combination (-(f ^ n).y) * hp
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_left hr _)
  · intro h
    rw [hy]
    exact dvd_add (dvd_mul_of_dvd_right hr _) (dvd_mul_of_dvd_left h _)

theorem periodic {d : ℤ} (f : Solution₁ d) (m r : ℕ) (hr : (m : ℤ) ∣ (f ^ r).y) (s q : ℕ) :
    (m : ℤ) ∣ (f ^ (s + r * q)).y ↔ (m : ℤ) ∣ (f ^ s).y := by
  induction q with
  | zero => rw [Nat.mul_zero, Nat.add_zero]
  | succ q ih => rw [Nat.mul_succ, ← Nat.add_assoc, step f m r _ hr, ih]

theorem main2 : ∀ {d : ℤ} (f : Solution₁ d) (m : ℕ), 0 < m →
    let r := sInf {n : ℕ | 0 < n ∧ (m : ℤ) ∣ (f ^ n).y}
    0 < r ∧ r ≤ m^2 ∧ ∀ n : ℕ, ((m : ℤ) ∣ (f ^ n).y) ↔ r ∣ n := by
  intro d f m hm r
  obtain ⟨k, hk0, hkm, hk⟩ := exists_rank f m hm
  have hne : ({n : ℕ | 0 < n ∧ (m : ℤ) ∣ (f ^ n).y}).Nonempty := ⟨k, hk0, hk⟩
  have hmem : 0 < r ∧ (m : ℤ) ∣ (f ^ r).y := Nat.sInf_mem hne
  have hle : r ≤ k := Nat.sInf_le ⟨hk0, hk⟩
  refine ⟨hmem.1, hle.trans hkm, fun n => ?_⟩
  have hdec := periodic f m r hmem.2 (n % r) (n / r)
  rw [Nat.mod_add_div] at hdec
  rw [hdec, Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro h
    by_contra hne0
    have hle2 : r ≤ n % r := Nat.sInf_le ⟨Nat.pos_of_ne_zero hne0, h⟩
    have := Nat.mod_lt n hmem.1
    omega
  · intro h
    rw [h, pow_zero, y_one]
    exact dvd_zero _

end OMA.Mo501564Rank

theorem OMA.solution : OMA.R_mo_501564_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro d f m hm
  exact OMA.Mo501564Rank.main2 f m hm
