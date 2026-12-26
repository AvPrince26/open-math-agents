import OMAReductions.R_OeisA212844_conjecture_R1_H1_R1_H2_R1

-- Reduction OeisA212844.conjecture.R1.H1.R1.H2.R1.H2.R2 of step OeisA212844.conjecture.R1.H1.R1.H2.R1.H2
-- Credit: @evowizz

namespace OMA.R_OeisA212844_conjecture_R1_H1_R1_H2_R1_H2_R2

-- Reduce exponents before taking the product of two coprime moduli.
-- This keeps the witness test small even when the index is exponential.
private theorem periodic {m t : Nat} (period : Nat.ModEq m (2^t) 1) (e : Nat) :
    Nat.ModEq m (2^e) (2^(e%t)) := by
  have step : Nat.ModEq m (2^(e%t + t*(e/t))) (2^(e%t)) := by
    rw [pow_add, pow_mul]
    simpa using (period.pow (e/t)).mul_left (2^(e%t))
  rwa [Nat.mod_add_div] at step

theorem product_index {q m t u h : Nat} (cop : Nat.Coprime q m)
    (pm : Nat.ModEq m (2^t) 1) (pq : Nat.ModEq q (2^u) 1)
    (bound : h < q*m)
    (hm : Nat.ModEq m (2^((q*m+2)%t)) h)
    (hq : Nat.ModEq q (2^((q*m+2)%u)) h) :
    OeisA212844.a (q*m) = h :=
  Nat.mod_eq_of_modEq ((Nat.modEq_and_modEq_iff_modEq_mul cop).mp
    (And.intro ((periodic pq _).trans hq) ((periodic pm _).trans hm))) bound

-- For t = 8, 32, 128, ... the two residues are independent of the
-- size of t. The answer has a block of t-5 low bits all equal to one.
theorem seven_mersenne (j : Nat) :
    let t := 2^(2*j+3)
    OeisA212844.a (7*(2^t-1)) = (2^t-1) + 2^(t-5) := by
  intro t
  have ht : 8 <= t := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 <= 2*j+3)
  have ht3 : t % 3 = 2 := by
    unfold t
    rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (2^2) j 3]
    norm_num
  have ht2 : t % 2 = 0 := by
    unfold t
    rw [pow_add, Nat.mul_mod]
    norm_num
  let m := 2^t-1
  have big := Nat.lt_two_pow_self (n := t)
  have pm : Nat.ModEq m (2^t) 1 := Nat.modEq_sub (by omega)
  have pq : Nat.ModEq 7 (2^3) 1 := by decide
  have m7 : m % 7 = 3 := by
    have e := periodic pq t
    rw [ht3] at e
    unfold Nat.ModEq at e
    unfold m
    omega
  have m3 : m % 3 = 0 := by
    have e := periodic (by decide : Nat.ModEq 3 (2^2) 1) t
    rw [ht2] at e
    unfold Nat.ModEq at e
    unfold m
    omega
  have r7 : 2^(t-5) % 7 = 1 := by
    have e := periodic pq (t-5)
    rw [show (t-5)%3 = 0 by omega] at e
    exact e
  have exp : (7*m+2)%t = t-5 := by
    have dv : Dvd.dvd t (2^t) := pow_dvd_pow 2 (Nat.lt_two_pow_self (n := 2*j+3)).le
    have z := Nat.modEq_zero_iff_dvd.mpr dv
    have e := (z.mul_left 7).add_right (t-5)
    rw [show 7*2^t+(t-5) = 7*m+2+t by unfold m; omega, Nat.add_modulus_modEq_iff] at e
    simpa using Nat.mod_eq_of_modEq e (by omega)
  have cop : Nat.Coprime 7 m := by
    apply (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  have bound : m + 2^(t-5) < 7*m := by
    have small : 2^(t-5) < 2^t := Nat.pow_lt_pow_right (by decide) (by omega)
    unfold m
    omega
  have hm : Nat.ModEq m (2^((7*m+2)%t)) (m + 2^(t-5)) := by
    rw [exp, Nat.modEq_modulus_add_iff]
  have hq : Nat.ModEq 7 (2^((7*m+2)%3)) (m + 2^(t-5)) := by
    rw [show (7*m+2)%3 = 2 by omega]
    unfold Nat.ModEq
    rw [Nat.add_mod, m7, r7]
    decide
  exact product_index cop pm pq bound hm hq

-- Every fifth exponent, starting at 8192, survives both exclusions
-- in the parent. Here 89 divides h+4 but no power of two is -1 mod 89.
theorem outside_previous_families (j : Nat) :
    let t := 2^(10*j+13)
    let h := 2^t-1 + 2^(t-5)
    And (OeisA212844.a (7*(2^t-1)) = h)
      (And (300 < h) (And (h%8 = 7)
        (And (Not (Dvd.dvd (h+4) (2^(h+4)+1)))
          (forall x r : Nat, r < x -> Not (h = 2^x+1-2^r))))) := by
  intro t h
  have ht : 32 <= t := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 <= 10*j+13)
  have he : t%11 = 8 := by
    unfold t
    rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (2^10) j 11]
    norm_num
  have period : Nat.ModEq 89 (2^11) 1 := by decide
  have big : 512 <= 2^t := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9 <= t)
  have small : 8 <= 2^(t-5) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 <= t-5)
  refine And.intro ?hit (And.intro (by unfold h; omega) (And.intro ?res (And.intro ?div ?gap)))
  case hit =>
    have e := seven_mersenne (5*j+5)
    rw [show 2*(5*j+5)+3 = 10*j+13 by omega] at e
    exact e
  case res =>
    have a := Nat.dvd_iff_mod_eq_zero.mp (pow_dvd_pow 2 (by omega : 3 <= t))
    have b := Nat.dvd_iff_mod_eq_zero.mp (pow_dvd_pow 2 (by omega : 3 <= t-5))
    norm_num at a b
    unfold h
    omega
  case div =>
    have a := periodic period t
    have b := periodic period (t-5)
    rw [he] at a
    rw [show (t-5)%11 = 3 by omega] at b
    unfold Nat.ModEq at a b
    have factor : Dvd.dvd 89 (h+4) := by
      rw [Nat.dvd_iff_mod_eq_zero]
      unfold h
      omega
    intro bad
    have z := Nat.dvd_iff_mod_eq_zero.mp (dvd_trans factor bad)
    have c := periodic period (h+4)
    unfold Nat.ModEq at c
    rw [Nat.add_mod, c] at z
    have all : forall i : Fin 11, (2^i.val%89 + 1%89)%89 = 0 -> False := by decide
    -- The reduced exponent lies in the displayed finite range.
    exact all (Fin.mk ((h+4)%11) (Nat.mod_lt _ (by decide))) z
  case gap =>
    intro x r hr eq
    have low : 2^t+1 < h := by unfold h; omega
    have high : h < 2^t + 2^(t-1) := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : t-5 <= t-1)
      unfold h
      omega
    have tx : t < x := by
      apply lt_of_not_ge
      intro hxt
      apply low.not_ge
      rw [eq]
      exact (Nat.sub_le _ _).trans (Nat.add_le_add_right
        (Nat.pow_le_pow_right (by decide : 0 < 2) hxt) 1)
    have cap : 2^r <= 2^(x-1) := Nat.pow_le_pow_right (by decide) (by omega)
    have dbl : 2^x = 2^(x-1)*2 := by rw [<- pow_succ, Nat.sub_add_cancel (by omega)]
    have prev : 2^(t-1)*2 = 2^t := by rw [<- pow_succ, Nat.sub_add_cancel (by omega)]
    by_cases rt : r < t
    case pos =>
      have er := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : r <= t-1)
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : t <= x-1)
      omega
    case neg =>
      by_cases xt : x = t+1
      case pos =>
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : t <= r)
        rw [xt, pow_succ] at eq
        omega
      case neg =>
        have e := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : t+1 <= x-1)
        rw [pow_succ] at e
        omega

-- Every term with index divisible by three and odd output is 2 mod 3.
-- Split the remaining search according to this obstruction.
def H1 : Prop := forall h : Nat, Odd h -> 300 < h -> Not (h % 8 = 1) -> h % 3 = 2 ->
  Not (Exists fun t : Nat => Exists fun s : Nat => Exists fun r : Nat =>
    And (r < t) (And (2^t+3=(2*s+1)*t+r) (h=2^t+1-2^r))) ->
  Not (Dvd.dvd (h+4) (2^(h+4)+1)) ->
  (forall v : Nat, 0 < v -> Exists fun m : Nat => And (1 <= m) (OeisA212844.a m = 2^v*h)) ->
  (forall t q u : Nat, let m := 2^t-1
                       1 < t -> 1 < q -> q < m -> 0 < u -> Nat.Coprime q m ->
                       Nat.ModEq q (2^u) 1 -> h < q*m ->
                       Nat.ModEq m (2^((q*m+2)%t)) h ->
                       Nat.ModEq q (2^((q*m+2)%u)) h -> False) ->
  Exists fun n : Nat => And (1 <= n) (OeisA212844.a n = h)

def H2 : Prop := forall h : Nat, Odd h -> 300 < h -> Not (h % 8 = 1) -> Not (h % 3 = 2) ->
  Not (Exists fun t : Nat => Exists fun s : Nat => Exists fun r : Nat =>
    And (r < t) (And (2^t+3=(2*s+1)*t+r) (h=2^t+1-2^r))) ->
  Not (Dvd.dvd (h+4) (2^(h+4)+1)) ->
  (forall v : Nat, 0 < v -> Exists fun m : Nat => And (1 <= m) (OeisA212844.a m = 2^v*h)) ->
  (forall t q u : Nat, let m := 2^t-1
                       1 < t -> 1 < q -> q < m -> 0 < u -> Nat.Coprime q m ->
                       Nat.ModEq q (2^u) 1 -> h < q*m ->
                       Nat.ModEq m (2^((q*m+2)%t)) h ->
                       Nat.ModEq q (2^((q*m+2)%u)) h -> False) ->
  Exists fun n : Nat => And (1 <= n) (OeisA212844.a n = h)

theorem main : H1 → H2 → OMA.R_OeisA212844_conjecture_R1_H1_R1_H2_R1.H2 := by
  intro left right h odd large residue excluded div lifts
  by_contra miss
  have noIndex : forall t q u : Nat, let m := 2^t-1
                                     1 < t -> 1 < q -> q < m -> 0 < u -> Nat.Coprime q m ->
                                     Nat.ModEq q (2^u) 1 -> h < q*m ->
                                     Nat.ModEq m (2^((q*m+2)%t)) h ->
                                     Nat.ModEq q (2^((q*m+2)%u)) h -> False := by
    intro t q u m _ _ _ _ cop period bound hm hq
    have pm : Nat.ModEq m (2^t) 1 := Nat.modEq_sub (Nat.succ_le_of_lt (by positivity : 0 < 2^t))
    exact miss (Exists.intro (q*m) (And.intro (by omega)
      (product_index cop pm period bound hm hq)))
  by_cases r : h % 3 = 2
  case pos => exact miss (left h odd large residue r excluded div lifts noIndex)
  case neg => exact miss (right h odd large residue r excluded div lifts noIndex)

end OMA.R_OeisA212844_conjecture_R1_H1_R1_H2_R1_H2_R2

