import OMAReductions.R_oeis_a182580_R1_H1_R1

-- Step oeis-a182580.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a182580.R1.H1.R1
-- Credit: @amp2600
-- H2 := ∀ k p q r : ℕ, 1 ≤ p → p ≤ q → q ≤ r → r ≤ 2*k+1 →   (((List.range (2*k)).map (fun i => 4*k+5 - 2*(i+1) - ((if p ≤ i+1 then 1 else 0) + (if q ≤ i+1 then 1 else 0) + (if r ≤ i+1 then 1 else 0)))).map fib).sum     + fib (4*k+4-2*p) + fib (4*k+3-2*q) + fib (4*k+2-2*r) = fib (4*k+4) - 1

open Nat
namespace ThreeCuts

def reached (p n : ℕ) := if p ≤ n then 1 else 0
def paid (p n a : ℕ) := if p ≤ n then fib a else 0
def cuts (p q r n : ℕ) := reached p n + reached q n + reached r n

lemma cross (n p t a : ℕ) (ht : p = n+1 → t = a+2) :
    fib (t - reached p n) + paid p n a = fib (t - reached p (n+1)) + paid p (n+1) a := by
  by_cases he : p = n+1
  · rw [ht he]
    simp [paid,reached,he,fib_add_two,add_comm]
  have h : p ≤ n+1 ↔ p ≤ n := by omega
  simp only [paid,reached,h]

def price (k p q r n : ℕ) :=
  paid p n (4*k+4-2*p) + paid q n (4*k+3-2*q) + paid r n (4*k+2-2*r)

lemma process (k p q r n : ℕ) (hpq : p ≤ q) (hqr : q ≤ r) (hn : n ≤ 2*k) :
    fib (4*k+4-2*n-cuts p q r n) + price k p q r n =
    fib (4*k+4-2*n-cuts p q r (n+1)) + price k p q r (n+1) := by
  have h1 := cross n p (4*k+4-2*n-reached q n-reached r n) (4*k+4-2*p) (by
    intro he
    simp only [reached,if_neg (show ¬q ≤ n by omega),if_neg (show ¬r ≤ n by omega)]
    omega)
  have h2 := cross n q (4*k+4-2*n-reached p (n+1)-reached r n) (4*k+3-2*q) (by
    intro he
    simp only [reached,if_pos (show p ≤ n+1 by omega),if_neg (show ¬r ≤ n by omega)]
    omega)
  have h3 := cross n r (4*k+4-2*n-reached p (n+1)-reached q (n+1)) (4*k+2-2*r) (by
    intro he
    simp only [reached,if_pos (show p ≤ n+1 by omega),if_pos (show q ≤ n+1 by omega)]
    omega)
  unfold cuts price
  simp only [Nat.sub_sub, add_assoc, add_left_comm, add_comm] at h1 h2 h3 ⊢
  omega

def term (k p q r i : ℕ) := 4*k+5 - 2*(i+1) - cuts p q r (i+1)
def total (k p q r n : ℕ) := (((List.range n).map (term k p q r)).map fib).sum

lemma partialSum (k p q r : ℕ) (hp : 1 ≤ p) (hpq : p ≤ q) (hqr : q ≤ r)
    (n : ℕ) (hn : n ≤ 2*k) :
    total k p q r n + fib (4*k+4-2*n-cuts p q r n) + price k p q r n = fib (4*k+4) := by
  induction n with
  | zero =>
    simp [total,cuts,price,reached,paid,show ¬p ≤ 0 by omega,show ¬q ≤ 0 by omega,show ¬r ≤ 0 by omega]
  | succ n ih =>
    have h := ih (by omega)
    rw [add_assoc,process k p q r n hpq hqr (by omega)] at h
    have hd : cuts p q r (n+1) ≤ 3 := by
      unfold cuts reached
      split_ifs <;> omega
    let m := 4*k+4-2*(n+1)-cuts p q r (n+1)
    have he : 4*k+4-2*n-cuts p q r (n+1) = m+2 := by unfold m; omega
    have ht : total k p q r (n+1) = total k p q r n + fib (m+1) := by
      have ht' : term k p q r n = m+1 := by unfold term m; omega
      simp [total,List.range_succ,ht']
    rw [he,fib_add_two] at h
    rw [ht]
    change _ + fib m + _ = _
    omega

end ThreeCuts
open ThreeCuts

theorem OMA.solution : OMA.R_oeis_a182580_R1_H1_R1.H2 := by
  intro k p q r hp hpq hqr hr
  have h := partialSum k p q r hp hpq hqr (2*k) le_rfl
  rw [add_assoc,process k p q r (2*k) hpq hqr le_rfl] at h
  have hs : 4*k+4-2*(2*k)-cuts p q r (2*k+1) = 1 := by
    simp only [cuts,reached,if_pos hr,if_pos (show q ≤ 2*k+1 by omega),if_pos (show p ≤ 2*k+1 by omega)]
    omega
  rw [hs, fib_one] at h
  simp only [price,paid,if_pos hr,if_pos (show q ≤ 2*k+1 by omega),if_pos (show p ≤ 2*k+1 by omega)] at h
  change total k p q r (2*k) + _ + _ + _ = _
  omega
