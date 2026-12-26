import OMAReductions.R_oeis_a066426_R1

-- Reduction oeis-a066426.R1.H1.R1 of step oeis-a066426.R1.H1
-- Credit: @AvPrince26
-- Source: https://oeis.org/A066426
-- Parent: https://github.com/lefttosolve2/open-math-agents/pull/131949
-- The odd prime powers and the entire p = 3 case are impossible.
-- In the other cases S is the prime support of the odd argument n.
-- Put A = rad(n), T = phi(A), u = n/A, d = p^(a-1).
-- The shift gives d | 2*A-3*T and determines u and p from S,d.
-- Each next prime has a bound depending only on the prefix and
-- the number of primes still to choose. Both tests remain open.
-- The support comparison and the product estimates reuse arguments
-- from my earlier work on A318988 (PRs 374139, 374555, 374726).

namespace OMA.R_oeis_a066426_R1_H1_R1

-- k = 2*p^a, n = k+3.
def H1 : Prop :=
  ∀ (S : Finset ℕ) (d : ℕ),
    let A := ∏ q ∈ S, q
    let T := ∏ q ∈ S, (q-1)
    let u := (2*d-1)/(A-2*T)
    let n := u*A
    let p := (n-3)/(2*d)
    7 ≤ S.card → 2*T < A → 0 < d → d ∣ 2*A-3*T →
    p.Prime → p%4 = 3 → 7 ≤ p → Odd n → ¬ 3 ∣ n →
    S = n.primeFactors → u ∣ p+3 → (d = 1 → u = 1) →
    n = 2*d*p+3 → 2^S.card ∣ u*T →
    (∀ z ∈ S,
      let P := S.filter (· < z)
      let B := ∏ q ∈ P, q
      let V := ∏ q ∈ P, (q-1)
      let r := (S.filter (z ≤ ·)).card
      (B < 2*V ∧ z ≤ 2*r*B) ∨ (2*V < B ∧ p ≤ 3*B ∧ z ≤ 6*(r+1)*B*B)) →
    ∀ b : ℕ, b ≤ d → d ≠ p^b

-- k+3 = 2*p^a, n = k.
def H2 : Prop :=
  ∀ (S : Finset ℕ) (d : ℕ),
    let A := ∏ q ∈ S, q
    let T := ∏ q ∈ S, (q-1)
    let u := (2*d+1)/(A-2*T)
    let n := u*A
    let p := (n+3)/(2*d)
    7 ≤ S.card → 2*T < A → 0 < d → d ∣ 2*A-3*T →
    p.Prime → p%4 = 3 → 7 ≤ p → Odd n → ¬ 3 ∣ n →
    S = n.primeFactors → u ∣ p+3 → (d = 1 → u = 1) →
    n+3 = 2*d*p → 2^S.card ∣ u*T →
    (∀ z ∈ S,
      let P := S.filter (· < z)
      let B := ∏ q ∈ P, q
      let V := ∏ q ∈ P, (q-1)
      let r := (S.filter (z ≤ ·)).card
      (B < 2*V ∧ z ≤ 2*r*B) ∨ (2*V < B ∧ p ≤ 3*B ∧ z ≤ 6*(r+1)*B*B)) →
    ∀ b : ℕ, b ≤ d → d ≠ p^b

open Nat Finset

lemma density {n r : ℕ} (hn : 0 < n) (hr : r ∈ n.primeFactors) :
    r * n.totient ≤ (r - 1) * n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hr
    obtain ⟨m, rfl⟩ := hd
    have hm : 0 < m := Nat.pos_of_mul_pos_left hn
    rw [mul_left_comm (r - 1) r m]
    refine Nat.mul_le_mul_left r ?_
    by_cases h : r ∣ m
    · rw [Nat.totient_mul_of_prime_of_dvd hp h]
      have hlt : m < r * m := by
        have := Nat.mul_le_mul_right m hp.two_le
        omega
      exact ih m hlt hm (Nat.mem_primeFactors.mpr ⟨hp, h, hm.ne'⟩)
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp h]
      exact Nat.mul_le_mul_left (r - 1) (Nat.totient_le m)

lemma rad_mod {n : ℕ} (hn : 0 < n) (h3 : n % 3 = 2)
    (free : ∀ q ∈ n.primeFactors, ¬ q^2 ∣ n) (ht : ¬ 3 ∣ n.totient) :
    n.totient % 3 = 1 := by
  have sq : Squarefree n := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro q hq hd
    have dq : q ∣ n := (Nat.dvd_mul_right q q).trans hd
    apply free q ((Nat.mem_primeFactors_of_ne_zero hn.ne').mpr ⟨hq, dq⟩)
    rwa [pow_two]
  have each (q : ℕ) (hq : q ∈ n.primeFactors) : (q-1) % 3 = 1 := by
    have dq := Nat.dvd_of_mem_primeFactors hq
    have dt := Nat.totient_dvd_of_dvd dq
    rw [Nat.totient_prime (Nat.prime_of_mem_primeFactors hq)] at dt
    have nq : ¬ 3 ∣ q := by
      intro hq3
      have := hq3.trans dq
      omega
    have nq1 : ¬ 3 ∣ q-1 := fun d => ht (d.trans dt)
    omega
  have prod1 (S : Finset ℕ) :
      (∀ q ∈ S, (q-1) % 3 = 1) → (∏ q ∈ S, (q-1)) % 3 = 1 := by
    induction S using Finset.induction_on with
    | empty =>
      intro _
      rw [prod_empty, Nat.mod_eq_of_lt (by decide : 1 < 3)]
    | @insert q S hq ih =>
      intro h
      have hq1 := h q (mem_insert_self _ _)
      have hs := ih (fun r hr => h r (mem_insert_of_mem hr))
      rw [prod_insert hq, Nat.mul_mod, hq1, hs, one_mul, Nat.mod_eq_of_lt (by decide : 1 < 3)]
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree sq,
    Nat.div_self hn, one_mul]
  exact prod1 n.primeFactors each

lemma missing (U : Finset ℕ) (z : ℕ) (h : ∀ p ∈ U, z ≤ p) :
    z * (∏ p ∈ U, p) ≤ z * (∏ p ∈ U, (p - 1)) + U.card * (∏ p ∈ U, p) := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a U ha ih =>
    have hz := h a (Finset.mem_insert_self a U)
    have hi := ih (fun p hp => h p (Finset.mem_insert_of_mem hp))
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    let A := ∏ p ∈ U, p
    let B := ∏ p ∈ U, (p - 1)
    calc
      z * (a * A) = a * (z * A) := mul_left_comm _ _ _
      _ ≤ (a - 1 + 1) * (z * A) :=
        Nat.mul_le_mul_right _ (show a ≤ a - 1 + 1 by omega)
      _ = (a - 1) * (z * A) + z * A := by ring
      _ ≤ (a - 1) * (z * B + U.card * A) + a * A :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hi) (Nat.mul_le_mul_right _ hz)
      _ = z * ((a - 1) * B) + ((a - 1) * (U.card * A) + a * A) := by ring
      _ ≤ z * ((a - 1) * B) + (a * (U.card * A) + a * A) :=
        Nat.add_le_add le_rfl (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.sub_le a 1)) le_rfl)
      _ = z * ((a - 1) * B) + (U.card + 1) * (a * A) := by ring

lemma below (U : Finset ℕ) : (∏ p ∈ U, (p - 1)) ≤ ∏ p ∈ U, p :=
  Finset.prod_le_prod' (fun p _ => Nat.sub_le p 1)

-- Estimate the loss of density from primes at least z, using integers only.
lemma cut_bound (a z r : ℕ) (h : (a.primeFactors.filter (z ≤ ·)).card ≤ r) :
    let P := a.primeFactors.filter (· < z)
    let A := ∏ p ∈ P, p
    let T := ∏ p ∈ P, (p-1)
    z * (a*T) ≤ z * (A*a.totient) + r * (a*A) ∧ A*a.totient ≤ a*T := by
  intro P A T
  let U := a.primeFactors.filter (z ≤ ·)
  let M := ∏ p ∈ U, p
  let N := ∏ p ∈ U, (p-1)
  have hM : 0 < M := Finset.prod_pos fun p hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
  have split : a.primeFactors = P ∪ U := by
    ext p
    simp only [P, U, mem_union, mem_filter]
    constructor
    · intro hp
      exact (lt_or_ge p z).elim (fun h => Or.inl ⟨hp,h⟩) (fun h => Or.inr ⟨hp,h⟩)
    · exact fun h => h.elim And.left And.left
  have dis : Disjoint P U := by
    rw [Finset.disjoint_left]
    exact fun p hp hq => (not_lt.mpr (mem_filter.mp hq).2) (mem_filter.mp hp).2
  have e := Nat.totient_mul_prod_primeFactors a
  rw [split, Finset.prod_union dis, Finset.prod_union dis] at e
  have cross : A * a.totient * M = a * T * N := by
    change a.totient * (A*M) = a * (T*N) at e
    rw [mul_comm A, mul_assoc a.totient, e, mul_assoc]
  have sub : T ≤ A := below P
  have lb : N ≤ M := below U
  have loss : z*M ≤ z*N + r*M :=
    (missing U z (fun _ hp => (mem_filter.mp hp).2)).trans
      (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right M h))
  constructor
  · apply Nat.le_of_mul_le_mul_right _ hM
    calc
      _ = a*T*(z*M) := by ring
      _ ≤ a*T*(z*N + r*M) := Nat.mul_le_mul_left _ loss
      _ = z * (a*T*N) + r * (a*T) * M := by ring
      _ ≤ z * (A*a.totient*M) + r * (a*A) * M := by
        rw [cross]
        exact Nat.add_le_add (Nat.le_refl _)
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left r (Nat.mul_le_mul_left a sub)))
      _ = _ := by ring
  · apply Nat.le_of_mul_le_mul_right _ hM
    rw [cross]
    exact Nat.mul_le_mul_left _ lb

lemma above_half {w : ℕ} (hw : 5 < w) (ho : Odd w) (h3 : ¬ 3 ∣ w)
    (ht : 2*w.totient = w+1) (h8 : ¬ 8 ∣ w.totient) : False := by
  have hc : (w.primeFactors.erase 2).card ≤ 2 := by
    by_contra hn
    have d : 2^3 ∣ w.totient := (pow_dvd_pow 2 (show 3 ≤ (w.primeFactors.erase 2).card
      by omega)).trans (OMA.R_oeis_a066426_R1.two_pow_dvd_totient w)
    exact h8 d
  have count : (w.primeFactors.filter (5 ≤ ·)).card ≤ 2 := by
    refine (Finset.card_le_card ?_).trans hc
    intro p hp
    obtain ⟨hm, hl⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_erase.mpr ⟨by omega, hm⟩
  have small : w.primeFactors.filter (· < 5) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro p hp hl
    have pr := Nat.prime_of_mem_primeFactors hp
    have dv := Nat.dvd_of_mem_primeFactors hp
    have few : ∀ i : Fin 5, i.val.Prime → i.val = 2 ∨ i.val = 3 := by decide
    rcases (show p = 2 ∨ p = 3 from few ⟨p, hl⟩ pr) with rfl | rfl
    · rw [Nat.odd_iff] at ho
      omega
    · exact h3 dv
  have bound := (cut_bound w 5 2 count).1
  simp only [small, Finset.prod_empty, mul_one, one_mul] at bound
  omega

lemma below_half {w : ℕ} (hw : 0 < w) (h3 : w%3 = 2)
    (ht : 2*w.totient+1 = w) : False := by
  have free : ∀ q ∈ w.primeFactors, ¬ q^2 ∣ w := by
    intro q hq hs
    have pr := Nat.prime_of_mem_primeFactors hq
    have dw := Nat.dvd_of_mem_primeFactors hq
    have dt := Nat.totient_dvd_of_dvd hs
    rw [show (2 : ℕ) = 1+1 by rfl, Nat.totient_prime_pow_succ pr, pow_one] at dt
    have dq : q ∣ 2*w.totient :=
      dvd_mul_of_dvd_right ((dvd_mul_right q (q-1)).trans dt) 2
    rw [← ht] at dw
    exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 1) pr.one_lt
      ((Nat.dvd_add_right dq).mp dw)
  have hm := rad_mod hw h3 free (by omega)
  omega

lemma three_case {n b : ℕ} (hn : 3 ≤ n)
    (e : (n = 2*3^(b+1)+3 ∧ n.totient = 3^b*(3-1)+2) ∨
         (n+3 = 2*3^(b+1) ∧ n.totient+2 = 3^b*(3-1))) : False := by
  cases b with
  | zero =>
    change (n = 9 ∧ n.totient = 4) ∨ (n+3 = 6 ∧ n.totient+2 = 2) at e
    rcases e with ⟨h, ht⟩ | ⟨h, ht⟩
    · have h9 : (9 : ℕ).totient = 6 := Nat.totient_prime_pow_succ Nat.prime_three 1
      rw [show n = 9 by omega, h9] at ht
      omega
    · rw [show n = 3 by omega, Nat.totient_prime Nat.prime_three] at ht
      omega
  | succ b =>
    change (n = 2*3^(b+1+1)+3 ∧ n.totient = 3^(b+1)*(3-1)+2) ∨
           (n+3 = 2*3^(b+1+1) ∧ n.totient+2 = 3^(b+1)*(3-1)) at e
    rw [pow_succ (3 : ℕ) (b+1)] at e
    have hd : 3 ∣ (3 : ℕ)^(b+1) := by rw [pow_succ]; omega
    let w := n / 3
    have hw : n = 3*w := by dsimp [w]; omega
    have h3 : ¬ 3 ∣ w := by omega
    have hc : Nat.Coprime 3 w := Nat.prime_three.coprime_iff_not_dvd.mpr h3
    have ht : n.totient = 2*w.totient := by
      rw [hw, Nat.totient_mul hc, Nat.totient_prime Nat.prime_three]
    rcases e with ⟨he, he'⟩ | ⟨he, he'⟩
    · have hm (i : ℕ) : (3 : ℕ)^i % 8 = 1 ∨ (3 : ℕ)^i % 8 = 3 := by
        induction i with
        | zero => decide
        | succ i ih => rw [pow_succ]; omega
      have := hm (b+1)
      exact above_half (w := w) (by omega) (Nat.odd_iff.mpr (by omega))
        h3 (by omega) (by omega)
    · exact below_half (w := w) (by omega) (by omega) (by omega)

lemma odd_cases {k p a : ℕ} (hk : 3 ≤ k) (hp : p.Prime) (hm : p%4 = 3)
    (e : k = p^a ∨ 3+k = p^a) : (3+k).totient ≠ 2 + k.totient := by
  have op : Odd p := Nat.odd_iff.mpr (by omega)
  have oddpow : p^a % 2 = 1 := Nat.odd_iff.mp op.pow
  have lower : 2*p^a ≤ 3*(p^a).totient := by
    cases a with
    | zero =>
      rw [pow_zero] at e
      omega
    | succ a =>
      rw [Nat.totient_prime_pow_succ hp, pow_succ, mul_left_comm 2, mul_left_comm 3]
      exact Nat.mul_le_mul_left _ (by omega)
  have half (n : ℕ) (hn : 0 < n) (hd : 2 ∣ n) : 2*n.totient ≤ n := by
    have h := density hn (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hn.ne'⟩)
    rw [show (2 : ℕ)-1 = 1 by decide, one_mul] at h
    exact h
  intro he
  rcases e with h | h
  · rw [← h] at oddpow lower
    have := half (3+k) (by omega) (by omega)
    omega
  · rw [← h] at oddpow lower
    have := half k (by omega) (by omega)
    omega

lemma reduce_even {k p a : ℕ} (hk : 3 ≤ k) (hp : p.Prime) (hm : p%4 = 3)
    (e : k = 2*p^a ∨ 3+k = 2*p^a) (eq : (3+k).totient = 2 + k.totient) :
    ∃ n b : ℕ, Odd n ∧ 3 ≤ n ∧
      ((n = 2*p^(b+1)+3 ∧ n.totient = p^b*(p-1)+2) ∨
       (n+3 = 2*p^(b+1) ∧ n.totient+2 = p^b*(p-1))) := by
  cases a with
  | zero =>
    rw [pow_zero] at e
    omega
  | succ b =>
    change k = 2*p^(b+1) ∨ 3+k = 2*p^(b+1) at e
    have ho : Odd p := Nat.odd_iff.mpr (by omega)
    have hu : Odd (p^(b+1)) := ho.pow (n := b+1)
    have ht : (2*p^(b+1)).totient = p^b*(p-1) := by
      rw [Nat.totient_two_mul_of_odd hu, Nat.totient_prime_pow_succ hp b]
    rcases e with he | he
    · refine ⟨3+k, b, Nat.odd_iff.mpr (by omega), by omega, Or.inl ⟨by omega, ?_⟩⟩
      have htk : k.totient = p^b*(p-1) := by rw [he, ht]
      rw [eq, htk, Nat.add_comm]
    · refine ⟨k, b, Nat.odd_iff.mpr (by omega), hk, Or.inr ⟨by omega, ?_⟩⟩
      rw [he, ht] at eq
      rw [Nat.add_comm]
      exact eq.symm

lemma balance {n p b : ℕ} (hp : p.Prime)
    (e : (n = 2*p^(b+1)+3 ∧ n.totient = p^b*(p-1)+2) ∨
         (n+3 = 2*p^(b+1) ∧ n.totient+2 = p^b*(p-1))) :
    (2*p*n.totient = (p-1)*n+(p+3) ∧ n = 2*p^(b+1)+3) ∨
    (2*p*n.totient+(p+3) = (p-1)*n ∧ n+3 = 2*p^(b+1)) := by
  have hp0 := hp.pos
  rcases e with ⟨hn, ht⟩ | ⟨hn, ht⟩
  · refine Or.inl ⟨?_, hn⟩
    have h : 2*p*n.totient = (p-1)*(2*p^(b+1)) + 4*p := by
      rw [ht, pow_succ]
      ring
    rw [h, hn, Nat.mul_add (p-1) (2*p^(b+1)) 3]
    omega
  · refine Or.inr ⟨?_, hn⟩
    have h : 2*p*(n.totient+2) = (p-1)*(n+3) := by
      rw [ht, hn, pow_succ]
      ring
    rw [Nat.mul_add (2*p) n.totient 2, Nat.mul_add (p-1) n 3] at h
    omega

lemma repeated_part {n p : ℕ}
    (e : 2*p*n.totient = (p-1)*n+(p+3) ∨ 2*p*n.totient+(p+3) = (p-1)*n) :
    n / (∏ q ∈ n.primeFactors, q) ∣ p+3 ∧ Nat.gcd n n.totient ∣ p+3 := by
  have hg : Nat.gcd n n.totient ∣ p+3 := by
    have a := dvd_mul_of_dvd_right (Nat.gcd_dvd_right n n.totient) (2*p)
    have b := dvd_mul_of_dvd_right (Nat.gcd_dvd_left n n.totient) (p-1)
    rcases e with h | h
    · rw [h] at a
      exact (Nat.dvd_add_right b).mp a
    · rw [← h] at b
      exact (Nat.dvd_add_right a).mp b
  refine ⟨dvd_trans (Nat.dvd_gcd ?_ ?_) hg, hg⟩
  · exact ⟨∏ q ∈ n.primeFactors, q, (Nat.div_mul_cancel (Nat.prod_primeFactors_dvd n)).symm⟩
  · exact ⟨∏ q ∈ n.primeFactors, (q-1), Nat.totient_eq_div_primeFactors_mul n⟩

lemma shrink_p {n t p A T : ℕ} (hn : 0 < n) (hp : p ≤ n) (h3 : 3 ≤ n)
    (e : 2*p*t+(p+3) ≥ (p-1)*n) (lo : 3 ≤ p) (cut : A*t ≤ n*T)
    (d : 2*T < A) : p ≤ 3*A := by
  have ds : 2*T+1 ≤ A := d
  have hcut : 2*A*t+n ≤ n*A := by
    linarith only [cut, Nat.mul_le_mul_left n ds]
  have hp1 : 1 ≤ p := by linarith only [lo]
  have add : (p-1)*n+n = p*n := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hp1]
  have he : p*n ≤ 2*p*t+(p+3)+n := by
    linarith only [e, add]
  have size : n+p+3 ≤ 3*n := by linarith only [hp, h3]
  have bound : p*n ≤ 3*A*n := by
    linarith only [Nat.mul_le_mul_left p hcut, Nat.mul_le_mul_left A he,
      Nat.mul_le_mul_left A size]
  exact Nat.le_of_mul_le_mul_right bound hn

lemma shrink_z {n t p z r A T : ℕ} (hn : 0 < n) (hz : z ≤ n)
    (lo : 3 ≤ p) (hp : p ≤ 3*A)
    (eq : 2*p*t ≤ (p-1)*n+(p+3)) (rev : (p-1)*n ≤ 2*p*t+(p+3))
    (c1 : z*(n*T) ≤ z*(A*t)+r*(n*A)) (c2 : A*t ≤ n*T)
    (ne : 2*p*T ≠ (p-1)*A) : z ≤ 6*(r+1)*A*A := by
  have hp3 : p+3 ≤ 6*A := by linarith only [lo, hp]
  have hp2 : 2*p ≤ 6*A := by linarith only [hp]
  rcases lt_or_gt_of_ne ne with hl | hr
  · have gap : 2*p*T+1 ≤ (p-1)*A := Nat.succ_le_of_lt hl
    have bound : n ≤ A*(p+3) := by
      linarith only [Nat.mul_le_mul_left n gap, Nat.mul_le_mul_left A rev,
        Nat.mul_le_mul_left (2*p) c2]
    linarith only [hz, bound, Nat.mul_le_mul_left A hp3, Nat.zero_le (r*A*A)]
  · have gap : (p-1)*A+1 ≤ 2*p*T := Nat.succ_le_of_lt hr
    have bound : n*z ≤ z*A*(p+3)+2*p*r*(n*A) := by
      linarith only [Nat.mul_le_mul_left (z*n) gap, Nat.mul_le_mul_left (2*p) c1,
        Nat.mul_le_mul_left (z*A) eq]
    apply Nat.le_of_mul_le_mul_left _ hn
    linarith only [bound, Nat.mul_le_mul_left (A*(p+3)) hz,
      Nat.mul_le_mul_left (n*A) hp3, Nat.mul_le_mul_left (r*(n*A)) hp2]

lemma separation {P : Finset ℕ} {p : ℕ} (hm : p % 4 = 3)
    (ho : ∀ q ∈ P, Odd q) :
    let A := ∏ q ∈ P, q
    let T := ∏ q ∈ P, (q - 1)
    A ≠ 2 * T ∧ 2 * p * T ≠ (p - 1) * A := by
  dsimp only
  have hA : Odd (∏ q ∈ P, q) := by
    revert ho
    induction P using Finset.induction_on with
    | empty => exact fun _ => ⟨0, by simp⟩
    | @insert q S hq ih =>
      intro h
      rw [Finset.prod_insert hq]
      exact (h q (Finset.mem_insert_self q S)).mul
        (ih fun r hr => h r (Finset.mem_insert_of_mem hr))
  constructor
  · obtain ⟨a, ha⟩ := hA
    rw [ha]
    omega
  · rcases P.eq_empty_or_nonempty with hP | ⟨q, hq⟩
    · subst P
      simp only [Finset.prod_empty, mul_one]
      omega
    · have hq2 : 2 ∣ q - 1 := by
        obtain ⟨b, hb⟩ := ho q hq
        exact ⟨b, by omega⟩
      obtain ⟨t, ht⟩ := hq2.trans (Finset.dvd_prod_of_mem (fun r : ℕ => r - 1) hq)
      obtain ⟨a, ha⟩ := hA
      have hp : p - 1 = 4 * (p / 4) + 2 := by omega
      intro he
      rw [ht, ha, hp] at he
      have hbad : 4 * (p * t) = 4 * (2 * (p / 4) * a + p / 4 + a) + 2 := by
        calc
          4 * (p * t) = 2 * p * (2 * t) := by ring
          _ = (4 * (p / 4) + 2) * (2 * a + 1) := he
          _ = _ := by ring
      omega

-- A prefix can lie on either side of one half. Below it, p itself is
-- bounded by the prefix. This removes p from the branching bound.
lemma branch {n p : ℕ} (hm : p%4 = 3) (lo : 3 ≤ p) (pn : p ≤ n)
    (ho : Odd n) (half : 2*n.totient < n)
    (e : 2*p*n.totient = (p-1)*n+(p+3) ∨ 2*p*n.totient+(p+3) = (p-1)*n) :
    ∀ z ∈ n.primeFactors,
      let P := n.primeFactors.filter (· < z)
      let A := ∏ q ∈ P, q
      let T := ∏ q ∈ P, (q-1)
      let r := (n.primeFactors.filter (z ≤ ·)).card
      (A < 2*T ∧ z ≤ 2*r*A) ∨ (2*T < A ∧ p ≤ 3*A ∧ z ≤ 6*(r+1)*A*A) := by
  intro z hz P A T r
  have hn : 0 < n := by omega
  have sub (q : ℕ) (h : q ∈ P) : Odd q := by
    have d := Nat.dvd_of_mem_primeFactors (mem_filter.mp h).1
    have h2 : ¬ 2 ∣ q := fun c => (show ¬ 2 ∣ n by rw [Nat.odd_iff] at ho; omega) (c.trans d)
    rw [Nat.odd_iff]
    omega
  have zn := Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors hz)
  have f : 2*p*n.totient ≤ (p-1)*n+(p+3) := by omega
  have g : (p-1)*n ≤ 2*p*n.totient+(p+3) := by omega
  obtain ⟨ne,neq⟩ := separation hm sub
  obtain ⟨c1,c2⟩ := cut_bound n z r le_rfl
  change z*(n*T) ≤ z*(A*n.totient)+r*(n*A) at c1
  change A*n.totient ≤ n*T at c2
  rcases lt_or_gt_of_ne ne with lt | gt
  · have step : A+1 ≤ 2*T := lt
    refine Or.inl ⟨lt, Nat.le_of_mul_le_mul_left ?_ hn⟩
    linarith only [Nat.mul_le_mul_left (z*n) step, c1, Nat.mul_le_mul_left (z*A) half.le]
  · have hp := shrink_p hn pn (lo.trans pn) g lo c2 gt
    exact .inr ⟨gt,hp,shrink_z hn zn lo hp f g c1 c2 neq⟩

lemma power_divisor {p A T u d : ℕ} (_ht : 2*T < A)
    (e : (u*A = 2*d*p+3 ∧ u*T = d*(p-1)+2) ∨
      (u*A+3 = 2*d*p ∧ u*T+2 = d*(p-1))) (_hp : 3 ≤ p) :
    d ∣ 2*A-3*T := by
  have dl : d ∣ 2*d*p*T := ⟨2*p*T, by ac_rfl⟩
  have dr : d ∣ d*(p-1)*A := ⟨(p-1)*A, by ac_rfl⟩
  have bal : u*A*T = u*T*A := by ac_rfl
  rcases e with ⟨ea, et⟩ | ⟨ea, et⟩
  · have l : u*A*T = 2*d*p*T + 3*T := by rw [ea, Nat.add_mul]
    have r : u*T*A = d*(p-1)*A + 2*A := by rw [et, Nat.add_mul]
    rw [show 2*A-3*T = 2*d*p*T - d*(p-1)*A by omega]
    exact Nat.dvd_sub dl dr
  · have l : u*A*T + 3*T = 2*d*p*T := by rw [← Nat.add_mul, ea]
    have r : u*T*A + 2*A = d*(p-1)*A := by rw [← Nat.add_mul, et]
    rw [show 2*A-3*T = d*(p-1)*A - 2*d*p*T by omega]
    exact Nat.dvd_sub dr dl

lemma recover {A T u d p : ℕ} (ht : 2*T < A) (dp : 0 < d) (hp : 3 ≤ p)
    (e : (u*A = 2*d*p+3 ∧ u*T = d*(p-1)+2) ∨
      (u*A+3 = 2*d*p ∧ u*T+2 = d*(p-1))) :
    d ∣ 2*A-3*T ∧
    ((u = (2*d-1)/(A-2*T) ∧ p = (u*A-3)/(2*d) ∧ u*A = 2*d*p+3) ∨
     (u = (2*d+1)/(A-2*T) ∧ p = (u*A+3)/(2*d) ∧ u*A+3 = 2*d*p)) := by
  have pos := Nat.sub_pos_of_lt ht
  have step : d*(p-1)+d = d*p := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  have split : u*(A-2*T) = u*A-2*(u*T) := by
    rw [Nat.mul_sub, Nat.mul_left_comm u 2]
  refine ⟨power_divisor ht e hp, ?_⟩
  have dbl : 2*d*p = 2*(d*p) := Nat.mul_assoc 2 d p
  rcases e with ⟨a,t⟩ | ⟨a,t⟩
  · have eq : 2*d-1 = u*(A-2*T) := by omega
    refine .inl ⟨?_,?_,a⟩
    · rw [eq, Nat.mul_div_cancel _ pos]
    · rw [a, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by omega)]
  · have eq : 2*d+1 = u*(A-2*T) := by omega
    refine .inr ⟨?_,?_,a⟩
    · rw [eq, Nat.mul_div_cancel _ pos]
    · rw [a, Nat.mul_div_cancel_left _ (by omega)]

lemma seven {n : ℕ} (_hn : 0 < n) (ho : Odd n) (h3 : ¬ 3 ∣ n)
    (ht : 2*n.totient < n) : 7 ≤ n.primeFactors.card := by
  -- The product comparison from the A318988 odd totient bound.
  have exchange (A B : Finset ℕ) (hc : A.card ≤ B.card)
      (hab : ∀ a ∈ A, a ∉ B → ∀ b ∈ B, b ∉ A → a*(b-1) ≤ (a-1)*b) :
      (∏ a ∈ A, a) * (∏ b ∈ B, (b-1)) ≤
        (∏ a ∈ A, (a-1)) * (∏ b ∈ B, b) := by
    induction A using Finset.induction_on generalizing B with
    | empty =>
      simp only [prod_empty, one_mul]
      exact Finset.prod_le_prod' (fun b _ => Nat.sub_le b 1)
    | @insert a A ha ih =>
      rw [card_insert_of_notMem ha] at hc
      obtain ⟨b, hb, hbA, haB, hp⟩ :
          ∃ b ∈ B, b ∉ A ∧ a ∉ B.erase b ∧ a*(b-1) ≤ (a-1)*b := by
        by_cases h : a ∈ B
        · exact ⟨a, h, ha, notMem_erase _ _, (mul_comm _ _).le⟩
        obtain ⟨b, hb, hba⟩ := Finset.not_subset.mp
          (show ¬ B ⊆ A from fun hh => (by have := card_le_card hh; omega))
        exact ⟨b, hb, hba, fun e => h (mem_of_mem_erase e),
          hab a (mem_insert_self _ _) h b hb (by simp [hba, show b ≠ a by rintro rfl; contradiction])⟩
      have e := ih (B.erase b) (by rw [card_erase_of_mem hb]; omega) (by
        intro i hi hin j hj hjn
        apply hab i (mem_insert_of_mem hi) _ j (mem_of_mem_erase hj)
        · exact fun h => (mem_insert.mp h).elim (fun u => haB (u ▸ hj)) hjn
        · exact fun h => hin (mem_erase.mpr ⟨by rintro rfl; exact hbA hi, h⟩))
      rw [prod_insert ha, prod_insert ha,
        ← mul_prod_erase B (fun q : ℕ => q-1) hb, ← mul_prod_erase B (fun q : ℕ => q) hb]
      simpa only [mul_assoc, mul_comm, mul_left_comm] using Nat.mul_le_mul hp e
  let S : Finset ℕ := {5,7,11,13,17,19}
  have large (p : ℕ) (hp : p ∈ n.primeFactors) (hout : p ∉ S) : 20 ≤ p := by
    have hd := Nat.dvd_of_mem_primeFactors hp
    have h2 : p ≠ 2 := by
      rintro rfl
      obtain ⟨k, hk⟩ := ho
      omega
    have ne3 : p ≠ 3 := by rintro rfl; exact h3 hd
    by_contra! hlt
    have e : ∀ z : Fin 20, z.val.Prime → z.val ≠ 2 → z.val ≠ 3 → z.val ∈ S := by decide
    exact hout (e ⟨p,hlt⟩ (Nat.prime_of_mem_primeFactors hp) h2 ne3)
  by_contra! hc
  have v := exchange n.primeFactors S (by rw [show S.card = 6 by decide]; omega) (by
    intro p hp hout q hq _
    have hp' := large p hp hout
    have hq' : 0 < q ∧ q ≤ 19 := by simp [S] at hq; omega
    have eq : p * (q-1) + p = (p-1) * q + q := by
      rw [← Nat.mul_succ, ← Nat.succ_mul,
        show (q-1).succ = q by omega, show (p-1).succ = p by omega]
    omega)
  have hprod : (∏ p ∈ S, p) ≤ 2 * ∏ p ∈ S, (p-1) := by decide
  have hpos : 0 < ∏ p ∈ S, (p-1) := by decide
  have e : (∏ p ∈ n.primeFactors, p) ≤ 2 * ∏ p ∈ n.primeFactors, (p-1) := by
    apply Nat.le_of_mul_le_mul_right _ hpos
    refine v.trans ?_
    rw [mul_assoc 2, mul_left_comm 2]
    exact Nat.mul_le_mul_left _ hprod
  have bound := Nat.mul_le_mul_left (n / ∏ p ∈ n.primeFactors, p) e
  rw [Nat.div_mul_cancel (Nat.prod_primeFactors_dvd n), mul_left_comm _ 2,
    ← Nat.totient_eq_div_primeFactors_mul] at bound
  exact (not_lt_of_ge bound) ht

lemma facts {n p b : ℕ} (hp : p.Prime) (lo : 7 ≤ p)
    (e : (n = 2*p^(b+1)+3 ∧ n.totient = p^b*(p-1)+2) ∨
         (n+3 = 2*p^(b+1) ∧ n.totient+2 = p^b*(p-1))) :
    p ≤ n ∧ ¬ 3 ∣ n ∧ 2*n.totient < n ∧ b ≤ p^b := by
  have pos := pow_pos hp.pos b
  have dp : p ≤ p^b*p := Nat.le_mul_of_pos_left _ pos
  have sum : p^b*(p-1) + p^b = p^b*p := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.pos]
  have np : ¬ 3 ∣ p := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h | h <;> omega
  have nt : ¬ 3 ∣ 2*p^(b+1) := by
    intro h
    exact np (Nat.prime_three.dvd_of_dvd_pow
      ((Nat.prime_three.dvd_mul.mp h).resolve_left (by decide)))
  have nd : ¬ 3 ∣ n := by omega
  have lb (i : ℕ) : i < p^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ]
      have := Nat.mul_le_mul_left (p^i) lo
      omega
  rw [pow_succ] at e
  exact ⟨by omega, nd, by omega, (lb b).le⟩

lemma no_repeat {u A T p d : ℕ} (_ht : 2*T < A) (nd : ¬ 3 ∣ u*A)
    (e : (u*A = 2*d*p+3 ∧ u*T = d*(p-1)+2) ∨
      (u*A+3 = 2*d*p ∧ u*T+2 = d*(p-1))) (lo : 7 ≤ p) (h : d = 1) : u = 1 := by
  subst d
  have e1 : u*(A-2*T) = u*A-2*(u*T) := by rw [Nat.mul_sub, Nat.mul_left_comm u 2]
  have e2 : u*(A-2*T) = 1 ∨ u*(A-2*T) = 3 := by omega
  rcases e2 with h1 | h3
  · exact Nat.dvd_one.mp ⟨_,h1.symm⟩
  · rcases (Nat.dvd_prime Nat.prime_three).mp (show u ∣ 3 from ⟨_,h3.symm⟩) with h1 | h3'
    · exact h1
    · exact (nd (h3' ▸ (dvd_mul_right u A))).elim

set_option maxHeartbeats 550000 in
theorem main : H1 → H2 → OMA.R_oeis_a066426_R1.H1 := by
  intro plus minus k p a hk hp hm shapes eq
  rw [OMA.R_oeis_a066426_R1.phi3] at eq
  rcases (show (k = p^a ∨ 3+k = p^a) ∨ (k = 2*p^a ∨ 3+k = 2*p^a) by
    rcases shapes with h|h|h|h
    · exact .inl (.inl h)
    · exact .inr (.inl h)
    · exact .inl (.inr h)
    · exact .inr (.inr h)) with odd | ev
  · exact odd_cases hk hp hm odd eq
  obtain ⟨n,b,ho,hn,e⟩ := reduce_even hk hp hm ev eq
  by_cases three : p = 3
  · subst p
    exact three_case hn e
  have lo : 7 ≤ p := by omega
  obtain ⟨pn,nd,half,exponent⟩ := facts hp lo e
  have seven_primes := seven (by omega) ho nd half
  have bal : 2*p*n.totient = (p-1)*n+(p+3) ∨ 2*p*n.totient+(p+3) = (p-1)*n :=
    (balance hp e).imp And.left And.left
  have bd := branch hm (by omega) pn ho half bal
  have rep := (repeated_part bal).1
  let S := n.primeFactors
  let A := ∏ q ∈ S, q
  let T := ∏ q ∈ S, (q-1)
  let u := n/A
  let d := p^b
  have un : u*A = n := Nat.div_mul_cancel (Nat.prod_primeFactors_dvd n)
  have ut : u*T = n.totient := (Nat.totient_eq_div_primeFactors_mul n).symm
  have hpos : 0 < d := pow_pos hp.pos b
  have hlt : 2*T < A := by
    by_contra! h
    have le := Nat.mul_le_mul_left u h
    rw [un, Nat.mul_left_comm u 2, ut] at le
    exact (not_le_of_gt half) le
  have rel : (u*A = 2*d*p+3 ∧ u*T = d*(p-1)+2) ∨
      (u*A+3 = 2*d*p ∧ u*T+2 = d*(p-1)) := by
    rw [un, ut, Nat.mul_assoc 2 d p]
    unfold d
    rw [← pow_succ]
    exact e
  have one := no_repeat hlt (by rw [un]; exact nd) rel lo
  have twos : 2^S.card ∣ u*T := by
    have h := OMA.R_oeis_a066426_R1.two_pow_dvd_totient n
    have not_two : 2 ∉ n.primeFactors := by
      intro two
      have := Nat.dvd_of_mem_primeFactors two
      rw [Nat.odd_iff] at ho
      omega
    rw [Finset.erase_eq_of_notMem not_two] at h
    rw [ut]
    exact h
  obtain ⟨dv,recov⟩ := recover hlt hpos (by omega) rel
  rcases recov with ⟨eu,ep,en⟩ | ⟨eu,ep,en⟩
  · have h := plus S d seven_primes hlt hpos dv
    rw [← eu, ← ep] at h
    rw [un] at en h
    exact h hp hm lo ho nd rfl rep one en twos bd b exponent rfl
  · have h := minus S d seven_primes hlt hpos dv
    rw [← eu, ← ep] at h
    rw [un] at en h
    exact h hp hm lo ho nd rfl rep one en twos bd b exponent rfl

end OMA.R_oeis_a066426_R1_H1_R1
