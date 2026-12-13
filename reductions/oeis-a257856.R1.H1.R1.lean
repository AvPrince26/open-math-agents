import OMAReductions.R_oeis_a257856_R1

/-!
# Square shifts, prime endpoints and rank collisions

Credit: @AvPrince26
Source: https://oeis.org/A257856

A fixed list of scales cannot suffice. At each scale the root determines
the ratio by prime counting. A central binomial estimate turns this into
a quantitative sparsity bound and arbitrarily large missed inputs.

Work backwards from a square shift L = 4 t^2. Choose the last k with
a k ≤ π(p_k + L), or zero if none exists. The search stops at L since
π(p_k + L) ≤ k + L for positive k. At this last crossing the rank lies
in [a k, a k + a). For a prime endpoint, rank residue zero suffices.

H1 asks for growth in the count of prime endpoints. H2 bounds the
number of pairs whose ranks have equal residue. Cauchy-Schwarz then
forces every rank residue to occur. Both estimates remain open.
-/

namespace OMA.R_oeis_a257856_R1_H1_R1

open OMA.S_oeis_a257856 Finset Nat

theorem rank {i : ℕ} (hi : 0 < i) : primeCounting (prime i) = i := by
  unfold prime primeCounting primeCounting'
  rw [count_nth_succ_of_infinite infinite_setOfPred_prime]
  omega

theorem dyadic (s : ℕ) (hs : 1 ≤ s) :
    2 ^ (s+s) ≤ (s+s+1) * primeCounting (2 ^ (s+s+1)) := by
  let n := 2 ^ (s+s)
  have hn : 4 ≤ n := Nat.pow_le_pow_right (n := 2) (i := 2) (j := s+s) (by decide) (by omega)
  have hl : 2 ^ n ≤ centralBinom n := by
    have h := four_pow_lt_mul_centralBinom n hn
    rw [show 4 = (2 : ℕ) * 2 from rfl, mul_pow] at h
    exact le_of_lt ((Nat.mul_lt_mul_left (by positivity : 0 < 2 ^ n)).mp
      (h.trans_le (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le))))
  have hu : centralBinom n ≤ (2*n) ^ primeCounting (2*n) := by
    calc
      centralBinom n = ∏ p ∈ primesLE (2*n), p ^ (centralBinom n).factorization p := by
        rw [primesLE_eq_filter_range]
        refine (prod_pow_factorization_centralBinom n).symm.trans (Finset.prod_filter_of_ne ?_).symm
        intro p _ h
        by_contra hp
        exact h (by rw [factorization_eq_zero_of_not_prime _ hp, pow_zero])
      _ ≤ ∏ _p ∈ primesLE (2*n), (2*n) := by
        exact Finset.prod_le_prod' fun p _ => pow_factorization_choose_le (by omega)
      _ = _ := by rw [Finset.prod_const, primesLE_card_eq_primeCounting]
  have h := hl.trans hu
  rw [show 2*n = 2^(s+s+1) by simp only [n, pow_succ'], ← pow_mul] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

/-- At fixed scale and root the ratio is forced by the rank of the endpoint. -/
theorem sparse (A K R : ℕ) (hsize : A*K ≤ primeCounting (R^2))
    (S : Finset ℕ) (hs : ∀ a ∈ S, 1 < a ∧ a ≤ A ∧
        ∃ k, 0 < k ∧ k ≤ K ∧ IsSquare (prime (a*k) - prime k)) :
    S.card ≤ K*R := by
  let f : ℕ × ℕ → ℕ := fun x => primeCounting (prime x.1 + x.2*x.2) / x.1
  have sub : S ⊆ ((Icc 1 K) ×ˢ (Icc 1 R)).image f := by
    intro a ha
    obtain ⟨ha', haA, k, hk, hkK, r, hr⟩ := hs a ha
    have hlt : k < a*k := by simpa using Nat.mul_lt_mul_of_pos_right ha' hk
    have hp : prime k < prime (a*k) := Nat.nth_strictMono infinite_setOfPred_prime (by omega)
    have hle : prime (a*k) ≤ R^2 := by
      have hh := (Nat.mul_le_mul haA hkK).trans hsize
      exact Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count
        (p := Nat.Prime) (show a*k-1 < primeCounting (R^2) by omega))
    have hlo : 1 ≤ r := by
      by_contra! h
      rw [show r = 0 by omega, zero_mul] at hr
      omega
    have hhi : r ≤ R := by
      by_contra! h
      have h' : R*R < r*r := Nat.mul_self_lt_mul_self h
      rw [sq] at hle
      omega
    refine Finset.mem_image.mpr ⟨(k,r), Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hk,hkK⟩, Finset.mem_Icc.mpr ⟨hlo,hhi⟩⟩, ?_⟩
    change primeCounting (prime k + r*r) / k = a
    rw [show prime k + r*r = prime (a*k) by omega, rank (by omega), Nat.mul_div_cancel _ hk]
  exact (Finset.card_le_card sub).trans
    (Finset.card_image_le.trans (by simp only [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, le_refl]))

/-- Regardless of the cutoff K, there are arbitrarily large ratios
which cannot be reached at any scale from 1 through K. -/
theorem beyond_every_cutoff (B K : ℕ) :
    ∃ a : ℕ, B < a ∧ 1 < a ∧
      ∀ k : ℕ, 0 < k → k ≤ K → ¬ IsSquare (prime (a*k) - prime k) := by
  let C := B+K+2
  let u := 10*C*K+1
  let s := u+u
  let R := 2^(s+1)
  let A := B+1+K*R+1
  have hu : 1 ≤ u := by unfold u; omega
  have hs : 1 ≤ s := by unfold s; omega
  have hR : 0 < R := by unfold R; positivity
  have ha : A ≤ C*R := by
    have := Nat.mul_le_mul_left (B+2) hR
    unfold A C
    nlinarith
  have hu2 : 2*(s+s+1)*C*K ≤ 2^s := by
    have h1 : 2*(s+s+1) ≤ 10*u := by unfold s; omega
    calc
      _ ≤ 10*u*C*K := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
      _ = u*(10*C*K) := by ring
      _ ≤ u*u := Nat.mul_le_mul_left _ (by unfold u; omega)
      _ ≤ (2^u)*(2^u) := Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
      _ = 2^s := (pow_add 2 u u).symm
  have hsize : A*K ≤ primeCounting (R^2) := by
    have h1 : (s+s+1)*(A*K) ≤ 2^(s+s) := by
      calc
        _ ≤ (s+s+1)*(C*R*K) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ha)
        _ = 2*(s+s+1)*C*K * 2^s := by unfold R; rw [pow_succ]; ring
        _ ≤ 2^s*2^s := Nat.mul_le_mul_right _ hu2
        _ = 2^(s+s) := (pow_add 2 s s).symm
    have h2 := Nat.le_of_mul_le_mul_left (h1.trans (dyadic s hs)) (by omega)
    apply h2.trans
    apply monotone_primeCounting
    unfold R
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  by_contra! h
  have bound := sparse A K R hsize (Icc (B+2) A) (by
    intro a ha'
    obtain ⟨hl,hh⟩ := Finset.mem_Icc.mp ha'
    exact ⟨by omega,hh,h a (by omega) (by omega)⟩)
  rw [Nat.card_Icc] at bound
  unfold A at bound
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/reductions/oeis-a251360.R1.H1.R1.lean#L26-L35 (via LTS Wiki)
theorem primeCounting_add_le (x t : ℕ) :
    Nat.primeCounting (x + t) ≤ Nat.primeCounting x + t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h (a : ℕ) : Nat.primeCounting (a + 1) ≤ Nat.primeCounting a + 1 := by
      unfold Nat.primeCounting Nat.primeCounting'
      rw [Nat.count_succ]
      split <;> omega
    exact (h (x + t)).trans (Nat.add_le_add_right ih 1)

/-- At the last crossing the endpoint rank belongs to a block of a ranks. -/
theorem crossing {a L k : ℕ} (ha : 1 < a)
    (he : Nat.findGreatest (fun j => a*j ≤ primeCounting (prime j + L)) L = k)
    (hk : 2 ≤ k) :
    a*k ≤ primeCounting (prime k + L) ∧ primeCounting (prime k + L) < a*k+a := by
  refine ⟨Nat.findGreatest_of_ne_zero (P := fun j => a*j ≤ primeCounting (prime j + L)) he (by omega), ?_⟩
  have up : primeCounting (prime k + L) ≤ k + L := by
    have hh := primeCounting_add_le (prime k) L
    rwa [rank (by omega)] at hh
  by_contra! h
  have h2 := Nat.mul_le_mul_right k ha
  have hkl : k+1 ≤ L := by omega
  have hmono : prime k ≤ prime (k+1) :=
    (Nat.nth_strictMono infinite_setOfPred_prime).monotone (by omega)
  have ok : a*(k+1) ≤ primeCounting (prime (k+1) + L) := by
    rw [Nat.mul_add, Nat.mul_one]
    exact h.trans (monotone_primeCounting (Nat.add_le_add_right hmono _))
  have hk' : k+1 ≤ k := (Nat.le_findGreatest
    (P := fun j => a*j ≤ primeCounting (prime j + L)) hkl ok).trans he.le
  omega

/-- All sufficiently large square shifts give a crossing at scale at least two. -/
theorem start_crossing {a t : ℕ} (ha : 1 < a) (ht : prime (a*2) ≤ 4*t^2) :
    2 ≤ Nat.findGreatest (fun j => a*j ≤ primeCounting (prime j + 4*t^2)) (4*t^2) := by
  have hp : 2 ≤ prime (a*2) := (prime_nth_prime _).two_le
  apply Nat.le_findGreatest (hp.trans ht)
  exact (rank (show 0 < a*2 by omega)).symm.le.trans (monotone_primeCounting (by omega))

theorem endpoint {a L k : ℕ} (ha : 1 < a)
    (he : Nat.findGreatest (fun j => a*j ≤ primeCounting (prime j + L)) L = k)
    (hk : 2 ≤ k) (hp : (prime k + L).Prime)
    (hzero : primeCounting (prime k + L) % a = 0) :
    prime (a*k) - prime k = L := by
  obtain ⟨hl,hu⟩ := crossing ha he hk
  obtain ⟨j,hj⟩ := Nat.dvd_of_mod_eq_zero hzero
  rw [hj] at hl hu
  have heq : j = k := by
    have h1 := Nat.le_of_mul_le_mul_left hl (by omega)
    rw [← Nat.mul_succ] at hu
    have h2 := (Nat.mul_lt_mul_left (by omega : 0 < a)).mp hu
    omega
  subst j
  unfold primeCounting primeCounting' at hj
  rw [Nat.count_succ, if_pos hp] at hj
  have eq : prime (a*k) = prime k + L := by
    unfold prime
    rw [← hj, Nat.add_sub_cancel]
    exact Nat.nth_count hp
  omega

/-- Too few pairs of equal labels to miss any one of the a labels. -/
theorem full_support (S : Finset ℕ) (f : ℕ → ℕ) (a : ℕ)
    (hf : ∀ t ∈ S, f t < a)
    (h : (a-1)*(∑ b ∈ range a, (S.filter fun t => f t = b).card ^ 2) < S.card^2) :
    ∀ b < a, ∃ t ∈ S, f t = b := by
  intro b hb
  by_contra! hmiss
  let U := (range a).erase b
  let c := fun j : ℕ => (S.filter fun t => f t = j).card
  have hm : Set.MapsTo f (↑S : Set ℕ) U :=
    fun t ht => Finset.mem_erase.mpr ⟨hmiss t ht, Finset.mem_range.mpr (hf t ht)⟩
  have hs : S.card = ∑ j ∈ U, c j := Finset.card_eq_sum_card_fiberwise hm
  have hc : U.card = a-1 := by
    simp only [U, Finset.card_erase_of_mem (Finset.mem_range.mpr hb), card_range]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq U (fun _ => (1 : ℕ)) c
  simp only [one_mul, one_pow, Finset.sum_const, smul_eq_mul, mul_one, hc, ← hs] at cs
  exact (not_le_of_gt h) (cs.trans (Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset
    (Finset.erase_subset b (range a)))))

/-- Infinitely many prime endpoints at the last crossing. -/
def H1 : Prop :=
  ∀ a : ℕ, 1 < a → ¬ IsSquare (prime a - 2) →
  let k := fun t : ℕ => Nat.findGreatest (fun j => a*j ≤ primeCounting (prime j + 4*t^2)) (4*t^2)
  let x := fun t : ℕ => prime (k t) + 4*t^2
  let S := fun T : ℕ => (Icc 1 T).filter fun t => 2 ≤ k t ∧ (x t).Prime
  ∀ M : ℕ, ∃ N : ℕ, ∀ T ≥ N, M < (S T).card

/-- A second moment estimate at arbitrarily late cutoffs. The sum counts
ordered pairs with equal rank residue, including the diagonal. -/
def H2 : Prop :=
  ∀ a : ℕ, 1 < a → ¬ IsSquare (prime a - 2) →
  let k := fun t : ℕ => Nat.findGreatest (fun j => a*j ≤ primeCounting (prime j + 4*t^2)) (4*t^2)
  let x := fun t : ℕ => prime (k t) + 4*t^2
  let S := fun T : ℕ => (Icc 1 T).filter fun t => 2 ≤ k t ∧ (x t).Prime
  let f := fun t : ℕ => primeCounting (x t) % a
  ∃ C : ℕ, ∀ N : ℕ, ∃ T ≥ N,
    (a-1)*(∑ b ∈ range a, ((S T).filter fun t => f t = b).card ^ 2) + (S T).card ≤
      (S T).card^2 + C

theorem main : H1 → H2 → OMA.R_oeis_a257856_R1.H1 := by
  intro h1 h2 a ha hns
  let k := fun t : ℕ => Nat.findGreatest (fun j => a*j ≤ primeCounting (prime j + 4*t^2)) (4*t^2)
  let x := fun t : ℕ => prime (k t) + 4*t^2
  let S := fun T : ℕ => (Icc 1 T).filter fun t => 2 ≤ k t ∧ (x t).Prime
  let f := fun t : ℕ => primeCounting (x t) % a
  obtain ⟨C,hC⟩ := h2 a ha hns
  obtain ⟨N,hN⟩ := h1 a ha hns C
  obtain ⟨T,hT,h⟩ := hC N
  have large : C < (S T).card := hN T hT
  have small : (a-1)*(∑ b ∈ range a, ((S T).filter fun t => f t = b).card ^ 2) +
      (S T).card ≤ (S T).card^2 + C := h
  obtain ⟨t,ht,hr⟩ := full_support (S T) f a (fun _ _ => Nat.mod_lt _ (by omega))
    (by omega) 0 (by omega)
  obtain ⟨ht',hk,hp⟩ := Finset.mem_filter.mp ht
  exact ⟨k t,t,hk,(Finset.mem_Icc.mp ht').1,endpoint ha rfl hk hp hr⟩

end OMA.R_oeis_a257856_R1_H1_R1
