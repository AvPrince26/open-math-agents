import OMAReductions.R_Erdos490_erdos_490_variants_limit_R1_H1_R1
import Mathlib.NumberTheory.Chebyshev

/-!
# Tightness at a fixed prime for Erdős 490

For an admissible pair in [1,x] × [1,n] with n ≤ x², the estimate
`regularBound` bounds the product of the two cardinalities times log n
by a constant times x n after weighted deletion. The proof combines
disjoint rectangles of prime quotients with harmonic sums over divisors.

In `oneSide`, dividing the multiples of d in the first set by d preserves
admissibility and gives x = ⌊n/d⌋. This yields a mass bound proportional
to 1/d. Apply it in both orders with d = p^k.

Adapted from plby/lean-proofs, revision 8822f7ddef30fadbd92e1c6ab4ed897af356af5e,
src/latest/ErdosProblems/Erdos490 (Basic, Deletion, Dyadic, Rectangles, Series,
Parameters, EulerBounds, ParameterProduct, CommonProducts and Assembly).
Based on Szemerédi's argument, formalized by Aristotle, Wouter van Doorn and Codex.
The Mertens estimate below is from src/latest/Util/MertensThird by Aristotle.
The divisor-closed counting argument follows the local R1.H3 proof. -/
namespace ValuationBound

open Finset ArithmeticFunction Real
open scoped BigOperators


/-- ψ(n) = Σ_{m=1}^{n} Λ(m), the second Chebyshev function. -/
noncomputable def auxPsi (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (n + 1), vonMangoldt m

/-- L_n = lcm(1, 2, ..., n). -/
def lcmRange (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).lcm _root_.id

/-- S(n) = Σ_{m=2}^{n} Λ(m)/m. -/
noncomputable def sumS (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 2 n, vonMangoldt m / m

/-- T(n) = Σ_{m=2}^{n} Λ(m)/(m * log m). -/
noncomputable def sumT (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 2 n, vonMangoldt m / (m * Real.log m)

/-- P(n) = ∏_{p ≤ n, p prime} (1 - 1/p). -/
noncomputable def prodP (n : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ))

/- # Lemma: Central Binomial Coefficient Bounds -/

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma centralBinom_le_four_pow (r : ℕ) (hr : 1 ≤ r) :
    Nat.choose (2 * r) r ≤ 4 ^ r := by
  rw [show 4 ^ r = (2 : ℕ) ^ (2 * r) by norm_num [pow_mul]]
  rw [← Nat.sum_range_choose]
  exact Finset.single_le_sum (fun x _ => Nat.zero_le _)
    (Finset.mem_range.mpr (by linarith))

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma choose_odd_le_four_pow (r : ℕ) (_hr : 1 ≤ r) :
    Nat.choose (2 * r + 1) r ≤ 4 ^ r := by
  exact Nat.choose_middle_le_pow r

/- # LCM helpers -/

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma lcmRange_pos (n : ℕ) (_hn : 1 ≤ n) : 0 < lcmRange n := by
  exact Nat.pos_of_ne_zero ( mt Finset.lcm_eq_zero_iff.mp ( by aesop ) )

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma lcmRange_dvd_of_le {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    m ∣ lcmRange n := by
  exact Finset.dvd_lcm ( Finset.mem_Icc.mpr ⟨ hm, hmn ⟩ )

/- # LCM Divisibility Lemmas -/

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma lcmRange_dvd_even (r : ℕ) (hr : 1 ≤ r) :
    lcmRange (2 * r) ∣ lcmRange r * Nat.choose (2 * r) r := by
  -- By definition of lcmRange, we need to show that for every prime power $p^a$ dividing $m \in (1, 2r]$, $p^a$ divides $lcmRange(r) * \binom{2r}{r}$.
  have h_div : ∀ m ∈ Finset.Icc 1 (2 * r), ∀ p ∈ Nat.primeFactors m, p ^ Nat.factorization m p ∣ lcmRange r * Nat.choose (2 * r) r := by
    intro m hm p hp
    by_cases hpa : p ^ Nat.factorization m p ≤ r;
    · exact dvd_mul_of_dvd_left ( Finset.dvd_lcm ( Finset.mem_Icc.mpr ⟨ Nat.one_le_pow _ _ ( Nat.pos_of_mem_primeFactors hp ), hpa ⟩ ) ) _;
    · -- Since $p^a > r$, we have $p^{a-1} \leq r$.
      have hpa_minus_one : p ^ (Nat.factorization m p - 1) ≤ r := by
        rcases k : Nat.factorization m p with ( _ | k ) <;> simp_all +decide [ pow_succ' ];
        nlinarith [ hp.1.two_le, Nat.le_of_dvd hm.1 ( Nat.ordProj_dvd m p ), Nat.le_of_dvd hm.1 ( Nat.ordProj_dvd m p ), show m ≥ p ^ ( Nat.factorization m p ) from Nat.le_of_dvd hm.1 ( Nat.ordProj_dvd m p ), show p ^ ( Nat.factorization m p ) = p * p ^ ‹_› from by rw [ ← pow_succ', k ] ];
      -- Since $p^{a-1} \leq r$, we have $p^{a-1} \mid lcmRange(r)$.
      have hpa_minus_one_div : p ^ (Nat.factorization m p - 1) ∣ lcmRange r := by
        exact lcmRange_dvd_of_le ( pow_pos ( Nat.pos_of_mem_primeFactors hp ) _ ) hpa_minus_one;
      -- Since $p^a > r$, we have $p \mid \binom{2r}{r}$.
      have hpa_div_choose : p ∣ Nat.choose (2 * r) r := by
        have hpa_div_choose : Nat.factorization (Nat.choose (2 * r) r) p ≥ 1 := by
          have hpa_div_choose : Nat.factorization (Nat.choose (2 * r) r) p = (∑ k ∈ Finset.Ico 1 (Nat.log p (2 * r) + 1), (Nat.floor ((2 * r) / p ^ k) - 2 * Nat.floor (r / p ^ k))) := by
            have := Fact.mk ( Nat.prime_of_mem_primeFactors hp ) ; rw [ Nat.factorization_def ];
            · rw [ padicValNat_choose ];
              any_goals exact Nat.lt_succ_self _;
              · norm_num [ two_mul, Nat.add_div ];
                rw [ Finset.card_filter ];
                refine Finset.sum_congr rfl fun x hx => ?_
                rw [ Nat.add_div ( pow_pos ( Nat.Prime.pos ( Nat.prime_of_mem_primeFactors hp ) ) _ ) ] ; aesop;
              · linarith;
            · exact Nat.prime_of_mem_primeFactors hp;
          rw [hpa_div_choose];
          refine le_trans ?_ ( Finset.single_le_sum ( fun x hx => Nat.zero_le _ ) ( Finset.mem_Ico.mpr ⟨ Nat.succ_le_of_lt ( Nat.pos_of_ne_zero ( show m.factorization p ≠ 0 from Finsupp.mem_support_iff.mp hp ) ), Nat.lt_succ_of_le ( Nat.le_log_of_pow_le ( Nat.Prime.one_lt ( Nat.prime_of_mem_primeFactors hp ) ) ( show p ^ m.factorization p ≤ 2 * r from ?_ ) ) ⟩ ) )
          · norm_num [ Nat.div_eq_of_lt ( show r < p ^ m.factorization p from lt_of_not_ge hpa ) ];
            exact Nat.div_pos ( by linarith [ Finset.mem_Icc.mp hm, Nat.le_of_dvd ( by linarith [ Finset.mem_Icc.mp hm ] ) ( Nat.ordProj_dvd m p ) ] ) ( pow_pos ( Nat.pos_of_mem_primeFactors hp ) _ );
          · exact le_trans ( Nat.le_of_dvd ( by linarith [ Finset.mem_Icc.mp hm ] ) ( Nat.ordProj_dvd _ _ ) ) ( by linarith [ Finset.mem_Icc.mp hm ] );
        exact Nat.dvd_trans ( dvd_pow_self _ ( by linarith ) ) ( Nat.ordProj_dvd _ _ );
      convert Nat.mul_dvd_mul hpa_minus_one_div hpa_div_choose using 1 ; rw [ ← pow_succ, Nat.sub_add_cancel ( Nat.succ_le_of_lt ( Nat.pos_of_ne_zero ( Finsupp.mem_support_iff.mp hp ) ) ) ];
  -- Since every prime power in the lcm divides the product, the lcm itself must divide the product.
  have h_lcm_div : ∀ m ∈ Finset.Icc 1 (2 * r), m ∣ lcmRange r * Nat.choose (2 * r) r := by
    intro m hm
    have h_prod_div : ∏ p ∈ Nat.primeFactors m, p ^ Nat.factorization m p ∣ lcmRange r * Nat.choose (2 * r) r := by
      -- The least common multiple of a set of numbers is equal to their product divided by their greatest common divisor.
      have h_lcm_prod : ∀ {S : Finset ℕ} {f : ℕ → ℕ}, (∀ p ∈ S, Nat.Prime p) → (∀ p q : ℕ, p ∈ S → q ∈ S → p ≠ q → Nat.gcd (p ^ f p) (q ^ f q) = 1) → Finset.lcm S (fun p => p ^ f p) = ∏ p ∈ S, p ^ f p := by
        intros S f hprime hgcd; induction S using Finset.induction <;> simp_all +decide ;
        exact Nat.Coprime.lcm_eq_mul <| Nat.Coprime.prod_right fun p hp => hgcd _ _ ( Or.inl rfl ) ( Or.inr hp ) <| by aesop;
      rw [ ← h_lcm_prod ( fun p hp => Nat.prime_of_mem_primeFactors hp ) ( fun p q hp hq hpq => by simpa [ hpq ] using Nat.coprime_pow_primes _ _ ( Nat.prime_of_mem_primeFactors hp ) ( Nat.prime_of_mem_primeFactors hq ) ) ];
      exact Finset.lcm_dvd fun p hp => h_div m hm p hp;
    rwa [ ← Nat.prod_factorization_pow_eq_self ( by linarith [ Finset.mem_Icc.mp hm ] : m ≠ 0 ) ];
  exact Finset.lcm_dvd h_lcm_div

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma lcmRange_dvd_odd (r : ℕ) (hr : 1 ≤ r) :
    lcmRange (2 * r + 1) ∣ lcmRange (r + 1) * Nat.choose (2 * r + 1) r := by
  -- For any prime power $p^a \leq 2r+1$, we need to show that $p^a$ divides $lcmRange(r+1) * (2r+1 choose r)$.
  have h_prime_power : ∀ p a : ℕ, Nat.Prime p → p^a ≤ 2 * r + 1 → p^a ∣ lcmRange (r + 1) * Nat.choose (2 * r + 1) r := by
    intro p a hp ha
    by_cases hpa : p^a ≤ r + 1;
    · exact dvd_mul_of_dvd_left
        (Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨ Nat.one_le_pow _ _ hp.pos, hpa ⟩))
        (Nat.choose (2 * r + 1) r)
    · -- Since $p^a > r + 1$, we have $p^{a-1} \leq r$.
      have hpa_minus_one : p^(a-1) ≤ r := by
        rcases a <;> simp_all +decide [ pow_succ' ];
        nlinarith [ hp.two_le ];
      -- Since $p^{a-1} \leq r$, we have $p^a \mid \binom{2r+1}{r}$.
      have hpa_div_choose : p^a ∣ Nat.choose (2 * r + 1) r * p^(a-1) := by
        have hpa_div_choose : padicValNat p (Nat.choose (2 * r + 1) r) ≥ 1 := by
          have := Fact.mk hp; rw [ padicValNat_choose ];
          any_goals exact Nat.lt_succ_self _;
          · refine Finset.card_pos.mpr ⟨ a, ?_ ⟩ ; norm_num;
            exact ⟨ ⟨ Nat.pos_of_ne_zero ( by rintro rfl; linarith ), Nat.le_log_of_pow_le hp.one_lt ha ⟩, by rw [ Nat.mod_eq_of_lt, Nat.mod_eq_of_lt ] <;> omega ⟩;
          · linarith;
        have hpa_div_choose : p ∣ Nat.choose (2 * r + 1) r := by
          contrapose! hpa_div_choose; simp_all +decide ;
        rcases a with ( _ | a ) <;> simp_all +decide [ pow_succ', mul_dvd_mul ];
      -- Since $p^{a-1} \leq r$, we have $p^{a-1} \mid lcmRange(r+1)$.
      have hpa_minus_one_div_lcm : p^(a-1) ∣ lcmRange (r + 1) := by
        have hpa_minus_one_div_lcm : p^(a-1) ∈ Finset.Icc 1 (r + 1) := by
          exact Finset.mem_Icc.mpr ⟨ Nat.one_le_pow _ _ hp.pos, by linarith ⟩;
        exact Finset.dvd_lcm hpa_minus_one_div_lcm;
      exact dvd_trans hpa_div_choose ( by rw [ mul_comm ] ; exact mul_dvd_mul hpa_minus_one_div_lcm dvd_rfl );
  -- By definition of lcmRange, lcmRange (2 * r + 1) divides the product of all numbers in the range 1 to 2r+1.
  have h_lcm_div : ∀ m ∈ Finset.Icc 1 (2 * r + 1), m ∣ lcmRange (r + 1) * Nat.choose (2 * r + 1) r := by
    intro m hm; rw [ ← Nat.factorization_le_iff_dvd ] <;> norm_num;
    · intro p; by_cases hp : Nat.Prime p <;> by_cases hp' : p ∣ m <;> simp_all +decide [ Nat.factorization_eq_zero_of_not_dvd ] ;
      have := h_prime_power p ( Nat.factorization m p ) hp ( Nat.le_trans ( Nat.le_of_dvd hm.1 ( Nat.ordProj_dvd _ _ ) ) hm.2 ) ; rw [ ← Nat.factorization_le_iff_dvd ] at this <;> simp_all +decide ;
      exact ⟨ Nat.ne_of_gt <| Nat.pos_of_ne_zero <| mt Finset.lcm_eq_zero_iff.mp <| by aesop, Nat.ne_of_gt <| Nat.choose_pos <| by linarith ⟩;
    · linarith [ Finset.mem_Icc.mp hm ];
    · exact ⟨ Nat.ne_of_gt <| Nat.pos_of_ne_zero <| mt Finset.lcm_eq_zero_iff.mp <| by aesop, Nat.ne_of_gt <| Nat.choose_pos <| by linarith ⟩;
  exact Finset.lcm_dvd fun x hx => h_lcm_div x hx

/- # LCM Bound: L_n ≤ 4^n -/

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma lcmRange_le_four_pow (n : ℕ) (hn : 1 ≤ n) :
    lcmRange n ≤ 4 ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
  by_cases h₂ : n ≤ 4;
  · interval_cases n <;> decide;
  · rcases Nat.even_or_odd' n with ⟨ k, rfl | rfl ⟩;
    · -- By lcmRange_dvd_even, lcmRange(2k) | lcmRange(k) * choose(2k,k).
      have h_div : lcmRange (2 * k) ∣ lcmRange k * Nat.choose (2 * k) k := by
        exact lcmRange_dvd_even k ( by linarith );
      -- Since $\binom{2k}{k} \leq 4^k$, we have $lcmRange (2 * k) \leq lcmRange k * 4^k$.
      have h_bound : lcmRange (2 * k) ≤ lcmRange k * 4 ^ k := by
        refine le_trans ( Nat.le_of_dvd ( Nat.mul_pos ( lcmRange_pos k ( by linarith ) ) ( Nat.choose_pos ( by linarith ) ) ) h_div ) ?_
        exact Nat.mul_le_mul_left _ ( centralBinom_le_four_pow k ( by linarith ) );
      exact h_bound.trans ( by rw [ pow_mul' ] ; exact Nat.mul_le_mul_right _ ( ih k ( by linarith ) ( by linarith ) ) |> le_trans <| by ring_nf; norm_num );
    · -- By lcmRange_dvd_odd, lcmRange(2k+1) | lcmRange(k+1) * choose(2k+1,k).
      have h_div : lcmRange (2 * k + 1) ∣ lcmRange (k + 1) * Nat.choose (2 * k + 1) k := by
        convert lcmRange_dvd_odd k ( by linarith ) using 1;
      -- By choose_odd_le_four_pow, choose(2k+1,k) ≤ 4^k.
      have h_choose : Nat.choose (2 * k + 1) k ≤ 4 ^ k := by
        convert choose_odd_le_four_pow k ( by linarith ) using 1;
      refine le_trans ( Nat.le_of_dvd ?_ h_div ) ?_
      · exact mul_pos ( lcmRange_pos _ ( by linarith ) ) ( Nat.choose_pos ( by linarith ) );
      · exact le_trans ( Nat.mul_le_mul ( ih _ ( by linarith ) ( by linarith ) ) h_choose ) ( by ring_nf; norm_num )

/- # Chebyshev ψ bound -/

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma auxPsi_eq_log_lcmRange (n : ℕ) (hn : 1 ≤ n) :
    auxPsi n = Real.log (lcmRange n) := by
  -- By definition of ψ, we know that ψ(n) = Σ_{m=0}^n Λ(m)
  have h_psi_def : auxPsi n = ∑ p ∈ Finset.filter Nat.Prime (Finset.range (n + 1)), Nat.log p n * Real.log p := by
    have h_psi_def : auxPsi n = ∑ p ∈ Finset.filter Nat.Prime (Finset.range (n + 1)), (∑ k ∈ Finset.Icc 1 (Nat.log p n), Real.log p) := by
      unfold auxPsi;
      have h_sum_floor : ∑ m ∈ Finset.range (n + 1), (ArithmeticFunction.vonMangoldt m) = ∑ p ∈ Finset.filter Nat.Prime (Finset.range (n + 1)), ∑ k ∈ Finset.Icc 1 (Nat.log p n), (ArithmeticFunction.vonMangoldt (p ^ k)) := by
        have h_sum_floor : Finset.filter (fun m => ArithmeticFunction.vonMangoldt m ≠ 0) (Finset.range (n + 1)) = Finset.biUnion (Finset.filter Nat.Prime (Finset.range (n + 1))) (fun p => Finset.image (fun k => p ^ k) (Finset.Icc 1 (Nat.log p n))) := by
          ext m;
          simp [ArithmeticFunction.vonMangoldt];
          constructor;
          · intro hm;
            obtain ⟨ p, k, hp, hk, rfl ⟩ := hm.2.1;
            exact ⟨ p, ⟨ by linarith [ Nat.le_self_pow hk.ne' p ], hp.nat_prime ⟩, k, ⟨ hk, Nat.le_log_of_pow_le hp.nat_prime.one_lt hm.1 ⟩, rfl ⟩;
          · rintro ⟨ p, ⟨ hp₁, hp₂ ⟩, k, ⟨ hk₁, hk₂ ⟩, rfl ⟩;
            exact ⟨ Nat.pow_le_of_le_log ( by linarith ) hk₂, hp₂.isPrimePow.pow ( by linarith ), Nat.ne_of_gt ( Nat.minFac_pos _ ), ne_of_gt ( one_lt_pow₀ hp₂.one_lt ( by linarith ) ), by linarith ⟩;
        rw [ ← Finset.sum_filter_ne_zero, h_sum_floor, Finset.sum_biUnion ];
        · exact Finset.sum_congr rfl fun p hp => Finset.sum_image <| fun a ha b hb h => Nat.pow_right_injective ( Nat.Prime.one_lt <| Finset.mem_filter.mp hp |>.2 ) h;
        · intros p hp q hq hpq; simp_all +decide [ Finset.disjoint_left ];
          intro a x hx₁ hx₂ hx₃ y hy₁ hy₂ hy₃; subst_vars; have := Nat.Prime.dvd_of_dvd_pow hp.2 ( hy₃.symm ▸ dvd_pow_self _ ( by linarith ) ) ; simp_all +decide [ Nat.prime_dvd_prime_iff_eq ] ;
      convert h_sum_floor using 3;
      rw [ ArithmeticFunction.vonMangoldt_apply ];
      rw [ if_pos ];
      · rw [ Nat.Prime.pow_minFac ] <;> aesop;
      · exact Nat.Prime.isPrimePow ( Finset.mem_filter.mp ‹_› |>.2 ) |> fun h => h.pow ( by linarith [ Finset.mem_Icc.mp ‹_› ] );
    aesop;
  -- By definition of $lcmRange$, we know that $lcmRange n = \prod_{p \leq n} p^{e_p(n)}$ where $e_p(n) = \lfloor \log_p n \rfloor$.
  have h_lcm_def : lcmRange n = ∏ p ∈ Finset.filter Nat.Prime (Finset.range (n + 1)), p ^ (Nat.log p n) := by
    clear h_psi_def;
    -- By definition of lcmRange, we know that lcmRange n = ∏ p ∈ Finset.filter Nat.Prime (Finset.range (n + 1)), p ^ (Nat.log p n).
    have h_lcmRange_def : ∀ m ∈ Finset.Icc 1 n, m ∣ ∏ p ∈ Finset.filter Nat.Prime (Finset.range (n + 1)), p ^ (Nat.log p n) := by
      intro m hm; rw [ ← Nat.prod_factorization_pow_eq_self ( by linarith [ Finset.mem_Icc.mp hm ] : m ≠ 0 ) ] ;
      rw [ ← Finset.prod_sdiff <| show m.primeFactors ⊆ Finset.filter Nat.Prime ( Finset.range ( n + 1 ) ) from fun p hp => Finset.mem_filter.mpr ⟨ Finset.mem_range.mpr <| Nat.lt_succ_of_le <| Nat.le_trans ( Nat.le_of_mem_primeFactors hp ) <| Finset.mem_Icc.mp hm |>.2, Nat.prime_of_mem_primeFactors hp ⟩ ];
      exact dvd_mul_of_dvd_right ( Finset.prod_dvd_prod_of_dvd _ _ fun p hp => pow_dvd_pow p <| Nat.le_log_of_pow_le ( Nat.prime_of_mem_primeFactors hp |> Nat.Prime.one_lt ) <| Nat.le_trans ( Nat.le_of_dvd ( by linarith [ Finset.mem_Icc.mp hm ] ) <| Nat.ordProj_dvd _ _ ) <| Finset.mem_Icc.mp hm |>.2 ) _;
    refine Nat.dvd_antisymm ?_ ?_
    · exact Finset.lcm_dvd fun x hx => h_lcmRange_def x hx;
    · -- By definition of lcmRange, we know that lcmRange n is divisible by each prime power p^k where p is prime and k is such that p^k ≤ n.
      have h_lcmRange_div : ∀ p ∈ Finset.filter Nat.Prime (Finset.range (n + 1)), p ^ (Nat.log p n) ∣ lcmRange n := by
        intros p hp
        have h_div : p ^ (Nat.log p n) ≤ n := by
          exact Nat.pow_log_le_self p ( by linarith );
        exact Finset.dvd_lcm ( Finset.mem_Icc.mpr ⟨ Nat.one_le_pow _ _ ( Nat.Prime.pos ( Finset.mem_filter.mp hp |>.2 ) ), h_div ⟩ );
      -- The least common multiple of a set of numbers is equal to the product of the highest powers of all primes dividing any of the numbers.
      have h_lcm_eq_prod : ∀ {S : Finset ℕ}, (∀ p ∈ S, Nat.Prime p) → Finset.lcm S (fun p => p ^ (Nat.log p n)) = ∏ p ∈ S, p ^ (Nat.log p n) := by
        intros S hS; induction S using Finset.induction <;> simp_all +decide ;
        exact Nat.Coprime.lcm_eq_mul <| Nat.Coprime.prod_right fun p hp => Nat.Coprime.pow _ _ <| hS.1.coprime_iff_not_dvd.mpr fun h => ‹¬_› <| by have := Nat.prime_dvd_prime_iff_eq hS.1 ( hS.2 p hp ) ; aesop;
      rw [ ← h_lcm_eq_prod fun p hp => Finset.mem_filter.mp hp |>.2 ];
      exact Finset.lcm_dvd h_lcmRange_div;
  rw [ h_psi_def, h_lcm_def, Nat.cast_prod, Real.log_prod ] <;> aesop

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma auxPsi_le (n : ℕ) (hn : 1 ≤ n) :
    auxPsi n ≤ 2 * n * Real.log 2 := by
  have h_log : Real.log (lcmRange n) ≤ Real.log (4 ^ n) := by
    gcongr;
    · exact_mod_cast lcmRange_pos n hn;
    · exact_mod_cast lcmRange_le_four_pow n hn;
  rw [ show ( 4 : ℝ ) = 2 ^ 2 by norm_num, pow_right_comm ] at h_log ; norm_num at *;
  rw [ auxPsi_eq_log_lcmRange n hn ] ; linarith

/- # S(n) Upper Bound -/

/-
S(n) ≤ (log(n!) + ψ(n)) / n
-/
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma sumS_le_basic (n : ℕ) (hn : 2 ≤ n) :
    sumS n ≤ (Real.log (n.factorial) + auxPsi n) / n := by
  -- By the properties of logarithms and the definition of S(n), we can rewrite the inequality.
  have h_rewrite : ∑ m ∈ Finset.Icc 2 n, (vonMangoldt m / m : ℝ) * n ≤ Real.log (Nat.factorial n) + ∑ m ∈ Finset.Icc 1 n, vonMangoldt m := by
    -- We'll use that $\sum_{m=1}^n \Lambda(m) \left\lfloor \frac{n}{m} \right\rfloor = \log(n!)$.
    have h_log_factorial : ∑ m ∈ Finset.Icc 1 n, (vonMangoldt m : ℝ) * Nat.floor (n / m) = Real.log (Nat.factorial n) := by
      -- By definition of von Mangoldt function, we know that $\sum_{d \mid m} \Lambda(d) = \log m$.
      have h_von_mangoldt : ∀ m : ℕ, 1 ≤ m → ∑ d ∈ Nat.divisors m, (ArithmeticFunction.vonMangoldt d : ℝ) = Real.log m := by
        exact fun m a => vonMangoldt_sum;
      -- Applying the definition of von Mangoldt function to the sum.
      have h_sum_von_mangoldt : ∑ m ∈ Finset.Icc 1 n, ∑ d ∈ Nat.divisors m, (ArithmeticFunction.vonMangoldt d : ℝ) = ∑ d ∈ Finset.Icc 1 n, (ArithmeticFunction.vonMangoldt d : ℝ) * Nat.floor (n / d) := by
        have h_sum_von_mangoldt : ∑ m ∈ Finset.Icc 1 n, ∑ d ∈ Nat.divisors m, (ArithmeticFunction.vonMangoldt d : ℝ) = ∑ d ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 n, (ArithmeticFunction.vonMangoldt d : ℝ) * (if d ∣ m then 1 else 0) := by
          rw [ Finset.sum_comm, Finset.sum_congr rfl ];
          simp +zetaDelta at *;
          intro x hx₁ hx₂; rw [ ← Finset.sum_filter ] ; congr; ext; simp +decide [ Nat.mem_divisors ] ;
          exact ⟨ fun h => ⟨ ⟨ Nat.pos_of_dvd_of_pos h.1 hx₁, Nat.le_trans ( Nat.le_of_dvd hx₁ h.1 ) hx₂ ⟩, h.1 ⟩, fun h => ⟨ h.2, by linarith ⟩ ⟩;
        simp_all +decide [ Finset.sum_ite ];
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [ mul_comm, show Finset.filter ( fun y => x ∣ y ) ( Finset.Icc 1 n ) = Finset.image ( fun y => x * y ) ( Finset.Icc 1 ( n / x ) ) from ?_, Finset.card_image_of_injective _ fun y z h => mul_left_cancel₀ ( by linarith [ Finset.mem_Icc.mp hx ] ) h ];
        · norm_num;
        · ext y; simp [Finset.mem_image];
          exact ⟨ fun h => ⟨ y / x, ⟨ Nat.div_pos ( Nat.le_of_dvd h.1.1 h.2 ) ( Finset.mem_Icc.mp hx |>.1 ), Nat.div_le_div_right h.1.2 ⟩, Nat.mul_div_cancel' h.2 ⟩, by rintro ⟨ a, ⟨ ha₁, ha₂ ⟩, rfl ⟩ ; exact ⟨ ⟨ by nlinarith [ Finset.mem_Icc.mp hx |>.1 ], by nlinarith [ Finset.mem_Icc.mp hx |>.2, Nat.div_mul_le_self n x ] ⟩, by simp +decide ⟩ ⟩;
      rw [ ← h_sum_von_mangoldt, Finset.sum_congr rfl fun m hm => h_von_mangoldt m <| Finset.mem_Icc.mp hm |>.1 ];
      erw [ ← Real.log_prod ] <;> norm_cast <;> norm_num;
      · erw [ ← Nat.cast_prod, Finset.prod_Ico_id_eq_factorial ];
      · grind;
    -- Applying the inequality $\frac{n}{m} \leq \left\lfloor \frac{n}{m} \right\rfloor + 1$ to each term in the sum, we get:
    have h_ineq : ∀ m ∈ Finset.Icc 2 n, (vonMangoldt m : ℝ) * (n / m) ≤ (vonMangoldt m : ℝ) * Nat.floor (n / m) + (vonMangoldt m : ℝ) := by
      intros m hm
      have h_floor : (n / m : ℝ) ≤ Nat.floor (n / m) + 1 := by
        rw [ div_le_iff₀ ] <;> norm_cast <;> nlinarith [ Nat.div_add_mod n m, Nat.mod_lt n ( by linarith [ Finset.mem_Icc.mp hm ] : 0 < m ), Nat.lt_floor_add_one ( n / m ) ];
      simpa only [ mul_add, mul_one ] using mul_le_mul_of_nonneg_left h_floor <| by exact ( by exact ( by exact ( by exact ( by exact ( by exact ( by exact ( by exact ( by rw [ ArithmeticFunction.vonMangoldt_apply ] ; positivity ) ) ) ) ) ) ) ) ;
    refine le_trans ( Finset.sum_le_sum fun m hm => by
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h_ineq m hm ) ?_;
    rw [ ← h_log_factorial, Finset.sum_add_distrib ];
    have hsub : Finset.Icc 2 n ⊆ Finset.Icc 1 n :=
      Finset.Icc_subset_Icc (by norm_num) le_rfl
    exact add_le_add
      (by
        simpa [mul_comm] using
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ =>
            mul_nonneg (Nat.cast_nonneg (n / x)) (ArithmeticFunction.vonMangoldt_nonneg (n := x))))
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ =>
        ArithmeticFunction.vonMangoldt_nonneg (n := x));
  have h_left :
      (∑ m ∈ Finset.Icc 2 n, (vonMangoldt m / m : ℝ) * n) / n = sumS n := by
    rw [Finset.sum_div]
    unfold sumS
    exact Finset.sum_congr rfl fun _ _ => by
      rw [mul_div_cancel_right₀ _ (by positivity)]
  have h_psi : auxPsi n = ∑ m ∈ Finset.Icc 1 n, vonMangoldt m := by
    unfold auxPsi
    erw [Finset.sum_Ico_eq_sub _ _] <;> norm_num
  simpa [h_left, h_psi] using div_le_div_of_nonneg_right h_rewrite (Nat.cast_nonneg n)

/-
log(n!) ≤ n*log(n) - n + 1 + log(n)
-/
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma log_factorial_le (n : ℕ) (hn : 1 ≤ n) :
    Real.log (n.factorial) ≤ n * Real.log n - n + 1 + Real.log n := by
  induction hn <;> simp_all +decide [ Nat.factorial_succ ];
  rw [ Real.log_mul ( by positivity ) ( by positivity ), add_comm ];
  have := Real.log_le_sub_one_of_pos ( by positivity : 0 < ( ↑‹ℕ› : ℝ ) / ( ↑‹ℕ› + 1 ) );
  rw [ Real.log_div ] at this <;> first | positivity | nlinarith [ mul_div_cancel₀ ( ( ↑‹ℕ› : ℝ ) : ℝ ) ( by positivity : ( ↑‹ℕ› + 1 : ℝ ) ≠ 0 ) ] ;

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma sumS_le_logn_plus (n : ℕ) (hn : 200 ≤ n) :
    sumS n ≤ Real.log n + 0.418 := by
  -- By combining the results from the previous steps, we conclude the proof.
  have h_final : Real.log (n.factorial) + auxPsi n ≤ n * Real.log n + 2 * n * Real.log 2 - n + 1 + Real.log n := by
    linarith [ log_factorial_le n ( by linarith ), auxPsi_le n ( by linarith ) ];
  -- Divide both sides by $n$ and simplify the expression.
  have h_div : sumS n ≤ Real.log n + 2 * Real.log 2 - 1 + (Real.log n + 1) / n := by
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    calc
      sumS n ≤ (Real.log (n.factorial) + auxPsi n) / n :=
        sumS_le_basic n (by linarith)
      _ ≤ (n * Real.log n + 2 * n * Real.log 2 - n + 1 + Real.log n) / n :=
        div_le_div_of_nonneg_right h_final (Nat.cast_nonneg _)
      _ = Real.log n + 2 * Real.log 2 - 1 + (Real.log n + 1) / n := by
        field_simp [hn0]
        ring
  -- We'll use that $Real.log n + 1 \leq Real.log 200 + 1$ for $n \geq 200$.
  have h_log_bound : (Real.log n + 1) / n ≤ (Real.log 200 + 1) / 200 := by
    rw [ div_le_div_iff₀ ] <;> try positivity;
    have := Real.log_le_sub_one_of_pos ( by positivity : 0 < ( n : ℝ ) / 200 );
    rw [ Real.log_div ] at this <;> norm_num at * <;> nlinarith [ ( by norm_cast : ( 200 :ℝ ) ≤ n ), Real.le_log_iff_exp_le ( by positivity : ( 0 :ℝ ) < 200 ) |>.2 <| show ( Real.exp 1 :ℝ ) ≤ 200 by exact le_of_lt <| Real.exp_one_lt_d9.trans_le <| by norm_num ];
  -- We'll use that $Real.log 200 < 5.3$.
  have h_log_200 : Real.log 200 < 5.3 := by
    norm_num [ Real.log_lt_iff_lt_exp ];
    -- We can raise both sides to the power of 10 to remove the fraction.
    suffices h_exp : (200 : ℝ) ^ 10 < Real.exp 53 by
      contrapose! h_exp;
      exact le_trans ( by norm_num [ ← Real.exp_nat_mul ] ) ( pow_le_pow_left₀ ( by positivity ) h_exp 10 );
    have := Real.exp_one_gt_d9.le ; norm_num at * ; rw [ show Real.exp 53 = ( Real.exp 1 ) ^ 53 by rw [ ← Real.exp_nat_mul ] ; norm_num ] ; exact lt_of_lt_of_le ( by norm_num ) ( pow_le_pow_left₀ ( by positivity ) this _ );
  have := Real.log_two_lt_d9 ; norm_num at * ; linarith

/- # Tail bound -/

/-
-log P(n) ≤ T(n) + 1/10 via log series truncation
-/
-- The generated tail-bound proof uses large `norm_num` and summability terms.
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma neg_log_prodP_le_sumT_plus (n : ℕ) (hn : 200 ≤ n) :
    -Real.log (prodP n) ≤ sumT n + 1/10 := by
  -- Let's rewrite the sum in terms of the prime number theorem and the bound we have.
  have h_sum_bound : ∑ p ∈ Finset.filter Nat.Prime (Finset.range (n + 1)), (-Real.log (1 - 1 / (p : ℝ)) - ∑ k ∈ Finset.Icc 1 (Nat.log p n), 1 / (k * (p : ℝ) ^ k)) ≤ 1 / 10 := by
    -- For each prime $p$, the tail $\sum_{k > \lfloor \log_p n \rfloor} \frac{1}{k p^k}$ is bounded by $\frac{1}{(K+1)(p-1)p^K}$ where $K = \lfloor \log_p n \rfloor$.
    have h_tail_bound : ∀ p ∈ Finset.filter Nat.Prime (Finset.range (n + 1)), -Real.log (1 - 1 / (p : ℝ)) - ∑ k ∈ Finset.Icc 1 (Nat.log p n), 1 / (k * (p : ℝ) ^ k) ≤ 1 / ((Nat.log p n + 1) * (p - 1) * (p : ℝ) ^ (Nat.log p n)) := by
      intro p hp
      have h_tail_bound : -Real.log (1 - 1 / (p : ℝ)) - ∑ k ∈ Finset.Icc 1 (Nat.log p n), 1 / (k * (p : ℝ) ^ k) ≤ ∑' k : ℕ, 1 / ((Nat.log p n + k + 1) * (p : ℝ) ^ (Nat.log p n + k + 1)) := by
        have h_tail_bound : -Real.log (1 - 1 / (p : ℝ)) = ∑' k : ℕ, 1 / ((k + 1) * (p : ℝ) ^ (k + 1)) := by
          have := @Real.hasSum_pow_div_log_of_abs_lt_one ( 1 / ( p : ℝ ) ) ?_ <;> norm_num at *;
          · exact this.tsum_eq.symm ▸ rfl;
          · exact inv_lt_one_of_one_lt₀ <| mod_cast hp.2.one_lt;
        erw [ h_tail_bound, ← Summable.sum_add_tsum_nat_add ( Nat.log p n ) ];
        · erw [ Finset.sum_Ico_eq_sub _ _ ] <;> norm_num [ add_comm, add_left_comm, add_assoc ];
          norm_num [ Finset.sum_range_succ' ];
        · norm_num +zetaDelta at *;
          exact Summable.of_nonneg_of_le ( fun _ => by positivity ) ( fun k => mul_le_of_le_one_right ( by positivity ) <| inv_le_one_of_one_le₀ <| by linarith ) <| by simpa using summable_nat_add_iff 1 |>.2 <| summable_geometric_of_lt_one ( by positivity ) <| inv_lt_one_of_one_lt₀ <| Nat.one_lt_cast.2 hp.2.one_lt;
      -- We'll use the fact that $\sum_{k=K+1}^{\infty} \frac{1}{k p^k} \leq \frac{1}{(K+1)p^K} \sum_{k=0}^{\infty} \frac{1}{p^k}$.
      have h_sum_bound : ∑' k : ℕ, 1 / ((Nat.log p n + k + 1) * (p : ℝ) ^ (Nat.log p n + k + 1)) ≤ 1 / ((Nat.log p n + 1) * (p : ℝ) ^ (Nat.log p n + 1)) * ∑' k : ℕ, (1 / (p : ℝ)) ^ k := by
        rw [ ← tsum_mul_left ];
        refine Summable.tsum_le_tsum ?_ ?_ ?_
        · intro i; rw [ div_pow ] ; rw [ div_mul_div_comm ] ; rw [ div_le_div_iff₀ ] <;> norm_cast <;> ring_nf <;> norm_num;
          · exact Or.inr ⟨ ⟨ Nat.Prime.pos ( Finset.mem_filter.mp hp |>.2 ), pow_pos ( Nat.Prime.pos ( Finset.mem_filter.mp hp |>.2 ) ) _ ⟩, pow_pos ( Nat.Prime.pos ( Finset.mem_filter.mp hp |>.2 ) ) _ ⟩;
          · exact Or.inr ⟨ ⟨ Nat.Prime.pos ( Finset.mem_filter.mp hp |>.2 ), pow_pos ( Nat.Prime.pos ( Finset.mem_filter.mp hp |>.2 ) ) _ ⟩, pow_pos ( Nat.Prime.pos ( Finset.mem_filter.mp hp |>.2 ) ) _ ⟩;
        · norm_num +zetaDelta at *;
          have hgeom :
              Summable (((fun q : ℕ => ((p : ℝ) ^ q)⁻¹) ∘
                fun k : ℕ => Nat.log p n + k + 1)) := by
            exact Summable.comp_injective
              (by
                simpa using
                  summable_geometric_of_lt_one (by positivity)
                    (inv_lt_one_of_one_lt₀ (by
                      norm_cast
                      exact hp.2.one_lt)))
              (by
                intro a b h
                exact Nat.add_left_cancel (Nat.add_right_cancel h))
          exact Summable.of_nonneg_of_le ( fun _ => by positivity ) ( fun k => mul_le_of_le_one_right ( by positivity ) <| inv_le_one_of_one_le₀ <| by linarith ) <| by
            simpa [Function.comp_def] using hgeom
        · exact Summable.mul_left _ <| summable_geometric_of_lt_one ( by positivity ) <| by simpa using inv_lt_one_of_one_lt₀ <| Nat.one_lt_cast.mpr <| Nat.Prime.one_lt <| Finset.mem_filter.mp hp |>.2;
      calc
        -Real.log (1 - 1 / (p : ℝ)) -
            ∑ k ∈ Finset.Icc 1 (Nat.log p n), 1 / (k * (p : ℝ) ^ k)
            ≤
              1 / ((Nat.log p n + 1) * (p : ℝ) ^ (Nat.log p n + 1)) *
                ∑' k : ℕ, (1 / (p : ℝ)) ^ k :=
          h_tail_bound.trans h_sum_bound
        _ = 1 / ((Nat.log p n + 1) * (p - 1) * (p : ℝ) ^ (Nat.log p n)) := by
          have hp_gt_one : (1 : ℝ) < p := by
            norm_cast
            exact Nat.Prime.one_lt (Finset.mem_filter.mp hp |>.2)
          rw [tsum_geometric_of_lt_one (r := 1 / (p : ℝ)) (by positivity)
            (by simpa [one_div] using inv_lt_one_of_one_lt₀ hp_gt_one)]
          ring_nf
          rw [ ← mul_inv ]
          congr
          nlinarith only [
            inv_mul_cancel_left₀
              ( show ( p : ℝ ) ≠ 0 by
                  norm_cast
                  exact Nat.Prime.ne_zero ( Finset.mem_filter.mp hp |>.2 ) )
              ( p ^ Nat.log p n ),
            inv_mul_cancel₀
              ( show ( p : ℝ ) ≠ 0 by
                  norm_cast
                  exact Nat.Prime.ne_zero ( Finset.mem_filter.mp hp |>.2 ) ),
            show ( p : ℝ ) ≥ 2 by
              norm_cast
              exact Nat.Prime.two_le ( Finset.mem_filter.mp hp |>.2 ) ]
    -- Split the sum into two parts: one for primes $p \leq 13$ and one for primes $p > 13$.
    have h_split_sum : ∑ p ∈ Finset.filter Nat.Prime (Finset.range (n + 1)), (-Real.log (1 - 1 / (p : ℝ)) - ∑ k ∈ Finset.Icc 1 (Nat.log p n), 1 / (k * (p : ℝ) ^ k)) ≤ (∑ p ∈ Finset.filter Nat.Prime (Finset.range 14), 1 / ((Nat.log p n + 1) * (p - 1) * (p : ℝ) ^ (Nat.log p n))) + (∑ p ∈ Finset.filter Nat.Prime (Finset.Icc 17 (n)), 1 / ((1 + 1) * (p - 1) * (p : ℝ) ^ 1)) := by
      refine le_trans ( Finset.sum_le_sum h_tail_bound ) ?_;
      have h_split_sum : Finset.filter Nat.Prime (Finset.range (n + 1)) ⊆ Finset.filter Nat.Prime (Finset.range 14) ∪ Finset.filter Nat.Prime (Finset.Icc 17 n) := by
        simp +decide [ Finset.subset_iff ];
        exact fun p hp₁ hp₂ => if h : p < 14 then Or.inl ⟨ h, hp₂ ⟩ else Or.inr ⟨ ⟨ not_lt.mp fun h' => by interval_cases p <;> trivial, hp₁ ⟩, hp₂ ⟩;
      refine le_trans ( Finset.sum_le_sum_of_subset_of_nonneg h_split_sum ?_ ) ?_;
      · exact fun _ _ _ => one_div_nonneg.mpr ( mul_nonneg ( mul_nonneg ( by positivity ) ( sub_nonneg.mpr ( Nat.one_le_cast.mpr ( Nat.Prime.pos ( by aesop ) ) ) ) ) ( by positivity ) );
      · rw [ Finset.sum_union ];
        · gcongr;
          all_goals norm_num at *;
          any_goals linarith [ Nat.Prime.one_lt ( by tauto ) ];
          · exact mul_pos ( mul_pos two_pos ( sub_pos.mpr ( Nat.one_lt_cast.mpr ( by linarith ) ) ) ) ( Nat.cast_pos.mpr ( by linarith ) );
          · exact mul_nonneg ( by positivity ) ( sub_nonneg_of_le ( mod_cast Nat.Prime.pos ( by tauto ) ) );
          · exact Nat.le_log_of_pow_le ( by linarith ) ( by linarith );
          · exact Nat.le_log_of_pow_le ( by linarith ) ( by linarith );
        · exact Finset.disjoint_left.mpr fun x hx₁ hx₂ => by linarith [ Finset.mem_range.mp ( Finset.mem_filter.mp hx₁ |>.1 ), Finset.mem_Icc.mp ( Finset.mem_filter.mp hx₂ |>.1 ) ] ;
    -- For primes $p \leq 13$, we can bound the sum individually.
    have h_small_primes : ∑ p ∈ Finset.filter Nat.Prime (Finset.range 14), 1 / ((Nat.log p n + 1) * (p - 1) * (p : ℝ) ^ (Nat.log p n)) ≤ 1 / 50 := by
      norm_num [ Finset.sum_filter, Finset.sum_range_succ ];
      -- Since $n \geq 200$, we have $\log_2 n \geq 7$, $\log_3 n \geq 4$, $\log_5 n \geq 3$, $\log_7 n \geq 2$, $\log_{11} n \geq 2$, and $\log_{13} n \geq 2$.
      have h_log_bounds : Nat.log 2 n ≥ 7 ∧ Nat.log 3 n ≥ 4 ∧ Nat.log 5 n ≥ 3 ∧ Nat.log 7 n ≥ 2 ∧ Nat.log 11 n ≥ 2 ∧ Nat.log 13 n ≥ 2 := by
        exact ⟨ Nat.le_log_of_pow_le ( by norm_num ) ( by linarith ), Nat.le_log_of_pow_le ( by norm_num ) ( by linarith ), Nat.le_log_of_pow_le ( by norm_num ) ( by linarith ), Nat.le_log_of_pow_le ( by norm_num ) ( by linarith ), Nat.le_log_of_pow_le ( by norm_num ) ( by linarith ), Nat.le_log_of_pow_le ( by norm_num ) ( by linarith ) ⟩;
      refine le_trans ( add_le_add ( add_le_add ( add_le_add ( add_le_add ( add_le_add ( mul_le_mul_of_nonneg_left ( inv_anti₀ ( by positivity ) ( show ( Nat.log 2 n : ℝ ) + 1 ≥ 8 by norm_cast; linarith ) ) ( by positivity ) ) ( mul_le_mul_of_nonneg_left ( mul_le_mul_of_nonneg_left ( inv_anti₀ ( by positivity ) ( show ( Nat.log 3 n : ℝ ) + 1 ≥ 5 by norm_cast; linarith ) ) ( by positivity ) ) ( by positivity ) ) ) ( mul_le_mul_of_nonneg_left ( mul_le_mul_of_nonneg_left ( inv_anti₀ ( by positivity ) ( show ( Nat.log 5 n : ℝ ) + 1 ≥ 4 by norm_cast; linarith ) ) ( by positivity ) ) ( by positivity ) ) ) ( mul_le_mul_of_nonneg_left ( mul_le_mul_of_nonneg_left ( inv_anti₀ ( by positivity ) ( show ( Nat.log 7 n : ℝ ) + 1 ≥ 3 by norm_cast; linarith ) ) ( by positivity ) ) ( by positivity ) ) ) ( mul_le_mul_of_nonneg_left ( mul_le_mul_of_nonneg_left ( inv_anti₀ ( by positivity ) ( show ( Nat.log 11 n : ℝ ) + 1 ≥ 3 by norm_cast; linarith ) ) ( by positivity ) ) ( by positivity ) ) ) ( mul_le_mul_of_nonneg_left ( mul_le_mul_of_nonneg_left ( inv_anti₀ ( by positivity ) ( show ( Nat.log 13 n : ℝ ) + 1 ≥ 3 by norm_cast; linarith ) ) ( by positivity ) ) ( by positivity ) ) ) ?_ ; norm_num;
      exact le_trans ( add_le_add ( add_le_add ( add_le_add ( add_le_add ( add_le_add ( mul_le_mul_of_nonneg_right ( inv_anti₀ ( by positivity ) ( pow_le_pow_right₀ ( by norm_num ) h_log_bounds.1 ) ) ( by positivity ) ) ( mul_le_mul_of_nonneg_right ( inv_anti₀ ( by positivity ) ( pow_le_pow_right₀ ( by norm_num ) h_log_bounds.2.1 ) ) ( by positivity ) ) ) ( mul_le_mul_of_nonneg_right ( inv_anti₀ ( by positivity ) ( pow_le_pow_right₀ ( by norm_num ) h_log_bounds.2.2.1 ) ) ( by positivity ) ) ) ( mul_le_mul_of_nonneg_right ( inv_anti₀ ( by positivity ) ( pow_le_pow_right₀ ( by norm_num ) h_log_bounds.2.2.2.1 ) ) ( by positivity ) ) ) ( mul_le_mul_of_nonneg_right ( inv_anti₀ ( by positivity ) ( pow_le_pow_right₀ ( by norm_num ) h_log_bounds.2.2.2.2.1 ) ) ( by positivity ) ) ) ( mul_le_mul_of_nonneg_right ( inv_anti₀ ( by positivity ) ( pow_le_pow_right₀ ( by norm_num ) h_log_bounds.2.2.2.2.2 ) ) ( by positivity ) ) ) ( by norm_num );
    -- For primes $p > 13$, we can bound the sum using the fact that $\sum_{p \geq 17} \frac{1}{p(p-1)} \leq \frac{1}{32}$.
    have h_large_primes : ∑ p ∈ Finset.filter Nat.Prime (Finset.Icc 17 (n)), 1 / ((1 + 1) * (p - 1) * (p : ℝ)) ≤ 1 / 32 := by
      -- We'll use the fact that $\sum_{p \geq 17} \frac{1}{p(p-1)} \leq \frac{1}{32}$.
      have h_large_primes_bound : ∑ p ∈ Finset.Icc 17 n, (1 / ((p - 1) * (p : ℝ))) ≤ 1 / 16 := by
        -- We'll use the fact that $\sum_{p \geq 17} \frac{1}{p(p-1)}$ is a telescoping series.
        have h_telescoping : ∀ m : ℕ, 17 ≤ m → ∑ p ∈ Finset.Icc 17 m, (1 / ((p - 1) * (p : ℝ))) = 1 / 16 - 1 / (m : ℝ) := by
          intro m hm; induction hm <;> norm_num [ Finset.sum_Ioc_succ_top, (Nat.succ_eq_succ ▸ Finset.Icc_succ_left_eq_Ioc) ] at *;
          rw [ Finset.sum_Ioc_succ_top ( by linarith ), ‹∑ x ∈ Ioc 16 _, _ = _› ] ; norm_num;
          -- Combine and simplify the terms on the left-hand side.
          field_simp
          ring;
        exact h_telescoping n ( by linarith ) ▸ sub_le_self _ ( by positivity );
      norm_num [ ← mul_assoc, ← Finset.sum_mul _ _ _ ] at *;
      exact le_trans ( mul_le_mul_of_nonneg_right ( Finset.sum_le_sum_of_subset_of_nonneg ( Finset.filter_subset _ _ ) fun _ _ _ => mul_nonneg ( inv_nonneg.2 ( Nat.cast_nonneg _ ) ) ( inv_nonneg.2 ( sub_nonneg.2 ( Nat.one_le_cast.2 ( by linarith [ Finset.mem_Icc.1 ‹_› ] ) ) ) ) ) ( by norm_num ) ) ( by linarith );
    norm_num at * ; linarith;
  convert add_le_add_left h_sum_bound ( ∑ p ∈ Finset.filter Nat.Prime ( Finset.range ( n + 1 ) ), ∑ k ∈ Finset.Icc 1 ( Nat.log p n ), 1 / ( k * ( p : ℝ ) ^ k ) ) using 1;
  · unfold prodP; rw [ Real.log_prod ] <;> norm_num;
    exact fun p hp hp' => sub_ne_zero_of_ne <| by aesop;
  · rw [ add_comm, sumT ];
    -- Let's rewrite the sum $\sum_{m=2}^n \frac{\Lambda(m)}{m \log m}$ using the definition of $\Lambda$.
    have h_sum_eq : ∑ m ∈ Finset.Icc 2 n, (ArithmeticFunction.vonMangoldt m : ℝ) / (m * Real.log m) = ∑ p ∈ Finset.filter Nat.Prime (Finset.range (n + 1)), ∑ k ∈ Finset.Icc 1 (Nat.log p n), (ArithmeticFunction.vonMangoldt (p^k) : ℝ) / (p^k * Real.log (p^k)) := by
      have h_sum_eq : Finset.filter (fun m => ArithmeticFunction.vonMangoldt m ≠ 0) (Finset.Icc 2 n) = Finset.biUnion (Finset.filter Nat.Prime (Finset.range (n + 1))) (fun p => Finset.image (fun k => p^k) (Finset.Icc 1 (Nat.log p n))) := by
        ext m; simp [ArithmeticFunction.vonMangoldt];
        constructor;
        · rintro ⟨ ⟨ hm₁, hm₂ ⟩, hm₃, hm₄, hm₅, hm₆ ⟩;
          obtain ⟨ p, k, hp, hk, rfl ⟩ := hm₃;
          exact ⟨ p, ⟨ by linarith [ Nat.le_self_pow hk.ne' p ], hp.nat_prime ⟩, k, ⟨ hk, Nat.le_log_of_pow_le hp.nat_prime.one_lt hm₂ ⟩, rfl ⟩;
        · rintro ⟨ p, ⟨ hp₁, hp₂ ⟩, k, ⟨ hk₁, hk₂ ⟩, rfl ⟩;
          exact ⟨ ⟨ one_lt_pow₀ hp₂.one_lt ( by linarith ), Nat.pow_le_of_le_log ( by linarith ) hk₂ ⟩, hp₂.isPrimePow.pow ( by linarith ), Nat.ne_of_gt ( Nat.minFac_pos _ ), ne_of_gt ( one_lt_pow₀ hp₂.one_lt ( by linarith ) ), by linarith ⟩;
      have h_sum_eq : ∑ m ∈ Finset.Icc 2 n, (ArithmeticFunction.vonMangoldt m : ℝ) / (m * Real.log m) = ∑ m ∈ Finset.filter (fun m => ArithmeticFunction.vonMangoldt m ≠ 0) (Finset.Icc 2 n), (ArithmeticFunction.vonMangoldt m : ℝ) / (m * Real.log m) := by
        rw [ Finset.sum_filter_of_ne ] ; aesop;
      rw [ h_sum_eq, ‹ { m ∈ Icc 2 n | Λ m ≠ 0 } = _ ›, Finset.sum_biUnion ];
      · exact Finset.sum_congr rfl fun p hp => by rw [ Finset.sum_image <| by intros a ha b hb hab; exact Nat.pow_right_injective ( Nat.Prime.one_lt <| Finset.mem_filter.mp hp |>.2 ) hab ] ; norm_cast;
      · intros p hp q hq hpq; simp_all +decide [ Finset.disjoint_left ];
        intro a x hx₁ hx₂ hx₃ y hy₁ hy₂ hy₃; subst_vars; have := Nat.Prime.dvd_of_dvd_pow hp.2 ( hy₃.symm ▸ dvd_pow_self _ ( by linarith ) ) ; simp_all +decide [ Nat.prime_dvd_prime_iff_eq ] ;
    rw [ h_sum_eq ];
    refine congr rfl ( Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun k hk => ?_ )
    rw [ ArithmeticFunction.vonMangoldt_apply ];
    rw [ if_pos ];
    · rw [ Nat.pow_minFac ] <;> norm_num [ Nat.Prime.ne_zero ( Finset.mem_filter.mp hp |>.2 ) ];
      · rw [ Nat.Prime.minFac_eq ( Finset.mem_filter.mp hp |>.2 ) ] ; ring_nf;
        rw [ mul_inv_cancel₀ ( ne_of_gt ( Real.log_pos ( Nat.one_lt_cast.mpr ( Nat.Prime.one_lt ( Finset.mem_filter.mp hp |>.2 ) ) ) ) ), one_mul ];
      · grind;
    · exact Nat.Prime.isPrimePow ( Finset.mem_filter.mp hp |>.2 ) |> fun h => h.pow ( by linarith [ Finset.mem_Icc.mp hk ] )

/- ### Helper lemmas for sumT_sub_199_bound -/

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma log_factorial_ge' (n : ℕ) (hn : 1 ≤ n) :
    Real.log (n.factorial) ≥ n * Real.log n - n + 1 := by
  induction hn <;> simp_all +decide [ Nat.factorial ]
  rw [ Real.log_mul ( by positivity ) ( by positivity ) ]
  have h_log : ∀ m : ℕ, 1 ≤ m → Real.log (m + 1) ≤ Real.log m + 1 / m := by
    intro m hm; rw [ Real.log_le_iff_le_exp ( by positivity ) ] ; rw [ Real.exp_add, Real.exp_log ( by positivity ) ]
    nlinarith [ Real.add_one_le_exp ( 1 / ( m : ℝ ) ), one_div_mul_cancel ( by positivity : ( m : ℝ ) ≠ 0 ) ]
  have := h_log _ ‹_›; norm_num at *; nlinarith [ inv_mul_cancel₀ ( by positivity : ( ( Nat.cast:ℕ →ℝ ) ‹_› ) ≠ 0 ) ]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma sumS_ge_log_sub_one (n : ℕ) (hn : 2 ≤ n) :
    sumS n ≥ Real.log n - 1 := by
  have h_sum_floor : ∑ m ∈ Finset.Icc 1 n, vonMangoldt m * Nat.floor (n / m) = Real.log (Nat.factorial n) := by
    have h_sum_floor : ∑ k ∈ Finset.Icc 1 n, ∑ d ∈ Nat.divisors k, vonMangoldt d = Real.log (Nat.factorial n) := by
      have h_sum_floor : ∀ k ∈ Finset.Icc 1 n, ∑ d ∈ Nat.divisors k, vonMangoldt d = Real.log k := by
        exact fun _ _ => vonMangoldt_sum
      rw [ Finset.sum_congr rfl h_sum_floor ]
      exact Nat.recOn n ( by norm_num ) fun n ih => by simp_all +decide [ Nat.factorial_succ, Finset.sum_Ioc_succ_top, (Nat.succ_eq_succ ▸ Finset.Icc_succ_left_eq_Ioc) ] ; rw [ Real.log_mul ( by positivity ) ( by positivity ) ] ; linarith
    have h_interchange : ∑ k ∈ Finset.Icc 1 n, ∑ d ∈ Nat.divisors k, vonMangoldt d = ∑ d ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n, vonMangoldt d * (if d ∣ k then 1 else 0) := by
      rw [ Finset.sum_comm, Finset.sum_congr rfl ]
      simp +contextual [ Finset.sum_ite ]
      intro x hx₁ hx₂; rw [ ← Finset.sum_subset ( show x.divisors ⊆ Finset.filter ( fun d => d ∣ x ) ( Finset.Icc 1 n ) from fun y hy => Finset.mem_filter.mpr ⟨ Finset.mem_Icc.mpr ⟨ Nat.pos_of_mem_divisors hy, Nat.le_trans ( Nat.le_of_dvd hx₁ <| Nat.dvd_of_mem_divisors hy ) hx₂ ⟩, Nat.dvd_of_mem_divisors hy ⟩ ) ] ; aesop
    have h_inner : ∀ d ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n, (if d ∣ k then 1 else 0) = Nat.floor (n / d) := by
      intros d hd
      have h_divisors : Finset.filter (fun k => d ∣ k) (Finset.Icc 1 n) = Finset.image (fun k => d * k) (Finset.Icc 1 (n / d)) := by
        ext k; simp [Finset.mem_image]
        exact ⟨ fun h => ⟨ k / d, ⟨ Nat.div_pos ( Nat.le_of_dvd h.1.1 h.2 ) ( Finset.mem_Icc.mp hd |>.1 ), Nat.div_le_div_right h.1.2 ⟩, Nat.mul_div_cancel' h.2 ⟩, by rintro ⟨ a, ⟨ ha₁, ha₂ ⟩, rfl ⟩ ; exact ⟨ ⟨ by nlinarith [ Finset.mem_Icc.mp hd |>.1 ], by nlinarith [ Finset.mem_Icc.mp hd |>.2, Nat.div_mul_le_self n d ] ⟩, by norm_num ⟩ ⟩
      simp_all +decide [ Finset.sum_ite ]
      rw [ Finset.card_image_of_injective _ fun x y hxy => mul_left_cancel₀ ( by linarith ) hxy ] ; aesop
    simp_all +decide [ Finset.sum_ite ]
    exact Eq.trans ( Finset.sum_congr rfl fun x hx => by rw [ h_inner x ( Finset.mem_Icc.mp hx |>.1 ) ( Finset.mem_Icc.mp hx |>.2 ) ] ; ring ) h_sum_floor
  have h_floor_le : ∑ m ∈ Finset.Icc 1 n, vonMangoldt m * Nat.floor (n / m) ≤ n * ∑ m ∈ Finset.Icc 1 n, vonMangoldt m / (m : ℝ) := by
    rw [ Finset.mul_sum _ _ _ ] ; refine Finset.sum_le_sum fun x hx => ?_ ; rcases eq_or_ne x 0 with rfl | hx' <;> simp_all +decide ; ring_nf
    rw [ mul_assoc ] ; exact mul_le_mul_of_nonneg_left ( by rw [ ← div_eq_mul_inv ] ; exact ( by rw [ le_div_iff₀ ( by positivity ) ] ; norm_cast; linarith [ Nat.div_mul_le_self n x ] ) ) ( by exact ( by exact ( by exact ( by exact ( by exact ( by exact ( by exact ( by exact ( by exact ( by exact ( by exact ( by exact ( by exact ( by exact ( by exact by rw [ ArithmeticFunction.vonMangoldt_apply ] ; positivity ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
  have h_sum_eq : ∑ m ∈ Finset.Icc 1 n, vonMangoldt m / (m : ℝ) = sumS n := by
    rw [ Finset.Icc_eq_cons_Ioc ( by linarith ), Finset.sum_cons ] ; aesop
  nlinarith [ show ( n : ℝ ) ≥ 2 by norm_cast, Real.log_le_sub_one_of_pos ( by positivity : 0 < ( n : ℝ ) ), log_factorial_ge' n ( by linarith ) ]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma sumS_mono {a b : ℕ} (h : a ≤ b) : sumS a ≤ sumS b := by
  exact Finset.sum_le_sum_of_subset_of_nonneg ( Finset.Icc_subset_Icc_right h ) fun _ _ _ ↦ div_nonneg ( by
    exact_mod_cast ArithmeticFunction.vonMangoldt_nonneg ) ( by norm_cast; linarith [ Finset.mem_Icc.mp ‹_› ] )

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma div_sub_le_log_sub' {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (b - a) / b ≤ Real.log b - Real.log a := by
  have h_mul : b - a ≤ b * (Real.log b - Real.log a) := by
    have := Real.log_le_sub_one_of_pos ( div_pos ha ( show 0 < b by linarith ) )
    rw [ Real.log_div ] at this <;> nlinarith [ mul_div_cancel₀ a ( by linarith : b ≠ 0 ) ]
  rwa [ div_le_iff₀' ( by linarith ) ]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma sum_log_ratio_le_log_log' (a n : ℕ) (ha : 3 ≤ a) (hn : a ≤ n) :
    ∑ m ∈ Finset.Ico a n,
      (Real.log (↑m + 1) - Real.log m) / Real.log (↑m + 1) ≤
    Real.log (Real.log n) - Real.log (Real.log a) := by
  have h_term : ∀ m ∈ Finset.Ico a n, (Real.log (m + 1) - Real.log m) / Real.log (m + 1) ≤ Real.log (Real.log (m + 1)) - Real.log (Real.log m) := by
    intro m hm
    rw [ ← Real.log_div ( ne_of_gt <| Real.log_pos <| by norm_cast; linarith [ Finset.mem_Ico.mp hm ] ) ( ne_of_gt <| Real.log_pos <| by norm_cast; linarith [ Finset.mem_Ico.mp hm ] ) ]
    convert Real.one_sub_inv_le_log_of_pos _ using 1
    · rw [ inv_div, sub_div, div_self <| ne_of_gt <| Real.log_pos <| by norm_cast; linarith [ Finset.mem_Ico.mp hm ] ]
    · exact div_pos ( Real.log_pos ( by norm_cast; linarith [ Finset.mem_Ico.mp hm ] ) ) ( Real.log_pos ( by norm_cast; linarith [ Finset.mem_Ico.mp hm ] ) )
  calc
    ∑ m ∈ Finset.Ico a n,
        (Real.log (↑m + 1) - Real.log m) / Real.log (↑m + 1)
        ≤ ∑ m ∈ Finset.Ico a n,
            (Real.log (Real.log (m + 1)) - Real.log (Real.log m)) :=
      Finset.sum_le_sum h_term
    _ = Real.log (Real.log n) - Real.log (Real.log a) := by
      let F : ℕ → ℝ := fun m => Real.log (Real.log m)
      have htel : ∑ m ∈ Finset.Ico a n, (F (m + 1) - F m) = F n - F a := by
        induction n, hn using Nat.le_induction with
        | base =>
            simp [F]
        | succ n hn ih =>
            rw [Finset.sum_Ico_succ_top hn,
              ih (fun m hm => h_term m (Finset.mem_Ico.mpr
                ⟨(Finset.mem_Ico.mp hm).1, Nat.lt_succ_of_lt (Finset.mem_Ico.mp hm).2⟩))]
            ring
      simpa [F, Nat.cast_add, Nat.cast_one] using htel

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma log_200_ge' : Real.log 200 ≥ 1418 / 270 := by
  have h_log_200 : Real.log 200 = 3 * Real.log 2 + 2 * Real.log 5 := by
    norm_num [ ← Real.log_rpow, ← Real.log_mul ]
  rw [ h_log_200, show ( 5 : ℝ ) = 2 ^ 2 * 1.25 by norm_num, Real.log_mul, Real.log_pow ] <;> ring_nf <;> norm_num
  have := Real.log_two_gt_d9 ; norm_num at * ; have := Real.log_inv ( 5 / 4 ) ; norm_num at * ; linarith [ Real.log_le_sub_one_of_pos ( show 0 < 4 / 5 by norm_num ) ]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma abel_identity_sumT (n : ℕ) (hn : 200 ≤ n) :
    ∑ m ∈ Finset.Icc 200 n, (Λ m) / (m * Real.log m) = ((sumS n) - (sumS 199)) / Real.log n + ∑ m ∈ Finset.Ico 200 n, ((sumS m) - (sumS 199)) * (1 / Real.log m - 1 / Real.log (m + 1)) := by
  induction hn with
  | refl =>
    simp [sumS]
    rw [ show ( Finset.Icc 2 200 : Finset ℕ ) = Finset.Icc 2 199 ∪ { 200 } by decide, Finset.sum_union ] <;> norm_num ; ring
  | step hk ih =>
    rename_i k
    simp_all +decide [(Nat.succ_eq_succ ▸ Finset.Icc_succ_left_eq_Ioc)]
    rw [ Finset.sum_Ioc_succ_top ( by linarith ), ‹∑ x ∈ Ioc 199 k, _ = _› ]
    rw [ Finset.sum_Ico_succ_top ( by linarith ), show sumS ( k + 1 ) = sumS k + Λ ( k + 1 ) / ( k + 1 : ℝ ) from ?_ ]
    · norm_num [ div_eq_mul_inv ] ; ring
    · exact_mod_cast Finset.sum_Ioc_succ_top ( by linarith ) _

/-
T(n) - T(199) ≤ log(log n) - log(log 199) + 27/100, using Abel summation and S(m) ≤ log m + 0.418
-/
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma sumT_sub_199_bound (n : ℕ) (hn : 200 ≤ n) :
    sumT n ≤ sumT 199 + Real.log (Real.log ↑n) - Real.log (Real.log 199) + 27/100 := by
  -- Step 1: Split sumT
  have h_split : sumT n = sumT 199 + ∑ m ∈ Finset.Icc 200 n, vonMangoldt m / (m * Real.log m) := by
    unfold sumT; erw [ Finset.sum_Ico_consecutive ] <;> norm_cast ; linarith
  rw [h_split]
  -- Step 2: Abel summation identity
  have h_identity := abel_identity_sumT n hn
  -- Step 3: Bound the Abel sum terms
  have h_bound : (∑ m ∈ Finset.Ico 200 n, ((sumS m) - (sumS 199)) * (1 / Real.log m - 1 / Real.log (m + 1))) ≤ (∑ m ∈ Finset.Ico 200 n, ((Real.log m - Real.log 199 + 1.418) * (1 / Real.log m - 1 / Real.log (m + 1)))) := by
    refine Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_right ?_ ?_ <;> norm_num at *
    · have := sumS_le_logn_plus m ( by linarith ) ; ( have := sumS_ge_log_sub_one 199 ( by norm_num ) ; ( norm_num at * ; linarith ) )
    · exact inv_anti₀ ( Real.log_pos <| by norm_cast; linarith ) ( Real.log_le_log ( by norm_cast; linarith ) <| by linarith )
  -- Step 4: Expand and telescope the sum
  have h_expand : ∑ m ∈ Finset.Ico 200 n, ((Real.log m - Real.log 199 + 1.418) * (1 / Real.log m - 1 / Real.log (m + 1))) = ∑ m ∈ Finset.Ico 200 n, ((Real.log (m + 1) - Real.log m) / Real.log (m + 1)) + (1.418 - Real.log 199) * (1 / Real.log 200 - 1 / Real.log n) := by
    have h_expand : ∀ m ∈ Finset.Ico 200 n, ((Real.log m - Real.log 199 + 1.418) * (1 / Real.log m - 1 / Real.log (m + 1))) = ((Real.log (m + 1) - Real.log m) / Real.log (m + 1)) + (1.418 - Real.log 199) * (1 / Real.log m - 1 / Real.log (m + 1)) := by
      intro m hm; ring_nf
      rw [ mul_inv_cancel₀ ( ne_of_gt ( Real.log_pos ( by norm_cast; linarith [ Finset.mem_Ico.mp hm ] ) ) ), mul_inv_cancel₀ ( ne_of_gt ( Real.log_pos ( by norm_cast; linarith [ Finset.mem_Ico.mp hm ] ) ) ) ] ; ring
    rw [ Finset.sum_congr rfl h_expand, Finset.sum_add_distrib ]
    norm_num [ Finset.sum_Ico_eq_sum_range ]
    rw [ ← Finset.mul_sum _ _ _ ]
    exact congrArg _ ( by convert Finset.sum_range_sub' _ _ using 3 <;> push_cast [ Nat.cast_sub hn ] <;> ring_nf )
  -- Step 5: Apply log ratio telescoping bound
  have h_log_ratio : ∑ m ∈ Finset.Ico 200 n, ((Real.log (m + 1) - Real.log m) / Real.log (m + 1)) ≤ Real.log (Real.log n) - Real.log (Real.log 200) := by
    simpa using sum_log_ratio_le_log_log' 200 n ( by norm_num ) hn
  -- Step 6: Bound the boundary term
  have h_sumS_le : (sumS n - sumS 199) / Real.log n ≤ (Real.log n + 0.418 - (Real.log 199 - 1)) / Real.log n := by
    gcongr
    · exact sumS_le_logn_plus n hn
    · exact sumS_ge_log_sub_one 199 ( by norm_num )
  -- Step 7: Numerical bound
  have h_num : 1 + (1.418 - Real.log 199) / Real.log 200 + Real.log (Real.log 199) - Real.log (Real.log 200) ≤ 27 / 100 := by
    have h_log_diff : Real.log (Real.log 200) - Real.log (Real.log 199) ≥ (Real.log 200 - Real.log 199) / Real.log 200 := by
      exact div_sub_le_log_sub' ( show 0 < Real.log 199 by positivity ) ( show Real.log 199 ≤ Real.log 200 by gcongr ; norm_num )
    ring_nf at *
    nlinarith [ inv_mul_cancel₀ ( show Real.log 200 ≠ 0 by positivity ), Real.log_pos ( show 199 > 1 by norm_num ), Real.log_lt_log ( by norm_num ) ( show 200 > 199 by norm_num ), show Real.log 200 ≥ 1418 / 270 from log_200_ge' ]
  -- Step 8: Combine all bounds
  ring_nf at *
  nlinarith [ inv_pos.mpr ( Real.log_pos ( show ( n : ℝ ) > 1 by norm_cast; linarith ) ), inv_pos.mpr ( Real.log_pos ( show ( 200 : ℝ ) > 1 by norm_num ) ), mul_inv_cancel₀ ( ne_of_gt ( Real.log_pos ( show ( n : ℝ ) > 1 by norm_cast; linarith ) ) ), mul_inv_cancel₀ ( ne_of_gt ( Real.log_pos ( show ( 200 : ℝ ) > 1 by norm_num ) ) ), Real.log_pos ( show ( n : ℝ ) > 1 by norm_cast; linarith ), Real.log_pos ( show ( 200 : ℝ ) > 1 by norm_num ) ]

/-
Computational upper bound on T(199)
-/
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma sumT_199_lt : sumT 199 < 23/10 := by
  -- By definition of sumT, we can rewrite the sum as a sum over prime powers.
  have h_sum_prime_powers : ∀ n : ℕ, sumT n = ∑ p ∈ Finset.filter Nat.Prime (Finset.Icc 2 n), ∑ k ∈ Finset.Icc 1 (Nat.log p n), (1 / (p^k * k : ℝ)) := by
    intro n
    have h_sumT_prime_powers : ∀ m ∈ Finset.Icc 2 n, vonMangoldt m = ∑ p ∈ Finset.filter Nat.Prime (Finset.Icc 2 n), ∑ k ∈ Finset.Icc 1 (Nat.log p n), (if m = p^k then Real.log p else 0) := by
      intro m hm
      by_cases hm_prime_power : ∃ p k : ℕ, Nat.Prime p ∧ k ≥ 1 ∧ m = p^k ∧ p^k ≤ n;
      · obtain ⟨ p, k, hp, hk, rfl, hk' ⟩ := hm_prime_power; simp +decide [Finset.sum_ite] ;
        rw [ Finset.sum_eq_single p ];
        · rw [ Finset.card_eq_one.mpr ] <;> norm_num [ hp, hk ];
          · rw [vonMangoldt_apply_pow (by omega), vonMangoldt_apply_prime hp];
          · exact ⟨ k, Finset.eq_singleton_iff_unique_mem.mpr ⟨ Finset.mem_filter.mpr ⟨ Finset.mem_Icc.mpr ⟨ hk, Nat.le_log_of_pow_le hp.one_lt hk' ⟩, rfl ⟩, fun x hx => Nat.pow_right_injective hp.one_lt <| Finset.mem_filter.mp hx |>.2.symm ⟩ ⟩;
        · intro q hq hqp; simp_all +decide [ Finset.ext_iff ] ;
          exact Or.inl fun a ha₁ ha₂ ha₃ => hqp <| by have := congr_arg ( ·.factorization ( q : ℕ ) ) ha₃; norm_num at this; have := congr_arg ( ·.factorization ( p : ℕ ) ) ha₃; norm_num at this; aesop;
        · exact fun h => False.elim <| h <| Finset.mem_filter.mpr ⟨ Finset.mem_Icc.mpr ⟨ hp.two_le, by linarith [ pow_le_pow_right₀ hp.one_lt.le hk ] ⟩, hp ⟩;
      · rw [ ArithmeticFunction.vonMangoldt_apply ];
        rw [ if_neg ];
        · exact Eq.symm ( Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun k hk => if_neg fun h => hm_prime_power ⟨ p, k, Finset.mem_filter.mp hp |>.2, Finset.mem_Icc.mp hk |>.1, h, by linarith [ Finset.mem_Icc.mp hm, Finset.mem_Icc.mp hk |>.2, Nat.pow_log_le_self p ( show m ≠ 0 by linarith [ Finset.mem_Icc.mp hm ] ) ] ⟩ );
        · contrapose! hm_prime_power;
          rw [ isPrimePow_nat_iff ] at hm_prime_power ; aesop;
    -- By interchanging the order of summation, we can rewrite the sum.
    have h_interchange : ∑ m ∈ Finset.Icc 2 n, (∑ p ∈ Finset.filter Nat.Prime (Finset.Icc 2 n), ∑ k ∈ Finset.Icc 1 (Nat.log p n), (if m = p^k then Real.log p else 0)) / (m * Real.log m) = ∑ p ∈ Finset.filter Nat.Prime (Finset.Icc 2 n), ∑ k ∈ Finset.Icc 1 (Nat.log p n), (Real.log p) / (p^k * Real.log (p^k)) := by
      simp +decide only [Finset.sum_div _ _ _];
      rw [ Finset.sum_comm, Finset.sum_congr rfl ];
      intro p hp; rw [ Finset.sum_comm ] ; simp +decide [ div_eq_mul_inv ] ;
      exact Finset.sum_congr rfl fun x hx => if_pos ⟨ le_trans ( Nat.Prime.two_le ( Finset.mem_filter.mp hp |>.2 ) ) ( Nat.le_self_pow ( by linarith [ Finset.mem_Icc.mp hx ] ) _ ), Nat.pow_le_of_le_log ( by linarith [ Finset.mem_Icc.mp ( Finset.mem_filter.mp hp |>.1 ) ] ) ( by linarith [ Finset.mem_Icc.mp hx ] ) ⟩;
    convert h_interchange using 2;
    · exact Finset.sum_congr rfl fun x hx => h_sumT_prime_powers x hx ▸ rfl;
    · norm_num [ div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm ];
      exact Finset.sum_congr rfl fun _ _ => by rw [ mul_inv_cancel₀ ( ne_of_gt ( Real.log_pos ( Nat.one_lt_cast.mpr ( Nat.Prime.one_lt ( by aesop ) ) ) ) ) ] ; ring;
  rw [ h_sum_prime_powers ];
  norm_num [ Finset.sum_Ioc_succ_top, (Nat.succ_eq_succ ▸ Finset.Icc_succ_left_eq_Ioc) ] at *;
  rw [ show ( Finset.filter Nat.Prime ( Finset.Ioc 1 199 ) ) = { 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199 } by decide ] ; simp +decide ;
  norm_num [ Finset.sum_Ioc_succ_top, (Nat.succ_eq_succ ▸ Finset.Icc_succ_left_eq_Ioc) ] at *

/-
Lower bound on log(log 199)
-/
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma log_log_199_gt : Real.log (Real.log 199) > 163/100 := by
  -- We'll use that $Real.log 199 > 5.11$.
  have h_log_199 : Real.log 199 > 5.11 := by
    norm_num [ Real.lt_log_iff_exp_lt ];
    -- We can raise both sides to the power of 100 to remove the fraction.
    suffices h_exp : Real.exp 511 < 199 ^ 100 by
      contrapose! h_exp;
      exact le_trans ( pow_le_pow_left₀ ( by norm_num ) h_exp 100 ) ( by norm_num [ ← Real.exp_nat_mul ] );
    have := Real.exp_one_lt_d9.le;
    -- We can raise both sides to the power of 511 to remove the fraction.
    have : Real.exp 511 ≤ (2.7182818286 : ℝ) ^ 511 := by
      exact le_trans ( by norm_num [ ← Real.exp_nat_mul ] ) ( pow_le_pow_left₀ ( by positivity ) this _ );
    grind;
  refine lt_of_lt_of_le ?_ ( Real.log_le_log ( by positivity ) h_log_199.le )
  rw [ div_lt_iff₀' ] <;> norm_num [ ← Real.log_rpow, Real.lt_log_iff_exp_lt ];
  have := Real.exp_one_lt_d9.le ; norm_num1 at * ; rw [ show Real.exp 163 = ( Real.exp 1 ) ^ 163 by rw [ ← Real.exp_nat_mul ] ; norm_num ] ; exact lt_of_le_of_lt ( pow_le_pow_left₀ ( by positivity ) this _ ) ( by norm_num )

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma neg_log_prodP_bound (n : ℕ) (hn : 200 ≤ n) :
    -Real.log (prodP n) < Real.log (Real.log n) + 1.095 := by
  have h1 := neg_log_prodP_le_sumT_plus n hn
  have h2 := sumT_sub_199_bound n hn
  have h3 := sumT_199_lt
  have h4 := log_log_199_gt
  -- -log P(n) ≤ T(n) + 1/10
  --           ≤ T(199) + log(log n) - log(log 199) + 27/100 + 1/10
  --           < 23/10 + log(log n) - 163/100 + 27/100 + 1/10
  --           = log(log n) + (2300 + 270 + 100 - 1630)/1000
  --           = log(log n) + 1040/1000 = log(log n) + 1.04
  --           < log(log n) + 1.095
  linarith

/- # Finite Check -/

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma prodP_le_of_le {m n : ℕ} (h : m ≤ n) : prodP n ≤ prodP m := by
  unfold prodP;
  rw [ ← Finset.prod_sdiff ( Finset.filter_subset_filter _ <| Finset.range_mono <| Nat.succ_le_succ h ) ];
  exact mul_le_of_le_one_left ( Finset.prod_nonneg fun _ _ => sub_nonneg.2 <| div_le_self zero_le_one <| mod_cast Nat.Prime.pos <| by aesop ) <| Finset.prod_le_one ( fun _ _ => sub_nonneg.2 <| div_le_self zero_le_one <| mod_cast Nat.Prime.pos <| by aesop ) fun _ _ => sub_le_self _ <| by positivity;

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma mertens_finite_check (n : ℕ) (hn3 : 3 ≤ n) (hn199 : n ≤ 199) :
    1 / (3 * Real.log n) ≤ prodP n := by
  by_cases hn : n ≤ 10;
  · interval_cases n <;> norm_num [ Finset.prod_filter, Finset.prod_range_succ, prodP ];
    any_goals rw [ inv_mul_le_iff₀ ( by positivity ) ];
    any_goals rw [ inv_le_comm₀ ] <;> norm_num [ Real.le_log_iff_exp_le ];
    any_goals rw [ ← div_le_iff₀ ] <;> norm_num [ Real.le_log_iff_exp_le ];
    any_goals positivity;
    any_goals have := Real.exp_one_lt_d9.le; norm_num1 at *; rw [ show ( 5 : ℝ ) / 4 = 1 + 1 / 4 by norm_num, Real.exp_add ] ; nlinarith [ Real.exp_pos ( 1 / 4 ), Real.exp_neg ( 1 / 4 ), mul_inv_cancel₀ ( ne_of_gt ( Real.exp_pos ( 1 / 4 ) ) ), Real.add_one_le_exp ( 1 / 4 ), Real.add_one_le_exp ( - ( 1 / 4 ) ) ];
    any_goals have := Real.exp_one_lt_d9.le; norm_num1 at *; rw [ show ( 35 / 24 : ℝ ) = 1 + 11 / 24 by norm_num, Real.exp_add ] ; nlinarith [ Real.exp_pos ( 11 / 24 ), Real.exp_neg ( 11 / 24 ), mul_inv_cancel₀ ( ne_of_gt ( Real.exp_pos ( 11 / 24 ) ) ), Real.add_one_le_exp ( 11 / 24 ), Real.add_one_le_exp ( - ( 11 / 24 ) ) ];
    · exact Real.exp_one_lt_d9.le.trans <| by norm_num;
    · exact Real.exp_one_lt_d9.le.trans ( by norm_num );
  · by_cases hn : n ≤ 30;
    · -- For $11 \leq n \leq 30$, we use the fact that $prodP(n) \geq prodP(30)$ and $prodP(30) \geq 1/7$.
      have h_prod_bound : prodP n ≥ prodP 30 := by
        exact prodP_le_of_le hn
      have h_prod_30 : prodP 30 ≥ 1 / 7 := by
        unfold prodP; norm_num [ Finset.prod_filter, Finset.prod_range_succ ] ;
      have h_log_bound : 7 ≤ 3 * Real.log 11 := by
        norm_num [ ← Real.log_rpow, Real.le_log_iff_exp_le ] at *;
        have := Real.exp_one_lt_d9.le ; norm_num1 at * ; rw [ show Real.exp 7 = ( Real.exp 1 ) ^ 7 by rw [ ← Real.exp_nat_mul ] ; norm_num ] ; exact le_trans ( pow_le_pow_left₀ ( by positivity ) this _ ) ( by norm_num ) ;
      have h_final : 1 / (3 * Real.log n) ≤ 1 / 7 := by
        exact one_div_le_one_div_of_le ( by positivity ) ( by linarith [ Real.log_le_log ( by positivity ) ( show ( n : ℝ ) ≥ 11 by norm_cast; linarith ) ] )
      exact le_trans h_final (le_trans h_prod_30 h_prod_bound);
    · have h_prodP_199 : prodP 199 ≥ 1 / 10 := by
        unfold prodP; norm_num;
        norm_num [ Finset.prod_filter, Finset.prod_range_succ ];
      have h_log_bound : Real.log n ≥ 10 / 3 := by
        rw [ ge_iff_le, div_le_iff₀' ] <;> norm_num;
        rw [ ← Real.log_rpow, Real.le_log_iff_exp_le ] <;> norm_cast <;> try linarith;
        · exact le_trans ( by have := Real.exp_one_lt_d9.le; norm_num1 at *; rw [ show Real.exp 10 = ( Real.exp 1 ) ^ 10 by rw [ ← Real.exp_nat_mul ] ; norm_num ] ; exact le_trans ( pow_le_pow_left₀ ( by positivity ) this _ ) ( by norm_num ) ) ( Nat.cast_le.mpr ( Nat.pow_le_pow_left ( show n ≥ 31 by linarith ) 3 ) );
        · positivity;
      exact le_trans ( by rw [ div_le_iff₀ ] <;> linarith ) ( h_prodP_199.trans ( prodP_le_of_le ( by linarith ) ) )

/- # Main Theorem -/

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
theorem mertens_third_theorem (n : ℕ) (hn : 3 ≤ n) :
    1 / (3 * Real.log n) ≤ ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ)) := by
  by_cases hn2 : n ≥ 200;
  · have := neg_log_prodP_bound n hn2;
    -- Exponentiating both sides, we get $prodP n > \frac{1}{3 \log n}$.
    have h_exp : prodP n > 1 / (3 * Real.log n) := by
      have h_exp : Real.log (prodP n) > -Real.log (3 * Real.log n) := by
        rw [ Real.log_mul ] <;> norm_num;
        · have h_log3 : Real.log 3 > 1.095 := by
            norm_num [ Real.log_lt_log ];
            rw [ div_lt_iff₀' ] <;> norm_num [ ← Real.log_rpow, Real.lt_log_iff_exp_lt ];
            have := Real.exp_one_lt_d9.le ; norm_num1 at * ; rw [ show Real.exp 219 = ( Real.exp 1 ) ^ 219 by rw [ ← Real.exp_nat_mul ] ; norm_num ] ; exact lt_of_le_of_lt ( pow_le_pow_left₀ ( by positivity ) this _ ) ( by norm_num );
          linarith;
        · grind;
      rw [ gt_iff_lt, Real.lt_log_iff_exp_lt ] at h_exp;
      · simpa [ Real.exp_neg, Real.exp_log ( show 0 < 3 * Real.log n by exact mul_pos zero_lt_three ( Real.log_pos ( by norm_cast; linarith ) ) ) ] using h_exp;
      · exact Finset.prod_pos fun p hp => sub_pos.mpr <| by rw [ div_lt_iff₀ ] <;> norm_cast <;> linarith [ Finset.mem_filter.mp hp, Nat.Prime.two_le <| Finset.mem_filter.mp hp |>.2 ] ;
    exact h_exp.le;
  · -- Apply the finite check lemma to conclude the proof.
    apply mertens_finite_check n hn (by linarith)


noncomputable section

section
/-- Primes up to x -/
def primesUpTo (x : ℝ) : Finset ℕ :=
  (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime

open Finset BigOperators Nat Real

/-- S[p] = {s ∈ S : p ∣ s} -/
def sdiv (S : Finset ℕ) (p : ℕ) : Finset ℕ := S.filter (p ∣ ·)

/-- p⁻¹S[p] = {s/p : s ∈ S, p ∣ s} -/
def sinv (S : Finset ℕ) (p : ℕ) : Finset ℕ := (sdiv S p).image (· / p)

/-- A pair (A,B) is n-admissible if A,B ⊆ [n] and (a,b) ↦ ab is injective on A × B -/
def ProductAdmissible (n : ℕ) (A B : Finset ℕ) : Prop :=
  A ⊆ Finset.Icc 1 n ∧ B ⊆ Finset.Icc 1 n ∧
  ∀ a₁ ∈ A, ∀ b₁ ∈ B, ∀ a₂ ∈ A, ∀ b₂ ∈ B,
    a₁ * b₁ = a₂ * b₂ → a₁ = a₂ ∧ b₁ = b₂

/-- Y_{λ,k} = 2λ^k -/
def Y_val (lam : ℝ) (k : ℕ) : ℝ := 2 * lam ^ k

/-- Primes in [Y_{λ,k}, Y_{λ,k+1}), as a Finset. -/
def I_layer (lam : ℝ) (k : ℕ) : Finset ℕ :=
  (Finset.Ico ⌈Y_val lam k⌉₊ ⌈Y_val lam (k + 1)⌉₊).filter Nat.Prime

/-- N_{λ,k} = |I_{λ,k}| -/
def N_layer (lam : ℝ) (k : ℕ) : ℕ := (I_layer lam k).card

/-- M_{λ,k} = ∏_{p ≤ Y_{λ,k+1}} (1 - 1/p) -/
def M_layer (lam : ℝ) (k : ℕ) : ℝ :=
  ∏ p ∈ primesUpTo (Y_val lam (k + 1)), (1 - 1 / (p : ℝ))

/-- E_{λ,k}(r) = max over T ⊆ I_{λ,k} with |T| ≤ r of ∏_{p∈T} (1-1/p)⁻¹ -/
def E_val (lam : ℝ) (k : ℕ) (r : ℕ) : ℝ :=
  ((I_layer lam k).powerset.filter (·.card ≤ r)).sup'
    ⟨∅, by simp [Finset.mem_filter, Finset.mem_powerset]⟩
    (fun T => ∏ p ∈ T, (1 - 1 / (p : ℝ))⁻¹)

/-- D_{λ,m} = ∏_k E_{λ,k}(m_k) defined as exp(∑' log E_k(m_k)) -/
def D_val (lam : ℝ) (m : ℕ → ℕ) : ℝ :=
  Real.exp (∑' k, Real.log (E_val lam k (m k)))

/-- L_{λ,k}(A,B) = primes in I_{λ,k} dividing some element of both A and B -/
def L_common (lam : ℝ) (k : ℕ) (A B : Finset ℕ) : Finset ℕ :=
  (I_layer lam k).filter (fun p => (sdiv A p).Nonempty ∧ (sdiv B p).Nonempty)

-- The finite supremum estimate needs extra heartbeats for generated simplification.

/- E_val is always ≥ 1 (achieved by the empty subset) -/
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma E_val_ge_one (lam : ℝ) (k : ℕ) (r : ℕ) : 1 ≤ E_val lam k r := by
  refine le_trans ?_ ( Finset.le_sup' _ <| show ∅ ∈ _ from ?_ ) <;> norm_num

/- A product over a subset T ⊆ I_k with |T| ≤ r is bounded by E_val -/
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma prod_le_E_val (lam : ℝ) (k : ℕ) (r : ℕ) (T : Finset ℕ)
    (hT : T ⊆ I_layer lam k) (hcard : T.card ≤ r) :
    ∏ p ∈ T, (1 - 1 / (p : ℝ))⁻¹ ≤ E_val lam k r := by
  refine le_trans ?_ ( Finset.le_sup' _ <| show T ∈ Finset.filter ( fun T => #T ≤ r ) ( Finset.powerset ( I_layer lam k ) ) from ?_ ) <;> simp_all +decide [ Finset.subset_iff ]

/-
Finite partial product (over a Finset) is bounded by D_val
-/
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma partial_prod_le_D_val (lam : ℝ) (m : ℕ → ℕ)
    (hsumm : Summable (fun k => Real.log (E_val lam k (m k))))
    (S : Finset ℕ) :
    ∏ j ∈ S, E_val lam j (m j) ≤ D_val lam m := by
  have hsum :
      ∑ j ∈ S, Real.log (E_val lam j (m j)) ≤
        ∑' k, Real.log (E_val lam k (m k)) := by
    exact Summable.sum_le_tsum _ (fun _ _ => Real.log_nonneg <| E_val_ge_one _ _ _) hsumm
  calc
    ∏ j ∈ S, E_val lam j (m j)
        = Real.exp (∑ j ∈ S, Real.log (E_val lam j (m j))) := by
          rw [Real.exp_sum]
          exact Finset.prod_congr rfl fun _ _ =>
            (Real.exp_log (lt_of_lt_of_le zero_lt_one (E_val_ge_one _ _ _))).symm
    _ ≤ Real.exp (∑' k, Real.log (E_val lam k (m k))) :=
          Real.exp_le_exp.mpr hsum
    _ = D_val lam m := rfl

/-
The primes in (Y_{k+1}, n] that are common to A,B can be decomposed by layer
-/
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma layer_decomp_common_primes (lam : ℝ) (hlam : 1 < lam) (k : ℕ) (n : ℕ)
    (A B : Finset ℕ) :
    let P := ((Finset.Ioc ⌊Y_val lam (k+1)⌋₊ n).filter Nat.Prime).filter
        (fun p => (sdiv A p).Nonempty ∧ (sdiv B p).Nonempty)
    ∀ p ∈ P, ∃ j, k < j ∧ p ∈ I_layer lam j := by
  intro P p hpP
  obtain ⟨j, hj⟩ : ∃ j, Y_val lam j ≤ p ∧ p < Y_val lam (j + 1) := by
    have h_exists_j : ∃ j, Y_val lam j ≤ p ∧ p < Y_val lam (j + 1) := by
      have h_unbounded : ∀ M : ℝ, ∃ j, Y_val lam j > M := by
        exact fun M => by rcases pow_unbounded_of_one_lt ( M / 2 ) hlam with ⟨ j, hj ⟩ ; exact ⟨ j, by rw [ Y_val ] ; linarith ⟩ ;
      contrapose! h_unbounded;
      use p;
      intro j; induction j <;> simp_all +decide [ Y_val ] ;
      exact Nat.Prime.two_le ( Finset.mem_filter.mp ( Finset.mem_filter.mp hpP |>.1 ) |>.2 );
    exact h_exists_j;
  have hj_gt_k : j > k := by
    simp +zetaDelta at *;
    contrapose! hpP;
    intro h₁ h₂; rw [ Nat.floor_lt ] at h₁ <;> linarith [ show ( Y_val lam ( k + 1 ) :ℝ ) ≥ Y_val lam ( j + 1 ) from mul_le_mul_of_nonneg_left ( pow_le_pow_right₀ hlam.le ( by linarith ) ) zero_le_two ] ;
  use j;
  simp +zetaDelta at *;
  exact ⟨ hj_gt_k, Finset.mem_filter.mpr ⟨ Finset.mem_Ico.mpr ⟨ Nat.ceil_le.mpr hj.1, Nat.lt_ceil.mpr hj.2 ⟩, hpP.1.2 ⟩ ⟩
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
theorem division_lemma (S : Finset ℕ) (p : ℕ) (_hp : Nat.Prime p) :
    (sinv S p).card = (sdiv S p).card := by
  exact Finset.card_image_of_injOn fun x hx y hy hxy => by
    nlinarith [Nat.div_mul_cancel (Finset.mem_filter.mp hx |>.2),
               Nat.div_mul_cancel (Finset.mem_filter.mp hy |>.2)]

/-
Collision Lemma
-/
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
theorem collision_lemma (n : ℕ) (A B : Finset ℕ) (p q : ℕ)
    (hadm : ProductAdmissible n A B) (_hp : Nat.Prime p) (_hq : Nat.Prime q) (hpq : p ≠ q)
    (hinter : (sinv A p ∩ sinv A q).Nonempty) :
    sinv B p ∩ sinv B q = ∅ := by
  obtain ⟨x, hx⟩ := hinter
  by_contra h_contra
  obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr h_contra
  obtain ⟨a1, ha1, ha1_eq⟩ : ∃ a1 ∈ A, a1 = p * x := by
    simp_all +decide [sinv]
    obtain ⟨a, ha, rfl⟩ := hx.1
    exact Finset.mem_filter.mp ha |>.1 |> fun h => by
      simpa [Nat.mul_div_cancel' (Finset.mem_filter.mp ha |>.2)] using h
  obtain ⟨a2, ha2, ha2_eq⟩ : ∃ a2 ∈ A, a2 = q * x := by
    simp_all +decide [sinv]
    obtain ⟨a, ha, rfl⟩ := hx.2
    exact Finset.mem_filter.mp ha |>.1 |> fun h => by
      convert h using 1
      nlinarith [Nat.div_mul_cancel (show q ∣ a from Finset.mem_filter.mp ha |>.2)]
  obtain ⟨b1, hb1, hb1_eq⟩ : ∃ b1 ∈ B, b1 = p * y := by
    simp_all +decide [sinv]
    obtain ⟨a, ha, rfl⟩ := hy.1
    exact Finset.mem_filter.mp ha |>.1 |> fun h => by
      simpa [Nat.mul_div_cancel' (Finset.mem_filter.mp ha |>.2)] using h
  obtain ⟨b2, hb2, hb2_eq⟩ : ∃ b2 ∈ B, b2 = q * y := by
    simp_all +decide [sinv]
    obtain ⟨a, ha, rfl⟩ := hy.2
    exact Finset.mem_filter.mp ha |>.1 |> fun h => by
      convert h using 1
      nlinarith [Nat.div_mul_cancel (show q ∣ a from Finset.mem_filter.mp ha |>.2)]
  have := hadm.2.2 a1 ha1 b2 hb2 a2 ha2 b1 hb1
  simp_all +decide [mul_comm, mul_left_comm]
  have := hadm.1 ha1; aesop

/-
Admissibility is inherited by subsets
-/
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
theorem admissible_subset {n : ℕ} {A B A' B' : Finset ℕ}
    (hadm : ProductAdmissible n A B) (hA : A' ⊆ A) (hB : B' ⊆ B) :
    ProductAdmissible n A' B' := by
  exact ⟨hA.trans hadm.1, hB.trans hadm.2.1,
    fun a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ h =>
      hadm.2.2 a₁ (hA ha₁) b₁ (hB hb₁) a₂ (hA ha₂) b₂ (hB hb₂) h⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma sdiv_subset (S : Finset ℕ) (p : ℕ) : sdiv S p ⊆ S :=
  Finset.filter_subset _ _

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma sdiv_sdiff_self_empty (S : Finset ℕ) (p : ℕ) : sdiv (S \ sdiv S p) p = ∅ := by
  ext x; simp [sdiv]; tauto

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma card_sdiff_sdiv_lt (S : Finset ℕ) (p : ℕ) (h : (sdiv S p).Nonempty) :
    (S \ sdiv S p).card < S.card := by
  exact Finset.card_lt_card (Finset.sdiff_ssubset (sdiv_subset S p) h)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma sdiv_sdiff_subset (S : Finset ℕ) (p q : ℕ) :
    (sdiv (S \ sdiv S p) q).Nonempty → (sdiv S q).Nonempty := by
  exact fun h => h.imp fun x hx => Finset.mem_filter.mpr ⟨ Finset.mem_sdiff.mp ( Finset.mem_filter.mp hx |>.1 ) |>.1, Finset.mem_filter.mp hx |>.2 ⟩


end

section







open Finset BigOperators Nat Real

def dyadicScale (k : ℕ) : ℕ := 2 ^ (k + 1)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma Y_val_two (k : ℕ) : Y_val 2 k = (dyadicScale k : ℝ) := by
  simp [Y_val, dyadicScale, pow_succ, mul_comm]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma dyadicScale_pos (k : ℕ) : 0 < dyadicScale k := by
  unfold dyadicScale
  positivity

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma dyadicScale_succ (k : ℕ) : dyadicScale (k + 1) = 2 * dyadicScale k := by
  simp [dyadicScale, pow_succ, mul_comm]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma I_layer_two (k : ℕ) : I_layer 2 k =
    (Finset.Ico (dyadicScale k) (2 * dyadicScale k)).filter Nat.Prime := by
  simp only [I_layer, Y_val_two, Nat.ceil_natCast, dyadicScale_succ]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma M_layer_positive (lam : ℝ) (k : ℕ) : 0 < M_layer lam k := by
  apply Finset.prod_pos
  intro p hp
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  exact sub_pos.mpr ((div_lt_one hp0).mpr hp1)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma dyadic_prime_count (k : ℕ) (hk : 1 ≤ k) :
    (N_layer 2 k : ℝ) ≤
      2 * dyadicScale k * Real.log 2 / Real.log (dyadicScale k) := by
  let Y := dyadicScale k
  have hY : 2 ≤ Y := by
    dsimp [Y, dyadicScale]
    exact Nat.le_self_pow (by omega) 2
  have hYnot : ¬ Y.Prime := Nat.Prime.not_prime_pow (by omega : 2 ≤ k + 1)
  have hprime (p : ℕ) (hp : p ∈ I_layer 2 k) : p.Prime := (Finset.mem_filter.mp hp).2
  have hbounds (p : ℕ) (hp : p ∈ I_layer 2 k) : Y < p ∧ p < 2 * Y := by
    rw [I_layer_two] at hp
    have h := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1)
    exact ⟨lt_of_le_of_ne h.1 (by intro he; exact hYnot (he ▸ (Finset.mem_filter.mp hp).2)), h.2⟩
  have hdvd : (∏ p ∈ I_layer 2 k, p) ∣ Nat.choose (2 * Y) Y := by
    apply Finset.prod_primes_dvd
    · intro p hp
      exact (hprime p hp).prime
    · intro p hp
      have hb := hbounds p hp
      exact (hprime p hp).dvd_choose hb.1 (by omega) hb.2.le
  have hchoose : 0 < Nat.choose (2 * Y) Y := Nat.choose_pos (by omega)
  have hprod : (∏ p ∈ I_layer 2 k, (p : ℝ)) ≤ (4 : ℝ)^Y := by
    have hle := (Nat.le_of_dvd hchoose hdvd).trans (Nat.centralBinom_le_four_pow Y)
    have hcast := Nat.cast_le (α := ℝ).mpr hle
    simpa only [Nat.cast_prod, Nat.cast_pow, Nat.cast_ofNat] using hcast
  have hprodpos : 0 < ∏ p ∈ I_layer 2 k, (p : ℝ) := by
    exact Finset.prod_pos fun p hp => Nat.cast_pos.mpr (hprime p hp).pos
  have hsum : (N_layer 2 k : ℝ) * Real.log Y ≤ Real.log (∏ p ∈ I_layer 2 k, (p : ℝ)) := by
    rw [Real.log_prod (fun p hp => (Nat.cast_pos.mpr (hprime p hp).pos).ne')]
    calc
      _ = ∑ p ∈ I_layer 2 k, Real.log (Y : ℝ) := by simp [N_layer]
      _ ≤ _ := Finset.sum_le_sum fun p hp => Real.log_le_log
        (by exact_mod_cast (show 0 < Y by omega)) (by exact_mod_cast (hbounds p hp).1.le)
  have hlog := Real.log_le_log hprodpos hprod
  rw [Real.log_pow, Real.log_four_eq] at hlog
  apply (le_div_iff₀ (Real.log_pos (by exact_mod_cast (show 1 < Y by omega)))).mpr
  dsimp [Y] at hsum hlog ⊢
  nlinarith

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma dyadic_mertens_lower (k : ℕ) :
    1 / (3 * Real.log (2 * (dyadicScale k : ℝ))) ≤ M_layer 2 k := by
  have hY : 3 ≤ 2 * dyadicScale k := by
    have := dyadicScale_pos k
    have h2 : 2 ≤ dyadicScale k := by
      unfold dyadicScale
      exact Nat.le_self_pow (by omega) 2
    omega
  have h := mertens_third_theorem (2 * dyadicScale k) hY
  have hf : ⌊(2 : ℝ) * (dyadicScale k : ℝ)⌋₊ = 2 * dyadicScale k := by
    norm_cast
    exact Nat.floor_natCast _
  simpa only [M_layer, primesUpTo, Y_val_two, dyadicScale_succ,
    Nat.cast_mul, Nat.cast_ofNat, hf] using h

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma dyadicScale_log (k : ℕ) : Real.log (dyadicScale k : ℝ) = ((k : ℝ)+1)*Real.log 2 := by
  simp [dyadicScale, Real.log_pow]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma dyadic_density_bound (k : ℕ) (hk : 16 ≤ k) :
    (N_layer 2 k : ℝ) / (Y_val 2 k * Real.sqrt (M_layer 2 k)) ≤ (72/100 : ℝ) := by
  have hY : 0 < Y_val 2 k := by rw [Y_val_two]; exact_mod_cast dyadicScale_pos k
  have hM : 0 < M_layer 2 k := M_layer_positive _ _
  have hs : 0 < Real.sqrt (M_layer 2 k) := Real.sqrt_pos.mpr hM
  have hK : (16 : ℝ) ≤ k := by exact_mod_cast hk
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn := dyadic_prime_count k (by omega)
  rw [dyadicScale_log, ← Y_val_two] at hn
  have hn' : (N_layer 2 k : ℝ) ≤ 2 * Y_val 2 k / ((k : ℝ)+1) := by
    convert hn using 1
    field_simp
  have hm := dyadic_mertens_lower k
  rw [Real.log_mul (by norm_num) (Nat.cast_pos.mpr (dyadicScale_pos k)).ne',
    dyadicScale_log] at hm
  have hm' : 1 ≤ 3 * ((k : ℝ)+2) * Real.log 2 * M_layer 2 k := by
    have heq : 3 * (Real.log 2 + ((k : ℝ)+1)*Real.log 2) =
        3 * ((k : ℝ)+2) * Real.log 2 := by ring
    rw [heq, div_le_iff₀ (by positivity)] at hm
    nlinarith
  have hcoef : 3 * ((k : ℝ)+2) * Real.log 2 ≤ (72/100 : ℝ)^2/4 * ((k : ℝ)+1)^2 := by
    have hl : Real.log 2 < (6932/10000 : ℝ) := by linarith [Real.log_two_lt_d9]
    have hquad : 289 * ((k : ℝ)+2) ≤ 18 * ((k : ℝ)+1)^2 := by
      nlinarith [sq_nonneg ((k : ℝ)-16)]
    nlinarith [mul_le_mul_of_nonneg_left hl.le (show 0 ≤ 3*((k : ℝ)+2) by positivity)]
  have hsquare : 4 ≤ (72/100 : ℝ)^2 * ((k : ℝ)+1)^2 * M_layer 2 k := by
    have := mul_le_mul_of_nonneg_right hcoef hM.le
    nlinarith
  have hroot : 2 ≤ (72/100 : ℝ) * ((k : ℝ)+1) * Real.sqrt (M_layer 2 k) := by
    apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt hM.le]
    norm_num at hsquare ⊢
    exact hsquare
  apply (div_le_iff₀ (mul_pos hY hs)).mpr
  refine hn'.trans ?_
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < k+1)).mpr
  nlinarith [mul_le_mul_of_nonneg_left hroot hY.le]



end

section






open Finset BigOperators

def WeightRegular (w : ℕ → ℝ) (S : Finset ℕ) : Prop :=
  ∀ k, ∀ p ∈ I_layer 2 k, 0 < w k → (sdiv S p).Nonempty →
    w k * S.card < (sdiv S p).card

def weightTotal (w : ℕ → ℝ) : ℝ := ∑' k, w k * (N_layer 2 k : ℝ)

def activeWeight (w : ℕ → ℝ) (S : Finset ℕ) : ℝ :=
  ∑' k, w k * ((I_layer 2 k).filter (fun p => (sdiv S p).Nonempty)).card

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma activeWeight_summable (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hs : Summable (fun k => w k * (N_layer 2 k : ℝ))) (S : Finset ℕ) :
    Summable (fun k => w k * ((I_layer 2 k).filter (fun p => (sdiv S p).Nonempty)).card) := by
  apply hs.of_nonneg_of_le
  · intro k
    exact mul_nonneg (hw k) (Nat.cast_nonneg _)
  · intro k
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (hw k)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma activeWeight_nonneg (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) (S : Finset ℕ) :
    0 ≤ activeWeight w S := by
  exact tsum_nonneg fun k => mul_nonneg (hw k) (Nat.cast_nonneg _)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma activeWeight_le_total (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hs : Summable (fun k => w k * (N_layer 2 k : ℝ))) (S : Finset ℕ) :
    activeWeight w S ≤ weightTotal w := by
  apply Summable.tsum_le_tsum _ (activeWeight_summable w hw hs S) hs
  intro k
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (hw k)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma activeWeight_delete (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hs : Summable (fun k => w k * (N_layer 2 k : ℝ)))
    (S : Finset ℕ) (k p : ℕ) (hp : p ∈ I_layer 2 k) (hne : (sdiv S p).Nonempty) :
    activeWeight w (S \ sdiv S p) + w k ≤ activeWeight w S := by
  have hsub (j : ℕ) :
      (I_layer 2 j).filter (fun q => (sdiv (S \ sdiv S p) q).Nonempty) ⊆
        (I_layer 2 j).filter (fun q => (sdiv S q).Nonempty) := by
    intro q hq
    exact Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hq).1, sdiv_sdiff_subset S p q (Finset.mem_filter.mp hq).2⟩
  have hstrict :
      ((I_layer 2 k).filter (fun q => (sdiv (S \ sdiv S p) q).Nonempty)).card + 1 ≤
        ((I_layer 2 k).filter (fun q => (sdiv S q).Nonempty)).card := by
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨hsub k, ?_⟩
    intro heq
    have hp' : p ∈ (I_layer 2 k).filter (fun q => (sdiv S q).Nonempty) :=
      Finset.mem_filter.mpr ⟨hp, hne⟩
    rw [← heq] at hp'
    have h := (Finset.mem_filter.mp hp').2
    simp only [sdiv_sdiff_self_empty, Finset.not_nonempty_empty] at h
  have hterm (j : ℕ) :
      w j * ((I_layer 2 j).filter (fun q => (sdiv (S \ sdiv S p) q).Nonempty)).card +
        (if j = k then w k else 0) ≤
          w j * ((I_layer 2 j).filter (fun q => (sdiv S q).Nonempty)).card := by
    by_cases hj : j = k
    · subst j
      rw [if_pos rfl]
      have hc :
          (((I_layer 2 k).filter (fun q => (sdiv (S \ sdiv S p) q).Nonempty)).card : ℝ) + 1 ≤
            ((I_layer 2 k).filter (fun q => (sdiv S q).Nonempty)).card := by
        exact_mod_cast hstrict
      nlinarith [hw k]
    · simp only [if_neg hj, add_zero]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card (hsub j))) (hw j)
  have hsingle : Summable (fun j : ℕ => if j = k then w k else 0) :=
    ⟨_, hasSum_single k (by intro j hj; simp [hj])⟩
  have hsum := Summable.tsum_le_tsum hterm
    ((activeWeight_summable w hw hs (S \ sdiv S p)).add hsingle)
    (activeWeight_summable w hw hs S)
  rw [Summable.tsum_add (activeWeight_summable w hw hs (S \ sdiv S p)) hsingle] at hsum
  simpa [activeWeight] using hsum

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
theorem weighted_subset (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hs : Summable (fun k => w k * (N_layer 2 k : ℝ))) (S : Finset ℕ) :
    ∃ S' ⊆ S, WeightRegular w S' ∧
      (1 - weightTotal w) * S.card ≤ (S'.card : ℝ) := by
  suffices h : ∀ n : ℕ, ∀ T : Finset ℕ, T.card = n →
      ∃ S' ⊆ T, WeightRegular w S' ∧
        (T.card : ℝ) - S'.card ≤ activeWeight w T * T.card by
    obtain ⟨S', hS', hreg, hbound⟩ := h S.card S rfl
    exact ⟨S', hS', hreg, by nlinarith [activeWeight_le_total w hw hs S]⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro T hT
    by_cases hreg : WeightRegular w T
    · refine ⟨T, Finset.Subset.refl T, hreg, ?_⟩
      simp only [sub_self]
      exact mul_nonneg (activeWeight_nonneg w hw T) (Nat.cast_nonneg _)
    · simp only [WeightRegular, not_forall] at hreg
      obtain ⟨k, p, hp, hwp, hne, hbad⟩ := hreg
      have hbound : ((sdiv T p).card : ℝ) ≤ w k * T.card := le_of_not_gt hbad
      let T₁ := T \ sdiv T p
      have hlt : T₁.card < T.card := card_sdiff_sdiv_lt T p hne
      obtain ⟨S', hS', hreg', hbound'⟩ := ih T₁.card (hT ▸ hlt) T₁ rfl
      refine ⟨S', hS'.trans Finset.sdiff_subset, hreg', ?_⟩
      have hcard : (T.card : ℝ) - T₁.card = (sdiv T p).card := by
        have h := Finset.card_sdiff_add_card_inter T (sdiv T p)
        rw [Finset.inter_eq_right.mpr (sdiv_subset T p)] at h
        have h' : (T₁.card : ℝ) + (sdiv T p).card = T.card := by exact_mod_cast h
        linarith
      have hmu := activeWeight_delete w hw hs T k p hp hne
      have hmono : activeWeight w T₁ * T₁.card ≤ activeWeight w T₁ * T.card :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hlt.le) (activeWeight_nonneg w hw T₁)
      dsimp [T₁] at hmu hmono hbound' hcard ⊢
      nlinarith

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
theorem weighted_pair_subset (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hs : Summable (fun k => w k * (N_layer 2 k : ℝ))) (hΩ : weightTotal w < 1)
    {n : ℕ} {A B : Finset ℕ} (hAB : ProductAdmissible n A B) :
    ∃ A' B' : Finset ℕ, ProductAdmissible n A' B' ∧ WeightRegular w A' ∧
      WeightRegular w B' ∧
        (1 - weightTotal w)^2 * ((A.card : ℝ) * B.card) ≤ (A'.card : ℝ) * B'.card := by
  obtain ⟨A', hA', hrA, hcA⟩ := weighted_subset w hw hs A
  obtain ⟨B', hB', hrB, hcB⟩ := weighted_subset w hw hs B
  refine ⟨A', B', admissible_subset hAB hA' hB', hrA, hrB, ?_⟩
  have hnonneg : 0 ≤ 1 - weightTotal w := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hcA hnonneg,
    mul_le_mul_of_nonneg_left hcB hnonneg]



end

section







open Finset BigOperators

def rectangleWeight (m : ℕ → ℕ) (g : ℕ → ℝ) (k : ℕ) : ℝ :=
  if m k < N_layer 2 k then
    g k / (Y_val 2 k * Real.sqrt (M_layer 2 k) * Real.sqrt ((m k : ℝ) + 1))
  else 0

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma rectangleWeight_nonneg (m : ℕ → ℕ) (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k) (k : ℕ) :
    0 ≤ rectangleWeight m g k := by
  unfold rectangleWeight
  split_ifs
  · have hY : 0 < Y_val 2 k := by rw [Y_val_two]; exact_mod_cast dyadicScale_pos k
    exact div_nonneg (hg k) (by positivity)
  · rfl

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma quotient_rectangles_disjoint {n : ℕ} {A B : Finset ℕ}
    (hAB : ProductAdmissible n A B)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Disjoint ((sinv A p) ×ˢ (sinv B p)) ((sinv A q) ×ˢ (sinv B q)) := by
  apply Finset.disjoint_left.mpr
  intro z hz₁ hz₂
  have hA : (sinv A p ∩ sinv A q).Nonempty :=
    ⟨z.1, Finset.mem_inter.mpr
      ⟨(Finset.mem_product.mp hz₁).1, (Finset.mem_product.mp hz₂).1⟩⟩
  have hB := collision_lemma n A B p q hAB hp hq hpq hA
  have hz : z.2 ∈ sinv B p ∩ sinv B q :=
    Finset.mem_inter.mpr
      ⟨(Finset.mem_product.mp hz₁).2, (Finset.mem_product.mp hz₂).2⟩
  simp [hB] at hz

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma quotient_rectangle_count {n : ℕ} {A B : Finset ℕ}
    (hAB : ProductAdmissible n A B) (L : Finset ℕ) (hL : ∀ p ∈ L, p.Prime) :
    ∑ p ∈ L, (sinv A p).card * (sinv B p).card ≤
      (L.biUnion (sinv A)).card * (L.biUnion (sinv B)).card := by
  classical
  calc
    _ = (L.biUnion (fun p => sinv A p ×ˢ sinv B p)).card := by
      rw [Finset.card_biUnion]
      · simp only [Finset.card_product]
      · intro p hp q hq hpq
        exact quotient_rectangles_disjoint hAB (hL p hp) (hL q hq) hpq
    _ ≤ ((L.biUnion (sinv A)) ×ˢ (L.biUnion (sinv B))).card := by
      apply Finset.card_le_card
      intro z hz
      obtain ⟨p, hp, hz⟩ := Finset.mem_biUnion.mp hz
      exact Finset.mem_product.mpr
        ⟨Finset.mem_biUnion.mpr ⟨p, hp, (Finset.mem_product.mp hz).1⟩,
         Finset.mem_biUnion.mpr ⟨p, hp, (Finset.mem_product.mp hz).2⟩⟩
    _ = _ := Finset.card_product _ _

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma regular_rectangle_cross_bound (m : ℕ → ℕ) (g : ℕ → ℝ)
    (hg : ∀ k, 1 ≤ g k) {n : ℕ} {A B : Finset ℕ}
    (hAB : ProductAdmissible n A B)
    (hA : WeightRegular (rectangleWeight m g) A)
    (hB : WeightRegular (rectangleWeight m g) B)
    (k : ℕ) (hk : m k < (L_common 2 k A B).card) :
    ((A.card : ℝ) * B.card) * (g k)^2 ≤
      (Y_val 2 k)^2 * M_layer 2 k *
        ((L_common 2 k A B).biUnion (sinv A)).card *
          ((L_common 2 k A B).biUnion (sinv B)).card := by
  let L := L_common 2 k A B
  let w := rectangleWeight m g k
  have hm : m k < N_layer 2 k := hk.trans_le (Finset.card_filter_le _ _)
  have hY : 0 < Y_val 2 k := by rw [Y_val_two]; exact_mod_cast dyadicScale_pos k
  have hM : 0 < M_layer 2 k := M_layer_positive _ _
  have hgpos : 0 < g k := lt_of_lt_of_le zero_lt_one (hg k)
  have hw : 0 < w := by
    dsimp [w, rectangleWeight]
    rw [if_pos hm]
    positivity
  have hL (p : ℕ) (hp : p ∈ L) : p.Prime :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
  have hlocal (p : ℕ) (hp : p ∈ L) :
      w^2 * ((A.card : ℝ) * B.card) ≤ (sinv A p).card * (sinv B p).card := by
    have hp' := Finset.mem_filter.mp hp
    have ha := hA k p hp'.1 hw hp'.2.1
    have hb := hB k p hp'.1 hw hp'.2.2
    rw [← division_lemma A p (hL p hp)] at ha
    rw [← division_lemma B p (hL p hp)] at hb
    have h := mul_le_mul ha.le hb.le (by positivity) (by positivity)
    nlinarith
  have hsum : (L.card : ℝ) * (w^2 * ((A.card : ℝ) * B.card)) ≤
      ((L.biUnion (sinv A)).card : ℝ) * (L.biUnion (sinv B)).card := by
    calc
      _ = ∑ p ∈ L, w^2 * ((A.card : ℝ) * B.card) := by simp
      _ ≤ ∑ p ∈ L, ((sinv A p).card : ℝ) * (sinv B p).card := Finset.sum_le_sum hlocal
      _ ≤ _ := by exact_mod_cast quotient_rectangle_count hAB L hL
  have hcard : (m k : ℝ) + 1 ≤ L.card := by exact_mod_cast hk
  have hsum' : ((m k : ℝ) + 1) * w^2 * ((A.card : ℝ) * B.card) ≤
      ((L.biUnion (sinv A)).card : ℝ) * (L.biUnion (sinv B)).card := by
    have h := mul_le_mul_of_nonneg_right hcard
      (by positivity : 0 ≤ w^2 * ((A.card : ℝ) * B.card))
    nlinarith
  have hidentity : ((m k : ℝ) + 1) * w^2 = (g k)^2 / ((Y_val 2 k)^2 * M_layer 2 k) := by
    dsimp [w, rectangleWeight]
    rw [if_pos hm, div_pow, mul_pow, mul_pow,
      Real.sq_sqrt hM.le, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ m k + 1)]
    field_simp
  rw [hidentity, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hsum'
  dsimp [L] at hsum'
  nlinarith



end

section




open Finset BigOperators Filter
open scoped Topology

/-- A rational upper bound for the reciprocal cube root of two. -/
def geometricRatio : ℝ := 79371 / 100000

def rectangleGrowth (k : ℕ) : ℝ := 1 + ((k - 100 : ℕ) : ℝ)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma geometricRatio_pos : 0 < geometricRatio := by norm_num [geometricRatio]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma geometricRatio_lt_one : geometricRatio < 1 := by norm_num [geometricRatio]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma geometricRatio_cube : 1 ≤ 2 * geometricRatio^3 := by norm_num [geometricRatio]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma rectangleGrowth_ge_one (k : ℕ) : 1 ≤ rectangleGrowth k := by
  unfold rectangleGrowth
  exact le_add_of_nonneg_right (Nat.cast_nonneg _)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma rectangleGrowth_tendsto : Tendsto rectangleGrowth atTop atTop := by
  apply tendsto_atTop_mono' atTop (show ∀ᶠ k : ℕ in atTop,
    (k : ℝ) - 100 ≤ rectangleGrowth k from ?_)
    (show Tendsto (fun k : ℕ => (k : ℝ)-100) atTop atTop from
      tendsto_atTop_add_const_right atTop (-100) tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 100] with k hk
  simp only [rectangleGrowth, Nat.cast_sub hk, Nat.cast_ofNat]
  linarith

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma geometric_tail_hasSum (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (K : ℕ) :
    HasSum (fun k : ℕ => if K ≤ k then q^(k+1) else 0) (q^(K+1) / (1-q)) := by
  let f := fun k : ℕ => if K ≤ k then q^(k+1) else 0
  have hshift : HasSum (fun k => f (k+K)) (q^(K+1)/(1-q)) := by
    have heq : (fun k => f (k+K)) = (fun k => q^(K+1)*q^k) := by
      funext k
      dsimp [f]
      rw [if_pos (by omega)]
      ring
    rw [heq, div_eq_mul_inv]
    exact HasSum.mul_left _ (hasSum_geometric_of_lt_one hq0 hq1)
  have hprefix : ∑ k ∈ range K, f k = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    simp [f, not_le.mpr (Finset.mem_range.mp hk)]
  simpa only [hprefix, zero_add] using hshift.sum_range_add

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma geometric_slope_hasSum (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun k : ℕ => ((k-100 : ℕ) : ℝ) * q^(k+1)) (q^102/(1-q)^2) := by
  let f := fun k : ℕ => ((k-100 : ℕ) : ℝ) * q^(k+1)
  have hq : ‖q‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hq0] using hq1
  have hone : 1-q ≠ 0 := ne_of_gt (sub_pos.mpr hq1)
  have hsum : HasSum (fun k : ℕ => ((k : ℝ)+1)*q^k) (1/(1-q)^2) := by
    have heq : (1 : ℝ)/(1-q)^2 = q/(1-q)^2+(1-q)⁻¹ := by field_simp; ring
    simp only [add_mul, one_mul, heq]
    exact (hasSum_coe_mul_geometric_of_norm_lt_one hq).add
      (hasSum_geometric_of_lt_one hq0 hq1)
  have hshift : HasSum (fun k => f (k+101)) (q^102/(1-q)^2) := by
    have heq : (fun k => f (k+101)) = (fun k : ℕ => q^102*(((k : ℝ)+1)*q^k)) := by
      funext k
      dsimp [f]
      rw [show k+101-100=k+1 by omega]
      push_cast
      ring
    rw [heq, show q^102/(1-q)^2 = q^102*(1/(1-q)^2) by ring]
    exact HasSum.mul_left _ hsum
  have hprefix : ∑ k ∈ range 101, f k = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    simp [f, Nat.sub_eq_zero_of_le (show k ≤ 100 by have := Finset.mem_range.mp hk; omega)]
  simpa only [hprefix, zero_add] using hshift.sum_range_add

def weightedGeometricTail (k : ℕ) : ℝ :=
  if 16 ≤ k then rectangleGrowth k * geometricRatio^(k+1) else 0

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma weightedGeometricTail_hasSum : HasSum weightedGeometricTail
    (geometricRatio^17/(1-geometricRatio) + geometricRatio^102/(1-geometricRatio)^2) := by
  have heq : weightedGeometricTail = fun k =>
      (if 16 ≤ k then geometricRatio^(k+1) else 0) +
      ((k-100 : ℕ) : ℝ)*geometricRatio^(k+1) := by
    funext k
    dsimp [weightedGeometricTail, rectangleGrowth]
    split_ifs with hk
    · ring
    · simp [Nat.sub_eq_zero_of_le (show k ≤ 100 by omega)]
  rw [heq]
  exact (geometric_tail_hasSum geometricRatio geometricRatio_pos.le geometricRatio_lt_one 16).add
    (geometric_slope_hasSum geometricRatio geometricRatio_pos.le geometricRatio_lt_one)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma weightedGeometricTail_nonneg (k : ℕ) : 0 ≤ weightedGeometricTail k := by
  unfold weightedGeometricTail
  split_ifs
  · exact mul_nonneg (zero_le_one.trans (rectangleGrowth_ge_one k))
      (pow_nonneg geometricRatio_pos.le _)
  · rfl

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma weightedGeometricTail_sum_lt : ∑' k, weightedGeometricTail k < (191/2000 : ℝ) := by
  rw [weightedGeometricTail_hasSum.tsum_eq]
  norm_num [geometricRatio]



end

section





open Finset BigOperators

def rectangleCap (k : ℕ) : ℝ := (4/5) / (geometricRatio^(k+1))^2

def rectangleMultiplicity (k : ℕ) : ℕ :=
  if k < 16 then N_layer 2 k else min (N_layer 2 k) ⌊rectangleCap k⌋₊

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma rectangleMultiplicity_le (k : ℕ) : rectangleMultiplicity k ≤ N_layer 2 k := by
  unfold rectangleMultiplicity
  split_ifs
  · rfl
  · exact min_le_left _ _

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma rectangleMultiplicity_active (k : ℕ) (hk : rectangleMultiplicity k < N_layer 2 k) :
    16 ≤ k ∧ rectangleMultiplicity k = ⌊rectangleCap k⌋₊ := by
  have h16 : ¬ k < 16 := by intro h; simp [rectangleMultiplicity, h] at hk
  refine ⟨by omega, ?_⟩
  simp only [rectangleMultiplicity, if_neg h16] at hk ⊢
  exact min_eq_right (by omega)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma floor_inverse_sqrt_bound (x : ℝ) (hx : 0 < x) :
    1 / Real.sqrt ((⌊(4/5 : ℝ)/x^2⌋₊ : ℝ)+1) ≤ (1119/1000 : ℝ)*x := by
  have hs : 0 < Real.sqrt ((⌊(4/5 : ℝ)/x^2⌋₊ : ℝ)+1) := by positivity
  apply (div_le_iff₀ hs).mpr
  apply (sq_le_sq₀ zero_le_one (by positivity)).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  have hf := Nat.lt_floor_add_one ((4/5 : ℝ)/x^2)
  have hh := mul_lt_mul_of_pos_right hf (sq_pos_of_pos hx)
  rw [div_mul_cancel₀ _ (sq_pos_of_pos hx).ne'] at hh
  nlinarith

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma rectangle_weight_majorant (k : ℕ) :
    rectangleWeight rectangleMultiplicity rectangleGrowth k * (N_layer 2 k : ℝ) ≤
      ((72/100 : ℝ)*(1119/1000))*weightedGeometricTail k := by
  by_cases hk : rectangleMultiplicity k < N_layer 2 k
  · obtain ⟨h16, heq⟩ := rectangleMultiplicity_active k hk
    have hd := dyadic_density_bound k h16
    have hs := floor_inverse_sqrt_bound (geometricRatio^(k+1))
      (pow_pos geometricRatio_pos _)
    have hY : 0 < Y_val 2 k := by rw [Y_val_two]; exact_mod_cast dyadicScale_pos k
    have hM : 0 < M_layer 2 k := M_layer_positive _ _
    have hg : 0 ≤ rectangleGrowth k := zero_le_one.trans (rectangleGrowth_ge_one k)
    calc
      _ = ((N_layer 2 k : ℝ)/(Y_val 2 k*Real.sqrt (M_layer 2 k))) *
          (1/Real.sqrt ((⌊rectangleCap k⌋₊ : ℝ)+1)) * rectangleGrowth k := by
        rw [rectangleWeight, if_pos hk, heq]
        ring
      _ ≤ (72/100 : ℝ)*((1119/1000)*geometricRatio^(k+1))*rectangleGrowth k := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hd hs (by positivity) (by norm_num)) hg
      _ = _ := by rw [weightedGeometricTail, if_pos h16]; ring
  · simp only [rectangleWeight, if_neg hk, zero_mul]
    exact mul_nonneg (by norm_num) (weightedGeometricTail_nonneg k)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma rectangle_weights_summable : Summable (fun k =>
    rectangleWeight rectangleMultiplicity rectangleGrowth k * (N_layer 2 k : ℝ)) := by
  apply (weightedGeometricTail_hasSum.summable.mul_left ((72/100 : ℝ)*(1119/1000))).of_nonneg_of_le
  · intro k
    exact mul_nonneg (rectangleWeight_nonneg _ _
      (fun k => zero_le_one.trans (rectangleGrowth_ge_one k)) k) (Nat.cast_nonneg _)
  · exact rectangle_weight_majorant

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma rectangle_weightTotal_lt : weightTotal
    (rectangleWeight rectangleMultiplicity rectangleGrowth) < (77/1000 : ℝ) := by
  have h := Summable.tsum_le_tsum rectangle_weight_majorant rectangle_weights_summable
    (weightedGeometricTail_hasSum.summable.mul_left ((72/100 : ℝ)*(1119/1000)))
  rw [tsum_mul_left] at h
  have ht := mul_lt_mul_of_pos_left weightedGeometricTail_sum_lt
    (by norm_num : 0 < (72/100 : ℝ)*(1119/1000))
  dsimp [weightTotal]
  linarith



end

section

open Finset BigOperators

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma inverse_euler_eq (p : ℕ) (hp : p.Prime) :
    (1 - 1/(p : ℝ))⁻¹ = (p : ℝ)/(p-1) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp1 : (p : ℝ)-1 ≠ 0 := by exact sub_ne_zero.mpr (Nat.cast_ne_one.mpr hp.ne_one)
  field_simp

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma inverse_euler_ge_one (p : ℕ) (hp : p.Prime) : 1 ≤ (1-1/(p : ℝ))⁻¹ := by
  rw [inverse_euler_eq p hp]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  apply (le_div_iff₀ (by linarith)).mpr
  linarith

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma E_val_le_full_product (lam : ℝ) (k r : ℕ) :
    E_val lam k r ≤ ∏ p ∈ I_layer lam k, (1-1/(p : ℝ))⁻¹ := by
  apply Finset.sup'_le
  intro T hT
  have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
  rw [← Finset.prod_sdiff hsub]
  apply le_mul_of_one_le_left
  · exact Finset.prod_nonneg fun p hp =>
      zero_le_one.trans (inverse_euler_ge_one p (Finset.mem_filter.mp (hsub hp)).2)
  · exact Finset.one_le_prod fun p hp =>
      inverse_euler_ge_one p (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma log_E_val_le (lam : ℝ) (k r : ℕ) (hY : 1 < Y_val lam k) :
    Real.log (E_val lam k r) ≤ (r : ℝ)/(Y_val lam k-1) := by
  have hden : 0 < Y_val lam k-1 := by linarith
  have hterm (p : ℕ) (hp : p ∈ I_layer lam k) :
      Real.log ((1-1/(p : ℝ))⁻¹) ≤ 1/(Y_val lam k-1) := by
    have hpprime := (Finset.mem_filter.mp hp).2
    have hpY : Y_val lam k ≤ (p : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1)
    have hpden : 0 < (p : ℝ)-1 := by linarith
    rw [inverse_euler_eq p hpprime]
    calc
      _ ≤ (p : ℝ)/(p-1)-1 := Real.log_le_sub_one_of_pos
        (div_pos (Nat.cast_pos.mpr hpprime.pos) hpden)
      _ = 1/((p : ℝ)-1) := by field_simp; ring
      _ ≤ _ := one_div_le_one_div_of_le hden (by linarith)
  have hE : E_val lam k r ≤ Real.exp ((r : ℝ)/(Y_val lam k-1)) := by
    apply Finset.sup'_le
    intro T hT
    have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    have hcard := (Finset.mem_filter.mp hT).2
    have hpos (p : ℕ) (hp : p ∈ T) : 0 < (1-1/(p : ℝ))⁻¹ :=
      zero_lt_one.trans_le (inverse_euler_ge_one p (Finset.mem_filter.mp (hsub hp)).2)
    calc
      _ = Real.exp (∑ p ∈ T, Real.log ((1-1/(p : ℝ))⁻¹)) := by
        rw [Real.exp_sum]
        exact Finset.prod_congr rfl fun p hp => (Real.exp_log (hpos p hp)).symm
      _ ≤ Real.exp ((T.card : ℝ)/(Y_val lam k-1)) := by
        apply Real.exp_le_exp.mpr
        simpa [div_eq_mul_inv] using Finset.sum_le_sum (fun p hp => hterm p (hsub hp))
      _ ≤ _ := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) hden.le)
  have := Real.log_le_log (zero_lt_one.trans_le (E_val_ge_one lam k r)) hE
  simpa only [Real.log_exp] using this


end

section

open Finset BigOperators

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma rectangleCap_ratio (k : ℕ) : rectangleCap k / Y_val 2 k ≤
    (4/5 : ℝ)*geometricRatio^(k+1) := by
  have hY : 0 < Y_val 2 k := by rw [Y_val_two]; exact_mod_cast dyadicScale_pos k
  have hq : 0 < geometricRatio^(k+1) := pow_pos geometricRatio_pos _
  have hpow := one_le_pow₀ geometricRatio_cube (n := k+1)
  have heq : (2*geometricRatio^3)^(k+1) =
      Y_val 2 k * (geometricRatio^(k+1))^2 * geometricRatio^(k+1) := by
    rw [Y_val_two]
    simp only [dyadicScale, Nat.cast_pow, Nat.cast_ofNat, mul_pow, ← pow_mul]
    ring
  rw [heq] at hpow
  apply (div_le_iff₀ hY).mpr
  unfold rectangleCap
  apply (div_le_iff₀ (sq_pos_of_pos hq)).mpr
  nlinarith

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma dyadic_tail_scale (k : ℕ) (hk : 16 ≤ k) : (131072 : ℝ) ≤ Y_val 2 k := by
  rw [Y_val_two]
  have h : dyadicScale 16 ≤ dyadicScale k := by
    unfold dyadicScale
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  exact_mod_cast h

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma rectangle_log_tail_bound (k : ℕ) (hk : 16 ≤ k) :
    Real.log (E_val 2 k (rectangleMultiplicity k)) ≤
      ((4/5 : ℝ)*131072/131071)*geometricRatio^(k+1) := by
  have hY := dyadic_tail_scale k hk
  have hYpos : 0 < Y_val 2 k := by linarith
  have hden : 0 < Y_val 2 k-1 := by linarith
  have hcap : (rectangleMultiplicity k : ℝ) ≤ rectangleCap k := by
    have hm : rectangleMultiplicity k ≤ ⌊rectangleCap k⌋₊ := by
      simp only [rectangleMultiplicity, if_neg (by omega : ¬ k < 16)]
      exact min_le_right _ _
    exact (Nat.cast_le.mpr hm).trans
      (Nat.floor_le (by unfold rectangleCap; positivity [geometricRatio_pos]))
  have hratio : Y_val 2 k/(Y_val 2 k-1) ≤ (131072/131071 : ℝ) := by
    apply (div_le_iff₀ hden).mpr
    linarith
  calc
    _ ≤ (rectangleMultiplicity k : ℝ)/(Y_val 2 k-1) :=
      log_E_val_le _ _ _ (by linarith)
    _ ≤ rectangleCap k/(Y_val 2 k-1) := div_le_div_of_nonneg_right hcap hden.le
    _ = (rectangleCap k/Y_val 2 k)*(Y_val 2 k/(Y_val 2 k-1)) := by field_simp
    _ ≤ ((4/5 : ℝ)*geometricRatio^(k+1))*(131072/131071) :=
      mul_le_mul (rectangleCap_ratio k) hratio (by positivity) (by positivity [geometricRatio_pos])
    _ = _ := by ring

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma geometric_shift_hasSum (K : ℕ) :
    HasSum (fun k : ℕ => geometricRatio^(k+K)) (geometricRatio^K/(1-geometricRatio)) := by
  simpa [pow_add, mul_comm, div_eq_mul_inv] using
    HasSum.mul_left (geometricRatio^K)
      (hasSum_geometric_of_lt_one geometricRatio_pos.le geometricRatio_lt_one)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma rectangle_log_summable :
    Summable (fun k => Real.log (E_val 2 k (rectangleMultiplicity k))) := by
  apply (summable_nat_add_iff 16).mp
  apply ((geometric_shift_hasSum 17).summable.mul_left ((4/5 : ℝ)*131072/131071)).of_nonneg_of_le
  · intro k
    exact Real.log_nonneg (E_val_ge_one _ _ _)
  · intro k
    simpa only [Nat.add_assoc] using rectangle_log_tail_bound (k+16) (by omega)


end

section




open Finset BigOperators Nat Real

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
theorem high_product (lam : ℝ) (hlam : 1 < lam) (m : ℕ → ℕ)
    (hsumm : Summable (fun k => Real.log (E_val lam k (m k))))
    (k : ℕ) (A B : Finset ℕ) (n : ℕ)
    (hL : ∀ j, k < j → (L_common lam j A B).card ≤ m j) :
    ∏ p ∈ ((Finset.Ioc ⌊Y_val lam (k+1)⌋₊ n).filter Nat.Prime).filter
        (fun p => (sdiv A p).Nonempty ∧ (sdiv B p).Nonempty),
      (1 - 1 / (p : ℝ))⁻¹ ≤ D_val lam m := by
  -- By layer_decomp_common_primes, each such p ∈ I_layer lam j for some j > k.
  have h_layer : ∀ p ∈ ((Finset.Ioc ⌊Y_val lam (k + 1)⌋₊ n).filter Nat.Prime).filter (fun p => (sdiv A p).Nonempty ∧ (sdiv B p).Nonempty), ∃ j > k, p ∈ I_layer lam j := by
    apply layer_decomp_common_primes;
    linarith;
  choose! j hj using h_layer;
  -- By definition of $j$, we can rewrite the product as a product over the layers $j > k$.
  have h_prod_layers : ∏ p ∈ Finset.filter Nat.Prime (Finset.Ioc ⌊Y_val lam (k + 1)⌋₊ n) |>.filter (fun p => (sdiv A p).Nonempty ∧ (sdiv B p).Nonempty), (1 - 1 / (p : ℝ))⁻¹ = ∏ j' ∈ Finset.image j (Finset.filter Nat.Prime (Finset.Ioc ⌊Y_val lam (k + 1)⌋₊ n) |>.filter (fun p => (sdiv A p).Nonempty ∧ (sdiv B p).Nonempty)), (∏ p ∈ Finset.filter (fun p => j p = j') (Finset.filter Nat.Prime (Finset.Ioc ⌊Y_val lam (k + 1)⌋₊ n) |>.filter (fun p => (sdiv A p).Nonempty ∧ (sdiv B p).Nonempty)), (1 - 1 / (p : ℝ))⁻¹) := by
    rw [ Finset.prod_image' ] ; aesop;
  -- By definition of $j$, we know that for each $j'$ in the image of $j$, the product over the primes in layer $j'$ is bounded by $E_{λ,j'}(m_{j'})$.
  have h_prod_layer_bound : ∀ j' ∈ Finset.image j (Finset.filter Nat.Prime (Finset.Ioc ⌊Y_val lam (k + 1)⌋₊ n) |>.filter (fun p => (sdiv A p).Nonempty ∧ (sdiv B p).Nonempty)), (∏ p ∈ Finset.filter (fun p => j p = j') (Finset.filter Nat.Prime (Finset.Ioc ⌊Y_val lam (k + 1)⌋₊ n) |>.filter (fun p => (sdiv A p).Nonempty ∧ (sdiv B p).Nonempty)), (1 - 1 / (p : ℝ))⁻¹) ≤ E_val lam j' (m j') := by
    intros j' hj'
    have h_card : (Finset.filter (fun p => j p = j') (Finset.filter Nat.Prime (Finset.Ioc ⌊Y_val lam (k + 1)⌋₊ n) |>.filter (fun p => (sdiv A p).Nonempty ∧ (sdiv B p).Nonempty))).card ≤ m j' := by
      refine le_trans ?_ ( hL j' ?_ );
      · refine Finset.card_le_card ?_;
        simp +contextual [ Finset.subset_iff, L_common ];
        grind;
      · grind;
    convert prod_le_E_val lam j' ( m j' ) _ _ h_card using 1;
    grind;
  refine h_prod_layers ▸ le_trans ( Finset.prod_le_prod ?_ h_prod_layer_bound ) ?_;
  · exact fun _ _ => Finset.prod_nonneg fun _ _ => inv_nonneg.2 <| sub_nonneg.2 <| div_le_self zero_le_one <| mod_cast Nat.Prime.pos <| by aesop;
  · apply_rules [ partial_prod_le_D_val ]

/-
If |L_{λ,k}(A,B)| ≤ m_k for all k, then
    ∏_{p≤n, A[p]≠∅, B[p]≠∅} (1-1/p)⁻¹ ≤ D_{λ,m}.
-/
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
theorem euler_common_product (lam : ℝ) (hlam : 1 < lam) (m : ℕ → ℕ)
    (hsumm : Summable (fun k => Real.log (E_val lam k (m k))))
    (n : ℕ) (A B : Finset ℕ)
    (hL : ∀ k, (L_common lam k A B).card ≤ m k) :
    ∏ p ∈ (Finset.range (n + 1)).filter (fun p =>
        Nat.Prime p ∧ (sdiv A p).Nonempty ∧ (sdiv B p).Nonempty),
      (1 - 1 / (p : ℝ))⁻¹ ≤ D_val lam m := by
  -- By definition of $L_{\lambda,k}(A,B)$, we know that every prime $p$ in the product satisfies $p \leq Y_{\lambda,k+1}$.
  have h_subset : ∀ p ∈ (Finset.range (n + 1)).filter (fun p => Nat.Prime p ∧ (sdiv A p).Nonempty ∧ (sdiv B p).Nonempty), ∃ k, p ∈ I_layer lam k := by
    intro p hp; by_cases hp2 : p ≥ 2 <;> simp_all +decide [ I_layer ] ;
    · have h_log : ∃ k : ℕ, Y_val lam k ≤ p ∧ p < Y_val lam (k + 1) := by
        have h_unbounded : ∀ M : ℝ, ∃ k : ℕ, Y_val lam k > M := by
          exact fun M => by rcases pow_unbounded_of_one_lt ( M / 2 ) hlam with ⟨ k, hk ⟩ ; exact ⟨ k, by rw [ Y_val ] ; linarith ⟩ ;
        contrapose! h_unbounded;
        exact ⟨ p, fun k => Nat.recOn k ( by norm_num [ Y_val ] ; linarith ) h_unbounded ⟩;
      exact ⟨ h_log.choose, h_log.choose_spec.1, Nat.lt_ceil.mpr h_log.choose_spec.2 ⟩;
    · interval_cases p <;> simp_all +decide;
  choose! k hk using h_subset;
  have h_group : ∏ p ∈ Finset.filter (fun p => Nat.Prime p ∧ (sdiv A p).Nonempty ∧ (sdiv B p).Nonempty) (Finset.range (n + 1)), (1 - 1 / (p : ℝ))⁻¹ ≤ ∏ j ∈ Finset.image k (Finset.filter (fun p => Nat.Prime p ∧ (sdiv A p).Nonempty ∧ (sdiv B p).Nonempty) (Finset.range (n + 1))), (∏ p ∈ (Finset.filter (fun p => k p = j) (Finset.filter (fun p => Nat.Prime p ∧ (sdiv A p).Nonempty ∧ (sdiv B p).Nonempty) (Finset.range (n + 1)))), (1 - 1 / (p : ℝ))⁻¹) := by
    rw [ Finset.prod_image' ] ; aesop;
  have h_bound : ∀ j ∈ Finset.image k (Finset.filter (fun p => Nat.Prime p ∧ (sdiv A p).Nonempty ∧ (sdiv B p).Nonempty) (Finset.range (n + 1))), (∏ p ∈ (Finset.filter (fun p => k p = j) (Finset.filter (fun p => Nat.Prime p ∧ (sdiv A p).Nonempty ∧ (sdiv B p).Nonempty) (Finset.range (n + 1)))), (1 - 1 / (p : ℝ))⁻¹) ≤ E_val lam j (m j) := by
    intros j hj
    have h_subset : Finset.filter (fun p => k p = j) (Finset.filter (fun p => Nat.Prime p ∧ (sdiv A p).Nonempty ∧ (sdiv B p).Nonempty) (Finset.range (n + 1))) ⊆ L_common lam j A B := by
      simp +contextual [ Finset.subset_iff, L_common ];
      grind;
    apply prod_le_E_val;
    · exact fun x hx => Finset.mem_filter.mp ( h_subset hx ) |>.1;
    · exact le_trans ( Finset.card_le_card h_subset ) ( hL j );
  refine le_trans h_group <| le_trans ( Finset.prod_le_prod ?_ h_bound ) ?_;
  · exact fun _ _ => Finset.prod_nonneg fun _ _ => inv_nonneg.2 <| sub_nonneg.2 <| div_le_self zero_le_one <| mod_cast Nat.Prime.pos <| by aesop;
  · apply_rules [ partial_prod_le_D_val ]



end

section





open Finset BigOperators Filter
open scoped Topology

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma common_layer_index_le {n k : ℕ} {A B : Finset ℕ}
    (hAB : ProductAdmissible n A B) (hne : (L_common 2 k A B).Nonempty) : k ≤ n := by
  obtain ⟨p, hp⟩ := hne
  have hp' := Finset.mem_filter.mp hp
  obtain ⟨a, ha⟩ := hp'.2.1
  have ha' := Finset.mem_filter.mp ha
  have hab := Finset.mem_Icc.mp (hAB.1 ha'.1)
  have hpn : p ≤ n := (Nat.le_of_dvd (by omega) ha'.2).trans hab.2
  rw [I_layer_two] at hp'
  have hYp := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp'.1).1).1
  have hkY : k < dyadicScale k := (Nat.lt_succ_self k).trans Nat.lt_two_pow_self
  omega

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma largest_bad_layer (m : ℕ → ℕ) {n : ℕ} {A B : Finset ℕ}
    (hAB : ProductAdmissible n A B) (hbad : ¬ ∀ k, (L_common 2 k A B).card ≤ m k) :
    ∃ k, m k < (L_common 2 k A B).card ∧
      ∀ j, k < j → (L_common 2 j A B).card ≤ m j := by
  classical
  let F := (Finset.range (n+1)).filter (fun k => m k < (L_common 2 k A B).card)
  have hmem (k : ℕ) (hk : m k < (L_common 2 k A B).card) : k ∈ F := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
      have := common_layer_index_le hAB
        (Finset.card_pos.mp (by omega : 0 < (L_common 2 k A B).card))
      omega), hk⟩
  obtain ⟨j, hj⟩ := not_forall.mp hbad
  have hF : F.Nonempty := ⟨j, hmem j (lt_of_not_ge hj)⟩
  refine ⟨F.max' hF, (Finset.mem_filter.mp (F.max'_mem hF)).2, ?_⟩
  intro j hj
  by_contra h
  exact (Finset.le_max' F j (hmem j (lt_of_not_ge h))).not_gt hj


end
open Finset Filter ArithmeticFunction



set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma sum_log_Icc (n : ℕ) :
    ∑ m ∈ Finset.Icc 1 n, Real.log (m : ℝ) = Real.log (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih]
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    ring

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma sum_log_div_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ m ∈ Finset.Icc 1 n, (Real.log (n : ℝ) - Real.log (m : ℝ)) ≤ (n : ℝ) := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
    sum_log_Icc]
  have hterm : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp (n : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg n) (n + 1)
    have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
    have hle : (n : ℝ) ^ n / (n.factorial : ℝ) ≤
        ∑ k ∈ Finset.range (n + 1), (n : ℝ) ^ k / (k.factorial : ℝ) :=
      Finset.single_le_sum (f := fun k => (n : ℝ) ^ k / (k.factorial : ℝ))
        (fun k _ => by positivity) hmem
    exact hle.trans hsum
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hlog := Real.log_le_log (by positivity) hterm
  rw [Real.log_div (by positivity) hfac_pos.ne', Real.log_pow, Real.log_exp] at hlog
  exact hlog

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma harmonic_le_one_add_log (M : ℕ) (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ) ≤ 1 + Real.log (M : ℝ) := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at h1
      have h2 : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp [hk1_pos.ne']; ring
      linarith
    linarith

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma card_mul_log_le {n : ℕ} (hn : 2 ≤ n) {S : Finset ℕ}
    (hsub : S ⊆ Finset.Icc 1 n) (h1 : 1 ∈ S)
    (hdiv : ∀ m ∈ S, ∀ d : ℕ, d ∣ m → d ≠ 0 → d ∈ S) :
    (S.card : ℝ) * Real.log (n : ℝ) ≤
      (Real.log 4 + 5) * (n : ℝ) * ∑ d ∈ S, (1 : ℝ) / (d : ℝ) := by
  have hdiff : (S.card : ℝ) * Real.log (n : ℝ) - ∑ m ∈ S, Real.log (m : ℝ) ≤ (n : ℝ) := by
    have heq : (S.card : ℝ) * Real.log (n : ℝ) - ∑ m ∈ S, Real.log (m : ℝ) =
        ∑ m ∈ S, (Real.log (n : ℝ) - Real.log (m : ℝ)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [heq]
    calc ∑ m ∈ S, (Real.log (n : ℝ) - Real.log (m : ℝ))
        ≤ ∑ m ∈ Finset.Icc 1 n, (Real.log (n : ℝ) - Real.log (m : ℝ)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro m hm _
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have hmn : m ≤ n := (Finset.mem_Icc.mp hm).2
          have : Real.log (m : ℝ) ≤ Real.log (n : ℝ) :=
            Real.log_le_log (by exact_mod_cast hm1) (by exact_mod_cast hmn)
          linarith
      _ ≤ (n : ℝ) := sum_log_div_le n (by omega)
  have hsum_log : ∑ m ∈ S, Real.log (m : ℝ) ≤
      (Real.log 4 + 4) * (n : ℝ) * ∑ d ∈ S, (1 : ℝ) / (d : ℝ) := by
    have hvm : ∑ m ∈ S, Real.log (m : ℝ) = ∑ m ∈ S, ∑ k ∈ m.divisors, Λ k := by
      apply Finset.sum_congr rfl
      intro m _
      exact (ArithmeticFunction.vonMangoldt_sum).symm
    rw [hvm, Finset.sum_sigma']
    let φ : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun x => ⟨x.1 / x.2, x.2⟩
    have hφ_sub : (S.sigma (fun m => m.divisors)).image φ ⊆
        S.sigma (fun d => Finset.Ioc 0 (n / d)) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hx
      rcases hx with ⟨hmS, ⟨hkd, hm0⟩⟩
      have hk0 : x.2 ≠ 0 := fun h => hm0 (by simpa [h] using hkd)
      have hq_dvd : x.1 / x.2 ∣ x.1 := Nat.div_dvd_of_dvd hkd
      have hq0 : x.1 / x.2 ≠ 0 := by
        intro hq
        have := Nat.div_mul_cancel hkd
        rw [hq, zero_mul] at this
        exact hm0 this.symm
      have hqS : x.1 / x.2 ∈ S := hdiv x.1 hmS (x.1 / x.2) hq_dvd hq0
      have hm_le : x.1 ≤ n := (Finset.mem_Icc.mp (hsub hmS)).2
      have hk_le : x.2 ≤ n / (x.1 / x.2) := by
        rw [Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hq0)]
        rw [mul_comm, Nat.div_mul_cancel hkd]
        exact hm_le
      exact Finset.mem_sigma.mpr ⟨hqS, Finset.mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hk0, hk_le⟩⟩
    have hφ_inj : Set.InjOn φ (S.sigma (fun m => m.divisors) : Set (Σ _ : ℕ, ℕ)) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_sigma, Nat.mem_divisors] at hx hy
      have h2 : x.2 = y.2 := congrArg Sigma.snd hxy
      have h1 : x.1 / x.2 = y.1 / y.2 := congrArg Sigma.fst hxy
      have h1' : x.1 = y.1 := by
        rw [← Nat.div_mul_cancel hx.2.1, ← Nat.div_mul_cancel hy.2.1, h1, h2]
      exact Sigma.ext h1' (heq_of_eq h2)
    have hle_sig : ∑ x ∈ S.sigma (fun m => m.divisors), Λ x.2 ≤
        ∑ y ∈ S.sigma (fun d => Finset.Ioc 0 (n / d)), Λ y.2 := by
      calc ∑ x ∈ S.sigma (fun m => m.divisors), Λ x.2
          = ∑ y ∈ (S.sigma (fun m => m.divisors)).image φ, Λ y.2 :=
            (Finset.sum_image (f := fun y : (Σ _ : ℕ, ℕ) => Λ y.2) hφ_inj).symm
        _ ≤ ∑ y ∈ S.sigma (fun d => Finset.Ioc 0 (n / d)), Λ y.2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hφ_sub
              (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    refine hle_sig.trans ?_
    rw [Finset.sum_sigma]
    calc ∑ d ∈ S, ∑ k ∈ Finset.Ioc 0 (n / d), Λ k
        ≤ ∑ d ∈ S, (Real.log 4 + 4) * ((n : ℝ) / (d : ℝ)) := by
          apply Finset.sum_le_sum
          intro d hd
          have hd_pos : 0 < d := (Finset.mem_Icc.mp (hsub hd)).1
          have hfloor : ⌊(n : ℝ) / (d : ℝ)⌋₊ = n / d := by
            rw [Nat.floor_eq_iff (by positivity)]
            have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
            constructor
            · rw [le_div_iff₀ hd_posR]
              exact_mod_cast Nat.div_mul_le_self n d
            · rw [div_lt_iff₀ hd_posR]
              have h1 : n = d * (n / d) + n % d := (Nat.div_add_mod n d).symm
              have h2 : n % d < d := Nat.mod_lt n hd_pos
              have h3 : n < (n / d + 1) * d := by nlinarith
              exact_mod_cast h3
          have hpsi : ∑ k ∈ Finset.Ioc 0 (n / d), Λ k = Chebyshev.psi ((n : ℝ) / (d : ℝ)) := by
            rw [Chebyshev.psi, hfloor]
          rw [hpsi]
          exact Chebyshev.psi_le_const_mul_self (by positivity)
      _ = (Real.log 4 + 4) * (n : ℝ) * ∑ d ∈ S, (1 : ℝ) / (d : ℝ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro d _
          ring
  have hone_le : (1 : ℝ) ≤ ∑ d ∈ S, (1 : ℝ) / (d : ℝ) := by
    have := Finset.single_le_sum (f := fun d : ℕ => (1 : ℝ) / (d : ℝ))
      (fun d _ => by positivity) h1
    simpa using this
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith



open Finset Filter

def harm (S : Finset ℕ) : ℝ := ∑ x ∈ S, (1 : ℝ) / x

def closedDiv (S : Finset ℕ) : Prop :=
  ∀ m ∈ S, ∀ d : ℕ, d ∣ m → d ≠ 0 → d ∈ S

def hull (n : ℕ) (A : Finset ℕ) :=
  (Icc 1 n).filter fun x => ∃ a ∈ A, x ∣ a

lemma hullClosed (n : ℕ) (A : Finset ℕ) : closedDiv (hull n A) := by
  intro m hm d hd hd0
  obtain ⟨hm,a,ha,h⟩ := mem_filter.mp hm
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hd0,
    (Nat.le_of_dvd (mem_Icc.mp hm).1 hd).trans (mem_Icc.mp hm).2⟩,a,ha,hd.trans h⟩

lemma harmMono {S T : Finset ℕ} (h : S ⊆ T) : harm S ≤ harm T :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)

lemma strip (P S : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (hs : closedDiv S) (hpos : ∀ x ∈ S, 0 < x) :
    ∃ T ⊆ S, (∀ x ∈ T, ∀ p ∈ P, ¬p ∣ x) ∧
      harm S ≤ (∏ p ∈ P, (1 - 1/(p : ℝ))⁻¹) * harm T := by
  induction P using Finset.induction_on generalizing S with
  | empty => exact ⟨S,Subset.rfl,by simp,by simp⟩
  | @insert p P h ih =>
    have prime := hp p (mem_insert_self ..)
    let U := S.filter (fun x => ¬ p ∣ x)
    have sub : U ⊆ S := filter_subset ..
    have hu : closedDiv U := by
      intro m hm d hd hd0
      obtain ⟨hm,hnd⟩ := mem_filter.mp hm
      exact mem_filter.mpr ⟨hs m hm d hd hd0,fun e => hnd (e.trans hd)⟩
    obtain ⟨T,ht,ha,hb⟩ := ih U (fun q hq => hp q (mem_insert_of_mem hq)) hu
      (fun x hx => hpos x (sub hx))
    refine ⟨T,ht.trans sub,?_,?_⟩
    · intro x hx q hq
      rcases mem_insert.mp hq with rfl | he
      · exact (mem_filter.mp (ht hx)).2
      exact ha x hx q he
    have divsub : sinv S p ⊆ S := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      obtain ⟨hx,hd⟩ := mem_filter.mp hx
      exact hs x hx _ (Nat.div_dvd_of_dvd hd)
        (Nat.div_pos (Nat.le_of_dvd (hpos x hx) hd) prime.pos).ne'
    have eq : harm (sdiv S p) = 1/(p : ℝ) * harm (sinv S p) := by
      unfold harm sinv
      rw [sum_image, mul_sum]
      · apply sum_congr rfl
        intro x hx
        have e : (x : ℝ) = (p : ℝ) * ↑(x/p) := by
          exact_mod_cast (Nat.mul_div_cancel' (mem_filter.mp hx).2).symm
        conv_lhs => rw [e]
        ring
      · intro x hx y hy e
        exact (Nat.div_mul_cancel (mem_filter.mp hx).2).symm.trans
          ((congrArg (· * p) e).trans (Nat.div_mul_cancel (mem_filter.mp hy).2))
    have part : harm (sdiv S p) + harm U = harm S :=
      sum_filter_add_sum_filter_not S (p ∣ ·) _
    have pos : 0 < 1 - 1/(p : ℝ) := sub_pos.mpr
      ((div_lt_one (by exact_mod_cast prime.pos)).mpr (by exact_mod_cast prime.one_lt))
    rw [prod_insert h,mul_assoc]
    apply (le_inv_mul_iff₀ pos).mpr
    have he := mul_le_mul_of_nonneg_left (harmMono divsub) (by positivity : 0 ≤ 1/(p : ℝ))
    linarith only [part,eq,he,hb]

lemma copBound {n : ℕ} (hn : 2 ≤ n) (SA SB : Finset ℕ)
    (hSA_sub : SA ⊆ Icc 1 n) (hSB_sub : SB ⊆ Icc 1 n)
    (hcop : ∀ a ∈ SA, ∀ b ∈ SB, Nat.Coprime a b) :
    harm SA * harm SB ≤ 4 * Real.log n := by
    unfold harm
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    have hle_harm : ∑ x ∈ SA ×ˢ SB, ((1 : ℝ) / (x.1 : ℝ)) * ((1 : ℝ) / (x.2 : ℝ)) ≤
        ∑ m ∈ Finset.Icc 1 (n * n), (1 : ℝ) / (m : ℝ) := by
      let ψ : ℕ × ℕ → ℕ := fun x => x.1 * x.2
      have hψ_sub : (SA ×ˢ SB).image ψ ⊆ Finset.Icc 1 (n * n) := by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨x, hx, rfl⟩
        rcases Finset.mem_product.mp hx with ⟨h1, h2⟩
        have h1' := Finset.mem_Icc.mp (hSA_sub h1)
        have h2' := Finset.mem_Icc.mp (hSB_sub h2)
        exact Finset.mem_Icc.mpr ⟨Nat.mul_pos h1'.1 h2'.1, Nat.mul_le_mul h1'.2 h2'.2⟩
      have hψ_inj : Set.InjOn ψ ↑(SA ×ˢ SB) := by
        intro x hx y hy hxy
        rcases Finset.mem_product.mp (Finset.mem_coe.mp hx) with ⟨hx1, hx2⟩
        rcases Finset.mem_product.mp (Finset.mem_coe.mp hy) with ⟨hy1, hy2⟩
        have h12 : Nat.Coprime x.1 y.2 := hcop x.1 hx1 y.2 hy2
        have h21 : Nat.Coprime y.1 x.2 := hcop y.1 hy1 x.2 hx2
        have hxy' : x.1 * x.2 = y.1 * y.2 := hxy
        have hd1 : x.1 ∣ y.1 := h12.dvd_of_dvd_mul_right ⟨x.2, hxy'.symm⟩
        have hd2 : y.1 ∣ x.1 := h21.dvd_of_dvd_mul_right ⟨y.2, hxy'⟩
        have heq1 : x.1 = y.1 := Nat.dvd_antisymm hd1 hd2
        have hx1_pos : 0 < x.1 := (Finset.mem_Icc.mp (hSA_sub hx1)).1
        have heq2 : x.2 = y.2 := Nat.eq_of_mul_eq_mul_left hx1_pos (heq1 ▸ hxy')
        exact Prod.ext heq1 heq2
      calc ∑ x ∈ SA ×ˢ SB, ((1 : ℝ) / (x.1 : ℝ)) * ((1 : ℝ) / (x.2 : ℝ))
          = ∑ x ∈ SA ×ˢ SB, (1 : ℝ) / ((ψ x : ℕ) : ℝ) := by
            apply Finset.sum_congr rfl
            intro x _
            simp only [ψ, Nat.cast_mul, one_div, mul_inv]
        _ = ∑ m ∈ (SA ×ˢ SB).image ψ, (1 : ℝ) / (m : ℝ) :=
            (Finset.sum_image (f := fun m : ℕ => (1 : ℝ) / (m : ℝ)) hψ_inj).symm
        _ ≤ ∑ m ∈ Finset.Icc 1 (n * n), (1 : ℝ) / (m : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hψ_sub (fun _ _ _ => by positivity)
    refine hle_harm.trans ?_
    have h1 := harmonic_le_one_add_log (n * n) (by nlinarith)
    have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlogn : Real.log 2 ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have hlog_sq : Real.log ((n * n : ℕ) : ℝ) = 2 * Real.log (n : ℝ) := by
      push_cast
      rw [Real.log_mul (by positivity) (by positivity)]
      ring
    linarith

def com (n : ℕ) (A B : Finset ℕ) :=
  (range (n+1)).filter fun p => Nat.Prime p ∧ (sdiv A p).Nonempty ∧ (sdiv B p).Nonempty

def cost (P : Finset ℕ) := ∏ p ∈ P, (1-1/(p : ℝ))⁻¹

lemma joint {n : ℕ} (hn : 2 ≤ n) (A B : Finset ℕ) :
    harm (hull n A) * harm (hull n B) ≤ cost (com n A B) * (4 * Real.log n) := by
  have hp : ∀ p ∈ com n A B, Nat.Prime p := fun p h => (mem_filter.mp h).2.1
  obtain ⟨T,ht,ha,hb⟩ := strip _ _ hp (hullClosed n A)
    (fun _ h => (mem_Icc.mp (mem_filter.mp h).1).1)
  have hc : ∀ a ∈ T, ∀ b ∈ hull n B, Nat.Coprime a b := by
    intro a h b g
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra bad
    obtain ⟨p,pr,hd⟩ := Nat.exists_prime_and_dvd bad
    have pa := hd.trans (Nat.gcd_dvd_left a b)
    have pb := hd.trans (Nat.gcd_dvd_right a b)
    obtain ⟨hl,x,hx,he⟩ := mem_filter.mp (ht h)
    obtain ⟨_,y,hy,hf⟩ := mem_filter.mp g
    have hh := mem_Icc.mp hl
    exact ha a h p (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.le_of_dvd hh.1 pa).trans hh.2)),pr,⟨x,mem_filter.mpr ⟨hx,pa.trans he⟩⟩,
      ⟨y,mem_filter.mpr ⟨hy,pb.trans hf⟩⟩⟩) pa
  refine (mul_le_mul_of_nonneg_right hb (show 0 ≤ harm (hull n B) by unfold harm; positivity)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (copBound hn _ _ (ht.trans (filter_subset ..))
    (filter_subset ..) hc) (prod_nonneg fun p h => zero_le_one.trans (inverse_euler_ge_one p (hp p h)))

def D := D_val 2 rectangleMultiplicity

lemma highCost (n k : ℕ) (A B : Finset ℕ)
    (hh : ∀ j, k < j → (L_common 2 j A B).card ≤ rectangleMultiplicity j) :
    M_layer 2 k * cost (com n A B) ≤ D := by
  let P := primesUpTo (Y_val 2 (k+1))
  let S := com n A B
  have hs : S \ P = ((Ioc ⌊Y_val 2 (k+1)⌋₊ n).filter Nat.Prime).filter
      (fun p => (sdiv A p).Nonempty ∧ (sdiv B p).Nonempty) := by
    ext p
    simp only [S,com,P,primesUpTo,mem_filter,mem_Ioc]
    grind
  have hm : cost (S ∩ P) ≤ cost P := by
    unfold cost
    rw [← prod_sdiff (inter_subset_right (s₁ := S) (s₂ := P))]
    apply le_mul_of_one_le_left
    · exact prod_nonneg fun p h => zero_le_one.trans
        (inverse_euler_ge_one p (mem_filter.mp (mem_inter.mp h).2).2)
    exact one_le_prod fun p h => inverse_euler_ge_one p (mem_filter.mp (mem_sdiff.mp h).1).2
  have he : cost S = cost (S ∩ P) * cost (S \ P) := (prod_inter_mul_prod_sdiff ..).symm
  have hp := M_layer_positive 2 k
  change M_layer 2 k * cost S ≤ D
  rw [he,← mul_assoc,hs]
  refine (mul_le_of_le_one_left ?_ ?_).trans
    (high_product 2 (by norm_num) _ rectangle_log_summable k A B n hh)
  · exact prod_nonneg fun p h => zero_le_one.trans
      (inverse_euler_ge_one p (mem_filter.mp (mem_filter.mp h).1).2)
  · refine (mul_le_mul_of_nonneg_left hm hp.le).trans ?_
    unfold cost
    rw [prod_inv_distrib]
    exact (mul_inv_cancel₀ hp.ne').le

lemma harmPos (S : Finset ℕ) : 0 ≤ harm S := by unfold harm; positivity

set_option maxHeartbeats 1200000 in
lemma scaled {n x : ℕ} (hn : 2 ≤ n) (_hx : x ≤ n) (hnx : n ≤ x^2)
    (A T : Finset ℕ) (Y g : ℝ) (hy : 1 ≤ Y) (hg : 1 ≤ g)
    (hlog : Real.log Y ≤ 102*g)
    (ht : T ⊆ hull n A) (hb : ∀ t ∈ T, (t : ℝ)*Y ≤ x) :
    (T.card : ℝ) * Real.log n * Y ≤ 300*g*x*harm (hull n A) := by
  have gp : 0 < g := by linarith
  have yp : 0 < Y := by linarith
  rcases T.eq_empty_or_nonempty with he | ⟨a,ha⟩
  · rw [he,card_empty,Nat.cast_zero,zero_mul,zero_mul]
    exact mul_nonneg (by positivity) (harmPos _)
  let z := T.max' ⟨a,ha⟩
  have hz : z ∈ T := T.max'_mem _
  have zp : 1 ≤ z := (mem_Icc.mp (mem_filter.mp (ht hz)).1).1
  have zr : (0 : ℝ) < z := by exact_mod_cast zp
  let S := (hull n A) ∩ Icc 1 z
  have ts : T ⊆ S := fun t h => mem_inter.mpr ⟨ht h,mem_Icc.mpr
    ⟨(mem_Icc.mp (mem_filter.mp (ht h)).1).1,le_max' _ _ h⟩⟩
  have div : closedDiv S := by
    intro m hm d hd hd0
    obtain ⟨h1,h2⟩ := mem_inter.mp hm
    have hl := mem_Icc.mp h2
    exact mem_inter.mpr ⟨hullClosed n A m h1 d hd hd0,mem_Icc.mpr
      ⟨Nat.pos_of_ne_zero hd0,(Nat.le_of_dvd hl.1 hd).trans hl.2⟩⟩
  have one := div z (ts hz) 1 (one_dvd _) one_ne_zero
  have sh : harm S ≤ harm (hull n A) := harmMono inter_subset_left
  have h1 : 1 ≤ harm (hull n A) := by
    have h := (harmMono (singleton_subset_iff.mpr one)).trans sh
    simpa [harm] using h
  have ct : (T.card : ℝ) ≤ z := by
    exact_mod_cast (card_le_card (ts.trans (show S ⊆ Icc 1 z from inter_subset_right))).trans
      (by simp)
  have cl : (T.card : ℝ)*Real.log z ≤ 8*z*harm (hull n A) := by
    by_cases e : z = 1
    · simp only [e,Nat.cast_one,Real.log_one,mul_zero]
      exact mul_nonneg (by norm_num) (harmPos _)
    have l := card_mul_log_le (show 2 ≤ z by omega) inter_subset_right one div
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card ts))
      (Real.log_natCast_nonneg z)).trans (l.trans ?_)
    have c : Real.log 4 + 5 ≤ 8 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right c zr.le) sh (harmPos _) (by positivity)
  have zy := hb z hz
  have xp : (0 : ℝ) < x := (mul_pos zr yp).trans_le zy
  have ln := Real.log_le_log (by positivity : (0 : ℝ) < n)
    (show (n : ℝ) ≤ (x : ℝ)^2 by exact_mod_cast hnx)
  rw [Real.log_pow] at ln
  norm_num at ln
  have lx := Real.log_le_sub_one_of_pos (div_pos xp (mul_pos zr yp))
  rw [Real.log_div xp.ne' (mul_pos zr yp).ne',Real.log_mul zr.ne' yp.ne'] at lx
  have aux : (T.card : ℝ)*Real.log n ≤
      2*((T.card : ℝ)*Real.log z + z*(102*g + x/(z*Y))) := by
    have l : Real.log n ≤ 2*(Real.log z + (102*g + x/(z*Y))) := by linarith
    nlinarith only [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg T.card),
      mul_le_mul_of_nonneg_right ct (by positivity : 0 ≤ 102*g+x/(z*Y))]
  refine (mul_le_mul_of_nonneg_right aux yp.le).trans ?_
  rw [show 2*((T.card : ℝ)*Real.log z + z*(102*g + x/(z*Y)))*Y =
    2*((T.card : ℝ)*Real.log z*Y + z*Y*(102*g) + x) by field_simp; ring]
  have hh := harmPos (hull n A)
  have t1 := mul_le_mul_of_nonneg_right zy hh
  have t2 := mul_le_mul_of_nonneg_right hg (mul_nonneg xp.le hh)
  have t3 := mul_le_mul_of_nonneg_left h1 (mul_nonneg gp.le xp.le)
  nlinarith only [mul_le_mul_of_nonneg_right cl yp.le,t1,t2,t3,
    mul_le_mul_of_nonneg_right zy gp.le,mul_le_mul_of_nonneg_right hg xp.le,xp]

def W := rectangleWeight rectangleMultiplicity rectangleGrowth

lemma gLog (k : ℕ) : Real.log (Y_val 2 k) ≤ 102 * rectangleGrowth k := by
  rw [Y_val_two,dyadicScale_log]
  have h : (k : ℝ) ≤ ((k-100 : ℕ) : ℝ) + 100 := by exact_mod_cast (by omega : k ≤ k-100+100)
  unfold rectangleGrowth
  nlinarith [Real.log_two_lt_d9,Nat.cast_nonneg (α := ℝ) (k-100)]

lemma quotientBound {n x : ℕ} (hn : 2 ≤ n) (hx : x ≤ n) (hnx : n ≤ x^2)
    (A : Finset ℕ) (ha : A ⊆ Icc 1 x) (L : Finset ℕ) (k : ℕ) (hl : L ⊆ I_layer 2 k) :
    ((L.biUnion (sinv A)).card : ℝ) * Real.log n * Y_val 2 k ≤
      300 * rectangleGrowth k * x * harm (hull n A) := by
  have hy : 1 ≤ Y_val 2 k := by rw [Y_val_two]; exact_mod_cast dyadicScale_pos k
  apply scaled hn hx hnx A _ _ _ hy (rectangleGrowth_ge_one k) (gLog k)
  · intro t ht
    obtain ⟨p,hp,he⟩ := mem_biUnion.mp ht
    obtain ⟨a,hh,rfl⟩ := mem_image.mp he
    obtain ⟨hh,hd⟩ := mem_filter.mp hh
    have h := mem_Icc.mp (ha hh)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h.1 hd)
      (mem_filter.mp (hl hp)).2.pos,(Nat.div_le_self ..).trans (h.2.trans hx)⟩,
      a,hh,Nat.div_dvd_of_dvd hd⟩
  · intro t ht
    obtain ⟨p,hp,he⟩ := mem_biUnion.mp ht
    obtain ⟨a,hh,rfl⟩ := mem_image.mp he
    obtain ⟨hh,hd⟩ := mem_filter.mp hh
    have h := hl hp
    rw [I_layer_two] at h
    rw [Y_val_two]
    exact_mod_cast (Nat.mul_le_mul_left (a/p) (mem_Ico.mp (mem_filter.mp h).1).1).trans
      ((Nat.div_mul_cancel hd).le.trans (mem_Icc.mp (ha hh)).2)

set_option maxHeartbeats 1600000 in
lemma regularBound {n x : ℕ} (hn : 2 ≤ n) (hx : x ≤ n) (hnx : n ≤ x^2)
    (A B : Finset ℕ) (ha : A ⊆ Icc 1 x) (hab : ProductAdmissible n A B)
    (ra : WeightRegular W A) (rb : WeightRegular W B) :
    (A.card : ℝ)*B.card*Real.log n ≤ 360000*D*x*n := by
  have lp := Real.log_pos (show 1 < (n : ℝ) by exact_mod_cast (by omega : 1 < n))
  have hn2 : n ≤ n^2 := by nlinarith
  have hj := joint hn A B
  have dp : 0 < D := Real.exp_pos _
  have aux (Y g M : ℝ) (U V : Finset ℕ) (gp : 0 < g) (mp : 0 < M)
      (hc : M * cost (com n A B) ≤ D)
      (hrect : (A.card : ℝ)*B.card*g^2 ≤ Y^2*M*U.card*V.card)
      (hu : (U.card : ℝ)*Real.log n*Y ≤ 300*g*x*harm (hull n A))
      (hv : (V.card : ℝ)*Real.log n*Y ≤ 300*g*n*harm (hull n B))
      (yp : 0 < Y) :
      (A.card : ℝ)*B.card*Real.log n ≤ 360000*D*x*n := by
    have hj' : M * (harm (hull n A) * harm (hull n B)) ≤ D * (4 * Real.log n) := by
      refine (mul_le_mul_of_nonneg_left hj mp.le).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    have hab' := mul_le_mul hu hv (by positivity) (le_trans (by positivity) hu)
    apply le_of_mul_le_mul_right _ (show 0 < g^2 * Real.log n by positivity)
    linarith only [mul_le_mul_of_nonneg_right hrect (sq_nonneg (Real.log n)),
      mul_le_mul_of_nonneg_left hab' mp.le,
      mul_le_mul_of_nonneg_left hj' (show 0 ≤ 90000*g^2*x*n by positivity)]
  by_cases sm : ∀ j, (L_common 2 j A B).card ≤ rectangleMultiplicity j
  · apply aux 1 1 1 A B one_pos one_pos _ (by simp) _ _ one_pos
    · rw [one_mul]
      exact euler_common_product 2 (by norm_num) _ rectangle_log_summable n A B sm
    · apply scaled hn hx hnx A _ _ _ le_rfl le_rfl (by norm_num)
      · exact fun a h => mem_filter.mpr ⟨hab.1 h,a,h,dvd_refl _⟩
      · intro a h
        simpa using Nat.cast_le (α := ℝ) |>.mpr (mem_Icc.mp (ha h)).2
    · apply scaled hn le_rfl hn2 B _ _ _ le_rfl le_rfl (by norm_num)
      · exact fun b h => mem_filter.mpr ⟨hab.2.1 h,b,h,dvd_refl _⟩
      · intro b h
        simpa using Nat.cast_le (α := ℝ) |>.mpr (mem_Icc.mp (hab.2.1 h)).2
  obtain ⟨k,hk,hh⟩ := largest_bad_layer _ hab sm
  have hL : L_common 2 k A B ⊆ I_layer 2 k := filter_subset ..
  exact aux _ _ _ _ _ (zero_lt_one.trans_le (rectangleGrowth_ge_one k)) (M_layer_positive 2 k)
    (highCost n k A B hh)
    (regular_rectangle_cross_bound _ _ rectangleGrowth_ge_one hab ra rb k hk)
    (quotientBound hn hx hnx A ha _ k hL) (quotientBound hn le_rfl hn2 B hab.2.1 _ k hL)
    (by rw [Y_val_two]; exact_mod_cast dyadicScale_pos k)

lemma oneSide (hs : Summable (fun k => W k * (N_layer 2 k : ℝ)))
    (hw : weightTotal W < 77/1000)
    {n d : ℕ} (hn : 2 ≤ n) (hd : 0 < d) (hnd : n ≤ (n/d)^2)
    (A B : Finset ℕ) (hab : ProductAdmissible n A B) :
    ((sdiv A d).card * (B.card : ℝ)) * Real.log n / (n : ℝ)^2 ≤ 1440000*D/d := by
  let T := sinv A d
  have sub : T ⊆ Icc 1 (n/d) := by
    intro t ht
    obtain ⟨a,h,rfl⟩ := mem_image.mp ht
    obtain ⟨h,he⟩ := mem_filter.mp h
    have hh := mem_Icc.mp (hab.1 h)
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hh.1 he) hd,Nat.div_le_div_right hh.2⟩
  have had : ProductAdmissible n T B := by
    refine ⟨sub.trans (Icc_subset_Icc le_rfl (Nat.div_le_self ..)),hab.2.1,?_⟩
    intro a ha b hb c hc e he eq
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hc
    obtain ⟨hu,du⟩ := mem_filter.mp hu
    obtain ⟨hv,dv⟩ := mem_filter.mp hv
    have h := congrArg (d * ·) eq
    rw [← mul_assoc,← mul_assoc,Nat.mul_div_cancel' du,Nat.mul_div_cancel' dv] at h
    obtain ⟨rfl,rfl⟩ := hab.2.2 u hu b hb v hv e he h
    exact ⟨rfl,rfl⟩
  have eq : (sdiv A d).card = T.card := by
    symm
    apply card_image_of_injOn
    intro a ha b hb e
    exact (Nat.div_mul_cancel (mem_filter.mp ha).2).symm.trans
      ((congrArg (· * d) e).trans (Nat.div_mul_cancel (mem_filter.mp hb).2))
  have wn : ∀ k, 0 ≤ W k := rectangleWeight_nonneg _ _
    (fun k => zero_le_one.trans (rectangleGrowth_ge_one k))
  obtain ⟨U,hu,ru,cu⟩ := weighted_subset W wn hs T
  obtain ⟨V,hv,rv,cv⟩ := weighted_subset W wn hs B
  have b := regularBound hn (Nat.div_le_self ..) hnd U V (hu.trans sub)
    (admissible_subset had hu hv) ru rv
  have cu' : (T.card : ℝ) ≤ 2*U.card := by nlinarith [Nat.cast_nonneg (α := ℝ) T.card]
  have cv' : (B.card : ℝ) ≤ 2*V.card := by nlinarith [Nat.cast_nonneg (α := ℝ) B.card]
  have cc := mul_le_mul cu' cv' (by positivity) (by positivity)
  have hdn : (↑(n/d) : ℝ)*d ≤ n := by exact_mod_cast Nat.div_mul_le_self n d
  have dp : 0 < D := Real.exp_pos _
  rw [eq,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right cc
    (mul_nonneg (Real.log_natCast_nonneg n) (Nat.cast_nonneg (α := ℝ) d)),
    mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α := ℝ) d),
    mul_le_mul_of_nonneg_left hdn (show 0 ≤ 1440000*D*n by positivity)]

end
end ValuationBound

open ValuationBound Filter Finset

theorem OMA.solution : OMA.R_Erdos490_erdos_490_variants_limit_R1_H1_R1.H2 := by
  intro p hp δ hδ
  have dp : 0 < D := Real.exp_pos _
  have lim : Tendsto (fun k : ℕ => (p : ℝ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hp.one_lt)
  filter_upwards [lim.eventually (eventually_ge_atTop (1440000*D/(δ/2)))] with k hk
  let d := p^k
  have hd : 0 < d := pow_pos hp.pos _
  have small : 1440000*D/(d : ℝ) ≤ δ/2 := by
    rw [div_le_iff₀ (by positivity),mul_comm (δ/2)]
    apply (div_le_iff₀ (half_pos hδ)).mp
    simpa [d] using hk
  filter_upwards [eventually_ge_atTop (2*d*d),eventually_ge_atTop 2] with n hn hn2
  have hnd : n ≤ (n/d)^2 := by
    have h : 2*d ≤ n/d := (Nat.le_div_iff_mul_le hd).mpr hn
    have h' : n < (n/d + 1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
    nlinarith
  intro A B hab
  change ProductAdmissible n A B at hab
  have rev : ProductAdmissible n B A := by
    refine ⟨hab.2.1,hab.1,?_⟩
    intro a ha b hb c hc e he eq
    exact (hab.2.2 b hb a ha e he c hc (by rwa [mul_comm b,mul_comm e])).symm
  have l := (oneSide rectangle_weights_summable rectangle_weightTotal_lt hn2 hd hnd A B hab).trans small
  have r := (oneSide rectangle_weights_summable rectangle_weightTotal_lt hn2 hd hnd B A rev).trans small
  rw [mul_comm (↑(sdiv B d).card : ℝ)] at r
  exact (add_le_add l r).trans (by ring : δ/2 + δ/2 = δ).le
