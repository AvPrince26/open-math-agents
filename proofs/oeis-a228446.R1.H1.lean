import OMAReductions.R_oeis_a228446_R1

-- Step oeis-a228446.R1.H1: hypothesis H1 of reduction oeis-a228446.R1
-- Credit: @para1lel
-- Source: Zhi-Wei Sun, On sums of primes and triangular numbers,
-- Conjecture 1.4 and OEIS A228446. Statement by @bear20252026.
-- Parent and final Nat.find argument by @vmancier, PR #128684.
-- Adapted fold_origin and origin from PRs #349974 and #350481 by @para1lel.

/-!
Bit k represents the odd integer 2k+1. For each j=1,…,707 the progression
j+(2j+1)t marks the odd multiples of 2j+1. Repeated doubling by shifts
produces these marks without a loop over all t. Since every composite
at most 2000001 has a prime factor below 1415, every unmarked bit in
the range represents a prime, after also marking bit zero.

For each x=1,…,241 shift this single prime mask by x(x+1)/2. OR of the
shifts covers every required index. We extract x from the resulting bit
and use the parent definition of the least witness.
-/

namespace PronicSieve

open OMA.S_oeis_a228446

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5400 in
theorem cover_mask :
    let stripe := fun p : ℕ => (List.range 20).foldl (fun v i =>
      if p*2^i < 1000001 then v ||| (v <<< (p*2^i)) else v) (1:ℕ)
    let marked := (List.range 707).foldl (fun v i =>
      v ||| (stripe (2*(i+1)+1) <<< (i+1))) 1
    let prime := (((1:ℕ) <<< 1000001)-1) ^^^ marked
    let cover := (List.range 241).foldl (fun v j =>
      v ||| (prime <<< ((j+1)*(j+2)/2))) 0
    (cover ||| (((1:ℕ) <<< 10001)-1)) % (1 <<< 1000001) =
      (1 <<< 1000001)-1 := by
  decide +kernel

theorem stripe_hit (p l t : ℕ) (ht : t < 2^l) (hb : p*t < 1000001) :
    ((List.range l).foldl (fun v i =>
      if p*2^i < 1000001 then v ||| (v <<< (p*2^i)) else v) (1:ℕ)).testBit (p*t) = true := by
  induction l generalizing t with
  | zero =>
    have ht0 : t=0 := by simp only [pow_zero] at ht; omega
    subst t
    simp
  | succ l ih =>
    rw [List.range_succ,List.foldl_append]
    simp only [List.foldl_cons,List.foldl_nil]
    by_cases h : t < 2^l
    · split
      · rw [Nat.testBit_or,Bool.or_eq_true]
        exact Or.inl (ih t h hb)
      · exact ih t h hb
    · have hle := Nat.mul_le_mul_left p (le_of_not_gt h)
      rw [if_pos (hle.trans_lt hb),Nat.testBit_or,Bool.or_eq_true]
      right
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,← Nat.mul_sub]
      rw [pow_succ] at ht
      exact ⟨hle,ih _ (by omega) (by rw [Nat.mul_sub]; omega)⟩

theorem fold_keep {α : Type} (g : α → ℕ) (L : List α) (v n : ℕ)
    (h : v.testBit n=true ∨ ∃ t ∈ L, (g t).testBit n=true) :
    (L.foldl (fun a t => a ||| g t) v).testBit n = true := by
  induction L generalizing v with
  | nil => simpa using h
  | cons t L ih =>
    apply ih
    rw [Nat.testBit_or,Bool.or_eq_true]
    rcases h with h|⟨j,hj,hg⟩
    · exact Or.inl (Or.inl h)
    rcases List.mem_cons.mp hj with rfl|hj
    · exact Or.inl (Or.inr hg)
    exact Or.inr ⟨j,hj,hg⟩

theorem sieve_sound (k : ℕ) (hk : k≤1000000) :
    let stripe := fun p : ℕ => (List.range 20).foldl (fun v i =>
      if p*2^i < 1000001 then v ||| (v <<< (p*2^i)) else v) (1:ℕ)
    let marked := (List.range 707).foldl (fun v i =>
      v ||| (stripe (2*(i+1)+1) <<< (i+1))) 1
    let prime := (((1:ℕ) <<< 1000001)-1) ^^^ marked
    prime.testBit k=true → (2*k+1).Prime := by
  intro stripe marked prime h
  by_contra hn
  suffices hbad : marked.testBit k=true by
    have mask (N i : ℕ) : (((1:ℕ) <<< N)-1).testBit i = decide (i<N) := by
      rw [Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one]
    dsimp only [prime] at h
    rw [Nat.testBit_xor,hbad,mask] at h
    simp [show k<1000001 by omega] at h
  apply fold_keep (fun i => stripe (2*(i+1)+1) <<< (i+1))
  by_cases h0 : k=0
  · exact Or.inl (by rw [h0]; decide)
  right
  let p := (2*k+1).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp1 := hp.one_lt
  have hp2 : p^2 ≤ 2*k+1 := Nat.minFac_sq_le_self (by omega) hn
  have hbound : p ≤ 1415 := by
    by_contra! h
    have := Nat.pow_le_pow_left (show 1416≤p by omega) 2
    omega
  obtain ⟨a,ha⟩ : p ∣ 2*k+1 := Nat.minFac_dvd _
  obtain ⟨⟨j,hj⟩,⟨t,ht⟩⟩ := Nat.odd_mul.mp (show Odd (p*a) by rw [← ha]; exact ⟨k,rfl⟩)
  have he : k=j+p*t := by rw [ht] at ha; nlinarith
  have htp : t ≤ p*t := by nlinarith
  refine ⟨j-1,List.mem_range.mpr (by omega),?_⟩
  rw [show j-1+1=j by omega,← hj,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨by omega,by rw [show k-j=p*t by omega]; exact stripe_hit p 20 t (by omega) (by omega)⟩

theorem fold_origin {α : Type} (g : α → ℕ) (l : List α) (v n : ℕ)
    (h : (l.foldl (fun a t => a ||| g t) v).testBit n = true) :
    v.testBit n=true ∨ ∃ t ∈ l, (g t).testBit n=true := by
  induction l generalizing v with
  | nil => exact Or.inl h
  | cons a l ih =>
    rcases ih _ h with h|⟨x,hx,hg⟩
    · rw [Nat.testBit_or,Bool.or_eq_true] at h
      exact h.imp_right (fun e => ⟨a,by simp,e⟩)
    · exact Or.inr ⟨x,List.mem_cons_of_mem _ hx,hg⟩

theorem origin (g : ℕ → ℕ) (s m n : ℕ)
    (h : ((List.range m).foldl (fun a t => a ||| (s <<< g t)) 0).testBit n=true) :
    ∃ j : ℕ, j < m ∧ g j ≤ n ∧ s.testBit (n-g j)=true := by
  rcases fold_origin (fun j => s <<< g j) _ _ _ h with h|⟨j,hj,hg⟩
  · simp at h
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hg
  exact ⟨j,List.mem_range.mp hj,hg⟩


theorem witnesses (n : ℕ) (hlo : 10000 < n) (hhi : n ≤ 1000000) :
    ∃ p, goodPrime n p := by
  let stripe := fun p : ℕ => (List.range 20).foldl (fun v i =>
    if p*2^i < 1000001 then v ||| (v <<< (p*2^i)) else v) (1:ℕ)
  let marked := (List.range 707).foldl (fun v i =>
    v ||| (stripe (2*(i+1)+1) <<< (i+1))) 1
  let prime := (((1:ℕ) <<< 1000001)-1) ^^^ marked
  let cover := (List.range 241).foldl (fun v j =>
    v ||| (prime <<< ((j+1)*(j+2)/2))) 0
  have hcov : (cover ||| (((1:ℕ) <<< 10001)-1)) % (1 <<< 1000001) =
      (1 <<< 1000001)-1 := cover_mask
  have hbit : cover.testBit n=true := by
    have he := congrArg (fun v : ℕ => v.testBit n) hcov
    simp only [Nat.one_shiftLeft,Nat.testBit_mod_two_pow,Nat.testBit_or,
      Nat.testBit_two_pow_sub_one,show n<1000001 by omega,show ¬n<10001 by omega,
      decide_true,decide_false,Bool.true_and,Bool.or_false] at he
    exact he
  obtain ⟨j,_,hj,hp⟩ := origin (fun j => (j+1)*(j+2)/2) prime _ _ hbit
  let x := j+1
  let k := n-x*(x+1)/2
  have hs : (2*k+1).Prime := sieve_sound k (by unfold k; omega) hp
  have h2 := Nat.mul_div_cancel' (Nat.even_mul_succ_self x).two_dvd
  refine ⟨2*k+1,hs,x,by unfold x; omega,?_⟩
  change x*(x+1)/2 ≤ n at hj
  unfold k
  omega

end PronicSieve

theorem OMA.solution : OMA.R_oeis_a228446_R1.H1 := by
  classical
  intro n hlo hhi
  have h := PronicSieve.witnesses n hlo hhi
  unfold OMA.S_oeis_a228446.a228446
  rw [dif_pos h]
  exact (Nat.find_spec h).1.ne_zero

