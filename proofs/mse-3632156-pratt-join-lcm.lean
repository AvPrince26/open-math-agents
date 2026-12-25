import OMAStatements.S_mse_3632156_pratt_join_lcm
import Mathlib

namespace OMA.MSE3632156PRATTJOINLCM

open OMA.S_mse_3632156_pratt_join_lcm

open OMA.S_mse_3632156_pratt_join_lcm

theorem below_le (a n : ℕ+) (h : Relation.ReflTransGen Cover a n) : (a : ℕ) ≤ (n : ℕ) := by
  induction h with
  | refl => exact le_refl _
  | @tail m n _ hmn ih =>
    obtain ⟨p, _, _, hm⟩ := hmn
    have hx : (m : ℕ) ≤ (n : ℕ) := by rw [hm]; exact Nat.sub_le _ _
    exact le_trans ih hx

theorem key (a n : ℕ+) (h : Relation.ReflTransGen Cover a n) :
    ∀ p : ℕ, p.Prime → p ∣ (n : ℕ) →
      (∀ k : ℕ, p ^ k ∣ (n : ℕ) → p ^ k ∣ (a : ℕ)) ∨
      ∃ w : ℕ+, (w : ℕ) = (n : ℕ) - (n : ℕ) / p ∧ Relation.ReflTransGen Cover a w := by
  induction h with
  | refl => intro p _ _; exact Or.inl (fun k hk => hk)
  | @tail m n ham hmn ih =>
    intro p hp hpn
    obtain ⟨q, hq, hqn, hm⟩ := hmn
    by_cases hqp : q = p
    · subst hqp
      exact Or.inr ⟨m, hm, ham⟩
    · have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr (fun h => hqp h.symm)
      obtain ⟨t, ht⟩ : p * q ∣ (n : ℕ) := hcop.mul_dvd_of_dvd_of_dvd hpn hqn
      obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by have := hp.pos; omega⟩
      obtain ⟨s, rfl⟩ : ∃ s, q = s + 1 := ⟨q - 1, by have := hq.pos; omega⟩
      have hnq : (n : ℕ) / (s + 1) = (r + 1) * t := by
        rw [ht]; exact Nat.div_eq_of_eq_mul_right (Nat.succ_pos s) (by ring)
      have hmv : (m : ℕ) = (r + 1) * (s * t) := by
        rw [hm, hnq, ht]; exact Nat.sub_eq_of_eq_add (by ring)
      have hnp : (n : ℕ) / (r + 1) = (s + 1) * t := by
        rw [ht]; exact Nat.div_eq_of_eq_mul_right (Nat.succ_pos r) (by ring)
      have hpm : (r + 1) ∣ (m : ℕ) := ⟨s * t, hmv⟩
      rcases ih (r + 1) hp hpm with h1 | ⟨w, hw, haw⟩
      · left
        intro k hk
        apply h1
        rw [ht, show (r + 1) * (s + 1) * t = (r + 1) * t * (s + 1) by ring] at hk
        have h2 : (r + 1) ^ k ∣ (r + 1) * t := (hcop.pow_left k).dvd_of_dvd_mul_right hk
        have h3 : (r + 1) ^ k ∣ s * ((r + 1) * t) := Dvd.dvd.mul_left h2 s
        rw [hmv, show (r + 1) * (s * t) = s * ((r + 1) * t) by ring]
        exact h3
      · right
        have hmp : (m : ℕ) / (r + 1) = s * t := Nat.div_eq_of_eq_mul_right (Nat.succ_pos r) hmv
        have hwv : (w : ℕ) = r * (s * t) := by
          rw [hw, hmp, hmv]; exact Nat.sub_eq_of_eq_add (by ring)
        have hval : (n : ℕ) - (n : ℕ) / (r + 1) = (s + 1) * (r * t) := by
          rw [hnp, ht]; exact Nat.sub_eq_of_eq_add (by ring)
        have hlt : (n : ℕ) / (r + 1) < (n : ℕ) := Nat.div_lt_self n.pos hp.one_lt
        refine ⟨⟨(n : ℕ) - (n : ℕ) / (r + 1), Nat.sub_pos_of_lt hlt⟩, rfl, ?_⟩
        refine Relation.ReflTransGen.tail haw ?_
        refine ⟨s + 1, hq, ?_, ?_⟩
        · show (s + 1) ∣ (n : ℕ) - (n : ℕ) / (r + 1)
          rw [hval]
          exact Dvd.intro _ rfl
        · show (w : ℕ) = ((n : ℕ) - (n : ℕ) / (r + 1)) - ((n : ℕ) - (n : ℕ) / (r + 1)) / (s + 1)
          rw [hval, Nat.mul_div_cancel_left _ (Nat.succ_pos s), hwv]
          symm
          exact Nat.sub_eq_of_eq_add (by ring)

theorem main' : 
    ∀ a b j : ℕ+, IsJoin a b j → (j : ℕ) ∣ Nat.lcm (a : ℕ) (b : ℕ)
    := by
  intro a b j h
  obtain ⟨haj, hbj, hmin⟩ := h
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hk
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp
  have hpj : p ∣ (j : ℕ) := dvd_trans (dvd_pow_self p hkpos.ne') hk
  rcases key a j haj p hp hpj with h1 | ⟨w1, hw1, haw1⟩
  · exact dvd_trans (h1 k hk) (Nat.dvd_lcm_left _ _)
  rcases key b j hbj p hp hpj with h2 | ⟨w2, hw2, haw2⟩
  · exact dvd_trans (h2 k hk) (Nat.dvd_lcm_right _ _)
  exfalso
  have hww : w1 = w2 := PNat.eq (hw1.trans hw2.symm)
  subst hww
  have hle := below_le j w1 (hmin w1 haw1 haw2)
  have hd : 0 < (j : ℕ) / p := Nat.div_pos (Nat.le_of_dvd j.pos hpj) hp.pos
  have hj := j.pos
  omega

end OMA.MSE3632156PRATTJOINLCM

theorem OMA.solution : type_of% @OMA.S_mse_3632156_pratt_join_lcm.main := by
  exact OMA.MSE3632156PRATTJOINLCM.main'
