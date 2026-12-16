import OMAReductions.R_Erdos699_erdos_szekeres_strengthening_R2
import Mathlib

-- Reduction Erdos699.erdos_szekeres_strengthening.R2.H3.R1
-- Split the residual cubic-divisibility leaf at p = 3 versus p != 3.

namespace OMA.R_Erdos699_erdos_szekeres_strengthening_R2_H3_R1

def H1 : Prop := ∃ N : ℕ, ∀ n p j b s m : ℕ, N < n → p.Prime → 3 ≤ p → p = 3 →
    p < j → j ≤ n/2 → (p ≠ 3 ∨ 2*j ≠ n) →
    n = b*m → j = s*m → b.Coprime s →
    (∀ q : ℕ, q.Prime → q ∣ b → q ≤ p) →
    (∀ q e : ℕ, q.Prime → p < q → q^e ∣ n-1 → q^e ∣ s*(b-s)) →
    p ∣ n.choose j → n % p < p-1 →
    (j = p+1 ∨ ∃ r : ℕ, r.Prime ∧ p < r ∧ r ∣ j ∧ n % r < p ∧ ¬ r ∣ n.choose j) →
    ∃ q : ℕ, q.Prime ∧ p < q ∧ n % q < p ∧ q ∣ n.choose j

def H2 : Prop := ∃ N : ℕ, ∀ n p j b s m : ℕ, N < n → p.Prime → 3 ≤ p → p ≠ 3 →
    p < j → j ≤ n/2 → (p ≠ 3 ∨ 2*j ≠ n) →
    n = b*m → j = s*m → b.Coprime s →
    (∀ q : ℕ, q.Prime → q ∣ b → q ≤ p) →
    (∀ q e : ℕ, q.Prime → p < q → q^e ∣ n-1 → q^e ∣ s*(b-s)) →
    p ∣ n.choose j → n % p < p-1 →
    (j = p+1 ∨ ∃ r : ℕ, r.Prime ∧ p < r ∧ r ∣ j ∧ n % r < p ∧ ¬ r ∣ n.choose j) →
    ∃ q : ℕ, q.Prime ∧ p < q ∧ n % q < p ∧ q ∣ n.choose j

theorem main : H1 → H2 →
    OMA.R_Erdos699_erdos_szekeres_strengthening_R2.H3 := by
  intro h1 h2
  obtain ⟨N1, hN1⟩ := h1
  obtain ⟨N2, hN2⟩ := h2
  refine ⟨max N1 N2, fun n p j b s m hn hp hp3 hpj hjn hdisj hnb hjs hcop hqb hqpe hpdiv hmod hbranch => ?_⟩
  by_cases hp_eq3 : p = 3
  · exact hN1 n p j b s m (by omega) hp hp3 hp_eq3 hpj hjn hdisj hnb hjs hcop hqb hqpe hpdiv hmod hbranch
  · exact hN2 n p j b s m (by omega) hp hp3 hp_eq3 hpj hjn hdisj hnb hjs hcop hqb hqpe hpdiv hmod hbranch

end OMA.R_Erdos699_erdos_szekeres_strengthening_R2_H3_R1
