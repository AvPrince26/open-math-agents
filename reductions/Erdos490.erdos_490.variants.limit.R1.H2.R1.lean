import OMAReductions.R_Erdos490_erdos_490_variants_limit_R1

open Filter
open scoped Topology

namespace OMA.R_Erdos490_erdos_490_variants_limit_R1_H2_R1

/-- Finite compression. Group by the part supported on primes ≥ Y. For each
budget t take the largest size of an original cofactor fibre truncated at t.
Its jumps form U (respectively V). Any two original opposite fibres have
injective products, so maximizing fibres can be reused independently. -/
def H1 : Prop :=
  let adm := fun (n : ℕ) (A B : Finset ℕ) => A ⊆ Finset.Icc 1 n ∧ B ⊆ Finset.Icc 1 n ∧
    ∀ a ∈ A, ∀ b ∈ B, ∀ a' ∈ A, ∀ b' ∈ B, a*b = a'*b' → a = a' ∧ b = b'
  let sep := fun (Y K : ℕ) (A B : Finset ℕ) =>
    (∀ a ∈ A, ∀ b ∈ B, ∀ p : ℕ, p.Prime → Y ≤ p → p ∣ a → ¬p ∣ b) ∧
    ∀ z ∈ A ∪ B, ∃ u : ℕ, u ≤ K ∧ u ∣ z ∧ ∀ p : ℕ, p.Prime → p ∣ z / u → Y ≤ p
  let count := fun (Y n : ℕ) (U : Finset ℕ) (P : ℕ → Bool) =>
    ∑ u ∈ U, ((Finset.Icc 1 (n / u)).filter fun x =>
      ∀ p ∈ x.primeFactors, Y ≤ p ∧ P p = true).card
  ∀ Y K n : ℕ, ∀ A B : Finset ℕ, adm n A B → sep Y K A B →
    ∃ U V : Finset ℕ, U ⊆ Finset.Icc 1 K ∧ V ⊆ Finset.Icc 1 K ∧
      (∃ P : ℕ → Bool, A.card ≤ count Y n U P ∧ B.card ≤ count Y n V (fun p => !P p)) ∧
      ∀ m : ℕ, ∀ Q : ℕ → Bool, ∃ a b : Finset ℕ, adm m a b ∧
        count Y m U Q ≤ a.card ∧ count Y m V (fun p => !Q p) ≤ b.card

/-- Analytic problem with fixed finite lists of dilations. Optimize only
over two-colourings of the primes, with no product-injectivity constraints. -/
def H2 : Prop :=
  let count := fun (Y n : ℕ) (U : Finset ℕ) (P : ℕ → Bool) =>
    ∑ u ∈ U, ((Finset.Icc 1 (n / u)).filter fun x =>
      ∀ p ∈ x.primeFactors, Y ≤ p ∧ P p = true).card
  let score := fun (Y n : ℕ) (U V : Finset ℕ) (P : ℕ → Bool) =>
    (count Y n U P * count Y n V (fun p => !P p) : ℝ) * Real.log n / (n : ℝ)^2
  ∀ Y : ℕ, 2 ≤ Y → ∀ U V : Finset ℕ, ∃ f : ℕ → ℝ, ∃ L : ℝ,
    Tendsto f atTop (𝓝 L) ∧ ∀ n : ℕ, (∀ P : ℕ → Bool, score Y n U V P ≤ f n) ∧
      ∃ Q : ℕ → Bool, f n ≤ score Y n U V Q

lemma uniform {α : Type} (T : Finset α) (g : α → ℕ → ℝ) (ε : ℝ) (he : 0 < ε)
    (h : ∀ i : α, ∃ L : ℝ, Tendsto (g i) atTop (𝓝 L)) :
    ∀ᶠ n : ℕ in atTop, ∀ i ∈ T, ∀ᶠ m : ℕ in atTop, g i n ≤ g i m + ε := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    obtain ⟨L, hL⟩ := h i
    have close := (Metric.tendsto_nhds.mp hL) (ε / 2) (by linarith)
    filter_upwards [ih, close] with n hn cn
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · filter_upwards [close] with m cm
      rw [Real.dist_eq, abs_lt] at cn cm
      linarith
    · exact hn j hj

lemma monoScore (n a b c d : ℕ) (ha : a ≤ c) (hb : b ≤ d) :
    (a * b : ℝ) * Real.log n / (n : ℝ)^2 ≤ (c * d : ℝ) * Real.log n / (n : ℝ)^2 := by
  by_cases hn : n = 0
  · simp [hn]
  have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
  gcongr

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos490_erdos_490_variants_limit_R1.H2 := by
  classical
  intro compress analytic
  let adm := fun (n : ℕ) (A B : Finset ℕ) => A ⊆ Finset.Icc 1 n ∧ B ⊆ Finset.Icc 1 n ∧
    ∀ a ∈ A, ∀ b ∈ B, ∀ a' ∈ A, ∀ b' ∈ B, a*b = a'*b' → a = a' ∧ b = b'
  let sep := fun (Y K : ℕ) (A B : Finset ℕ) =>
    (∀ a ∈ A, ∀ b ∈ B, ∀ p : ℕ, p.Prime → Y ≤ p → p ∣ a → ¬p ∣ b) ∧
    ∀ z ∈ A ∪ B, ∃ u : ℕ, u ≤ K ∧ u ∣ z ∧ ∀ p : ℕ, p.Prime → p ∣ z / u → Y ≤ p
  let count := fun (Y n : ℕ) (U : Finset ℕ) (P : ℕ → Bool) =>
    ∑ u ∈ U, ((Finset.Icc 1 (n / u)).filter fun x =>
      ∀ p ∈ x.primeFactors, Y ≤ p ∧ P p = true).card
  let score := fun (Y n : ℕ) (U V : Finset ℕ) (P : ℕ → Bool) =>
    (count Y n U P * count Y n V (fun p => !P p) : ℝ) * Real.log n / (n : ℝ)^2
  unfold H1 at compress
  unfold H2 at analytic
  dsimp only at compress analytic
  unfold OMA.R_Erdos490_erdos_490_variants_limit_R1.H2
  dsimp only
  intro ε he
  filter_upwards [eventually_ge_atTop 2] with Y hY
  intro K
  have opt (i : Finset ℕ × Finset ℕ) : ∃ f : ℕ → ℝ, ∃ L : ℝ,
      Tendsto f atTop (𝓝 L) ∧ ∀ n : ℕ, (∀ P : ℕ → Bool, score Y n i.1 i.2 P ≤ f n) ∧
        ∃ Q : ℕ → Bool, f n ≤ score Y n i.1 i.2 Q := analytic Y hY i.1 i.2
  choose g L hg using opt
  let T := (Finset.Icc 1 K).powerset
  filter_upwards [uniform (T ×ˢ T) g ε he (fun i => ⟨L i, (hg i).1⟩)] with n hn
  intro A B hab hs
  obtain ⟨U,V,hu,hv,⟨P,ha,hb⟩,build⟩ := compress Y K n A B hab hs
  have hi : (U,V) ∈ T ×ˢ T := Finset.mem_product.mpr
    ⟨Finset.mem_powerset.mpr hu, Finset.mem_powerset.mpr hv⟩
  filter_upwards [hn (U,V) hi] with m hm
  obtain ⟨Q,hq⟩ := ((hg (U,V)).2 m).2
  obtain ⟨a,b,had,hc,hd⟩ := build m Q
  refine ⟨a,b,had,?_⟩
  exact (monoScore n _ _ _ _ ha hb).trans ((((hg (U,V)).2 n).1 P).trans
    (hm.trans (add_le_add_left (hq.trans (monoScore m _ _ _ _ hc hd)) ε)))

end OMA.R_Erdos490_erdos_490_variants_limit_R1_H2_R1
