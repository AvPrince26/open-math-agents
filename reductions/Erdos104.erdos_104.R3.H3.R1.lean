import OMAReductions.R_Erdos104_erdos_104_R3

namespace OMA.R_Erdos104_erdos_104_R3_H3_R1

open EuclideanGeometry
open scoped Classical

/-- Finite specialization to the real algebraic numbers. This is an existential
real closed field transfer problem after squaring the distances. -/
def H1 : Prop :=
  ∀ S : Finset ℝ², ∃ f : ℝ² → ℝ², Set.InjOn f ↑S ∧
    (∀ p ∈ S, ∀ i : Fin 2, IsAlgebraic ℚ (f p i)) ∧
    ∀ p ∈ S, ∀ q ∈ S, (dist p q = 1 → dist (f p) (f q) = 1) ∧
      (dist p q < 2 → dist (f p) (f q) < 2)

/-- Thin a family of triples of pair multiplicity at most two to a linear family.
Each index conflicts with at most three others, so greedy deletion costs at most four. -/
def H2 : Prop :=
  ∀ (V E : Finset ℝ²) (T : ℝ² → Finset ℝ²),
    (∀ e ∈ E, T e ⊆ V ∧ (T e).card = 3) →
    (∀ p ∈ V, ∀ q ∈ V, p ≠ q →
      (E.filter fun e => p ∈ T e ∧ q ∈ T e).card ≤ 2) →
    ∃ F ⊆ E, E.card ≤ 4 * F.card ∧
      ∀ e ∈ F, ∀ d ∈ F, e ≠ d → (T e ∩ T d).card ≤ 1

/-- The remaining geometric problem concerns linear triple systems only.
Vertices and edge labels are mapped to algebraic points and distinct algebraic
centers. No minimum degree or transcendence parameter is required. -/
def H3 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ (V F : Finset ℝ²) (T : ℝ² → Finset ℝ²)
    (f : ℝ² → ℝ²), N ≤ V.card →
    Set.InjOn f ↑(V ∪ F) →
    (∀ p ∈ V ∪ F, ∀ i : Fin 2, IsAlgebraic ℚ (f p i)) →
    (∀ e ∈ F, T e ⊆ V ∧ (T e).card = 3) →
    (∀ e ∈ F, ∀ d ∈ F, e ≠ d → (T e ∩ T d).card ≤ 1) →
    (∀ e ∈ F, ∀ p ∈ T e, dist (f p) (f e) = 1) →
    (∀ e ∈ F, ∀ p ∈ T e, ∀ q ∈ T e, p ≠ q → dist (f p) (f q) < 2) →
    (F.card : ℝ) ≤ δ * (V.card : ℝ) ^ 2

theorem main : H1 → H2 → H3 → OMA.R_Erdos104_erdos_104_R3.H3 := by
  intro specializePoints thin sparse η hη D
  obtain ⟨N, bound⟩ := sparse (η / 4) (by positivity)
  refine ⟨N, ?_⟩
  intro V E hN hpair _ hrich _
  have triples : ∀ e ∈ E, ∃ t : Finset ℝ², (t ⊆ V ∧ t.card = 3) ∧
      (∀ p ∈ t, dist p e = 1) ∧
      ∀ p ∈ t, ∀ q ∈ t, p ≠ q → dist p q < 2 := by
    intro e he
    obtain ⟨a, ha, b, hb, c, hc, hab, hbc, hac, ua, ub, uc, ab, bc, ac⟩ := hrich e he
    refine ⟨{a,b,c}, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> assumption
    · simp [Finset.card_insert_of_notMem, hab, hac, hbc]
    · simp [ua, ub, uc]
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro p (rfl|rfl|rfl) q (rfl|rfl|rfl) h
      all_goals first | exact (h rfl).elim | assumption | rw [dist_comm]; assumption
  choose! T ht using triples
  have sizes := fun e (he : e ∈ E) => (ht e he).1
  obtain ⟨F, sub, count, linear⟩ := thin V E T sizes (by
    intro p hp q hq hpq
    refine le_trans (Finset.card_le_card ?_) (hpair p hp q hq hpq)
    intro e he
    obtain ⟨he, hp', hq'⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨he, (ht e he).2.1 p hp', (ht e he).2.1 q hq'⟩)
  obtain ⟨f, inj, alg, metric⟩ := specializePoints (V ∪ F)
  have inside : ∀ e ∈ F, ∀ p ∈ T e, p ∈ V ∪ F :=
    fun e he p hp => Finset.mem_union_left _ ((sizes e (sub he)).1 hp)
  have small := bound V F T f hN inj alg (fun e he => sizes e (sub he)) linear
    (fun e he p hp => (metric p (inside e he p hp) e (Finset.mem_union_right _ he)).1
      ((ht e (sub he)).2.1 p hp))
    (fun e he p hp q hq hne => (metric p (inside e he p hp) q (inside e he q hq)).2
      ((ht e (sub he)).2.2 p hp q hq hne))
  have cost : (E.card : ℝ) ≤ 4 * (F.card : ℝ) := by exact_mod_cast count
  linarith

end OMA.R_Erdos104_erdos_104_R3_H3_R1
