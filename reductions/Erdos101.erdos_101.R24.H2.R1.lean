import OMAReductions.R_Erdos101_erdos_101_R24

namespace OMA.R_Erdos101_erdos_101_R24_H2_R1

open EuclideanGeometry
open scoped Classical Finset BigOperators

/-! Split according to cubic concentration on just one side of the matched chords.
The diffuse case can choose its own concentration threshold. In the concentrated
case we only need to count secants with both a zero and a nonzero evaluation. -/

/-- Elementary incidence count for a marked subset of chord endpoints.
Each exceptional chord costs at most two incidences. -/
def H1 : Prop :=
  ∀ (X T : Finset ℝ²) (D E F : Finset (AffineSubspace ℝ ℝ²)) (d : ℝ),
    T ⊆ X →
    (∀ L ∈ D, (X.filter (fun p => p ∈ L)).card = 2) →
    (∀ p ∈ T, d ≤ ((D.filter (fun L => p ∈ L)).card : ℝ)) →
    (∀ L ∈ D, ∀ p ∈ T, p ∈ L → L ∈ E ∪ F) →
    E.card ≤ 3 →
    d * (T.card : ℝ) ≤ 6 + 2 * (F.card : ℝ)

/-- Sparse matched chords when one endpoint class is diffuse on all cubics. -/
def H2 : Prop :=
  ∀ a : ℝ, 0 < a → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ (S X Y : Finset ℝ²) (D : Finset (AffineSubspace ℝ ℝ²)),
      N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      X ⊆ S → Y ⊆ S → Disjoint X Y →
      (∀ L ∈ D, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        (X.filter (fun p => p ∈ L)).card = 2 ∧
        (Y.filter (fun p => p ∈ L)).card = 2) →
      (∀ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 → P.totalDegree ≤ 3 →
        ((X.filter (fun p => MvPolynomial.eval (fun i => p i) P = 0)).card : ℝ) ≤ δ * S.card) →
      (D.card : ℝ) < a * (S.card : ℝ) ^ 2

/-- Uniform subquadratic bound for four-point lines crossing a fixed cubic.
The polynomial may vary with the configuration. -/
def H3 : Prop :=
  ∀ b : ℝ, 0 < b → ∃ N : ℕ,
    ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)) (P : MvPolynomial (Fin 2) ℝ),
      N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      P ≠ 0 → P.totalDegree ≤ 3 →
      ((B.filter (fun L =>
        (∃ p ∈ S, p ∈ L ∧ MvPolynomial.eval (fun i => p i) P = 0) ∧
        (∃ q ∈ S, q ∈ L ∧ MvPolynomial.eval (fun i => q i) P ≠ 0))).card : ℝ) ≤ b * (S.card : ℝ) ^ 2

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R24.H2 := by
  intro count diffuse crossing ε he _
  let a := 3 * ε / 16
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨δ, hd, N, hN⟩ := diffuse a ha
  let b := a * δ / 4
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨M, hM⟩ := crossing b hb
  obtain ⟨K, hK⟩ := exists_nat_gt (3 / b)
  refine ⟨max (max N M) K, ?_⟩
  intro S _ X Y B D hn cap hB _ _ _ _ _ hx hy hxy hD dense _ _ _ split deg cubic
  obtain ⟨hNM, hk⟩ := max_le_iff.mp hn
  obtain ⟨hnN, hnM⟩ := max_le_iff.mp hNM
  have lines : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
    fun L h => (hB L).mp h
  apply (not_lt_of_ge dense)
  apply hN S X Y D hnN cap hx hy hxy (fun L h => ⟨lines L (hD h), split L h⟩)
  intro P hp ht
  let T := X.filter (fun p => MvPolynomial.eval (fun i => p i) P = 0)
  let E := B.filter (fun L => ∀ p ∈ S, p ∈ L → MvPolynomial.eval (fun i => p i) P = 0)
  let F := B.filter (fun L =>
        (∃ p ∈ S, p ∈ L ∧ MvPolynomial.eval (fun i => p i) P = 0) ∧
        (∃ q ∈ S, q ∈ L ∧ MvPolynomial.eval (fun i => q i) P ≠ 0))
  have cover : ∀ L ∈ D, ∀ p ∈ T, p ∈ L → L ∈ E ∪ F := by
    intro L hl p hpt hpl
    obtain ⟨hpx, hz⟩ := Finset.mem_filter.mp hpt
    apply Finset.mem_union.mpr
    by_cases hall : ∀ q ∈ S, q ∈ L → MvPolynomial.eval (fun i => q i) P = 0
    · exact Or.inl (Finset.mem_filter.mpr ⟨hD hl, hall⟩)
    push Not at hall
    exact Or.inr (Finset.mem_filter.mpr ⟨hD hl, ⟨p, hx hpx, hpl, hz⟩, hall⟩)
  have bound := count X T D E F (a * S.card) (Finset.filter_subset _ _)
    (fun L h => (split L h).1)
    (fun p h => deg p (Finset.mem_union_left _ (Finset.mem_filter.mp h).1))
    cover (cubic P hp ht)
  have small : (F.card : ℝ) ≤ b * (S.card : ℝ) ^ 2 := hM S B P hnM cap lines hp ht
  have large : 3 < (S.card : ℝ) * b :=
    (div_lt_iff₀ hb).mp (hK.trans_le (by exact_mod_cast hk))
  have sqle : (S.card : ℝ) ≤ (S.card : ℝ) ^ 2 := by
    exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) S.card
  have big : 3 < b * (S.card : ℝ) ^ 2 := by
    rw [mul_comm] at large
    exact large.trans_le (mul_le_mul_of_nonneg_left sqle hb.le)
  by_contra! bad
  have prod := mul_le_mul_of_nonneg_left bad.le (show 0 ≤ a * (S.card : ℝ) by positivity)
  change a * (S.card : ℝ) * (δ * S.card) ≤ a * S.card * (T.card : ℝ) at prod
  unfold b at small big
  linarith

end OMA.R_Erdos101_erdos_101_R24_H2_R1
