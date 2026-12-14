import OMAReductions.R_Erdos611_erdos_611_parts_i_R1

/-!
# Exact Discharges of `k = 1` and `m = 1`, Dyadic Reduction (`m = 2^r`), and `k = 2` vs. `3 ≤ k` Split for `Erdos611.erdos_611.parts.i.R1.H2`

Unconditionally proves:
1. **`m = 1` discharge**: taking `T = Finset.univ` gives `1 * T.card = n ≤ n`, and every clique
   `S` with `2 ≤ S.card` has `(T ∩ S).Nonempty`.
2. **`k = 1` discharge**: when every maximal clique `S` satisfies `n ≤ 1 * S.card`, `S = Finset.univ`,
   so for any `n ≥ m` (with `1 ≤ m`, hence `1 ≤ n`), the singleton `T = {⟨0, _⟩}` satisfies
   `m * 1 ≤ n` and hits every maximal clique `S = Finset.univ`.
3. **Dyadic multiplier reduction in `m`**: for `2 ≤ m`, `m ≤ 2 ^ m` reduces target bound
   `m * T.card ≤ n` to the dyadic bound `2 ^ m * T.card ≤ n`.

Splits the remaining `2 ≤ k, 2 ≤ m` regime cleanly into:
- `H1`: half-order maximal cliques (`k = 2`, `m = 2 ^ r`, `1 ≤ r`);
- `H2`: smaller maximal clique fraction (`3 ≤ k`, `m = 2 ^ r`, `1 ≤ r`).
-/

namespace OMA.R_Erdos611_erdos_611_parts_i_R1_H2_R1

/-- Half-order maximal cliques (`k = 2`) at dyadic transversal ratios `m = 2 ^ r` (`1 ≤ r`). -/
def H1 : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n),
    (∀ S : Finset (Fin n), (∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) →
      (∀ w : Fin n, w ∉ S → ∃ u ∈ S, ¬ G.Adj w u) → n ≤ 2 * S.card) →
    ∃ T : Finset (Fin n), 2 ^ r * T.card ≤ n ∧
      ∀ S : Finset (Fin n), 2 ≤ S.card → (∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) →
        (∀ w : Fin n, w ∉ S → ∃ u ∈ S, ¬ G.Adj w u) → (T ∩ S).Nonempty

/-- General maximal clique fraction (`3 ≤ k`) at dyadic transversal ratios `m = 2 ^ r` (`1 ≤ r`). -/
def H2 : Prop :=
  ∀ k r : ℕ, 3 ≤ k → 1 ≤ r → ∃ N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n),
    (∀ S : Finset (Fin n), (∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) →
      (∀ w : Fin n, w ∉ S → ∃ u ∈ S, ¬ G.Adj w u) → n ≤ k * S.card) →
    ∃ T : Finset (Fin n), 2 ^ r * T.card ≤ n ∧
      ∀ S : Finset (Fin n), 2 ≤ S.card → (∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) →
        (∀ w : Fin n, w ∉ S → ∃ u ∈ S, ¬ G.Adj w u) → (T ∩ S).Nonempty

theorem main : H1 → H2 → OMA.R_Erdos611_erdos_611_parts_i_R1.H2 := by
  intro h2 hge3 k m hk hm
  by_cases hm1 : m = 1
  · subst hm1
    refine ⟨0, fun n _ G _ => ⟨Finset.univ, by simp, fun S hS2 _ _ => ?_⟩⟩
    rw [Finset.univ_inter]
    exact Finset.card_pos.mp (by omega)
  · by_cases hk1 : k = 1
    · subst hk1
      refine ⟨m, fun n hn G hmax => ?_⟩
      let v₀ : Fin n := ⟨0, by omega⟩
      refine ⟨{v₀}, by simp; omega, fun S _ hclq hmaxS => ?_⟩
      have hcard : n ≤ S.card := by simpa only [one_mul] using hmax S hclq hmaxS
      have huniv : S = Finset.univ := Finset.eq_univ_of_card S (by
        have hle := S.card_le_univ
        rw [Fintype.card_fin] at hle ⊢
        omega)
      refine ⟨v₀, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self v₀, ?_⟩⟩
      rw [huniv]
      exact Finset.mem_univ v₀
    · have hmle : m ≤ 2 ^ m := Nat.le_of_lt Nat.lt_two_pow_self
      by_cases hk2 : k = 2
      · subst hk2
        obtain ⟨N, hN⟩ := h2 m (by omega)
        refine ⟨N, fun n hn G hmax => ?_⟩
        obtain ⟨T, hTcard, hThit⟩ := hN n hn G hmax
        exact ⟨T, le_trans (Nat.mul_le_mul_right T.card hmle) hTcard, hThit⟩
      · obtain ⟨N, hN⟩ := hge3 k m (by omega) (by omega)
        refine ⟨N, fun n hn G hmax => ?_⟩
        obtain ⟨T, hTcard, hThit⟩ := hN n hn G hmax
        exact ⟨T, le_trans (Nat.mul_le_mul_right T.card hmle) hTcard, hThit⟩

end OMA.R_Erdos611_erdos_611_parts_i_R1_H2_R1
