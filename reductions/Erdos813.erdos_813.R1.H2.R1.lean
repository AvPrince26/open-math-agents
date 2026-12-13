import OMAReductions.R_Erdos813_erdos_813_R1

namespace OMA.R_Erdos813_erdos_813_R1_H2_R1

-- The fixed exponent 3/8 leaves slack below 5/12.
def H1 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ G : SimpleGraph (Fin n),
    (∀ S : Finset (Fin n), S.card = 7 → ∃ u ∈ S, ∃ v ∈ S, ∃ w ∈ S,
      G.Adj u v ∧ G.Adj v w ∧ G.Adj u w) →
    ∃ C : Finset (Fin n), (∀ u ∈ C, ∀ v ∈ C, u ≠ v → G.Adj u v) ∧
      n ^ 3 ≤ C.card ^ 8

-- Delete one representative from each forbidden set, then enumerate survivors.
def H2 : Prop :=
  ∀ n : ℕ, ∀ B : Finset (Finset (Fin (2 * n))), B.card ≤ n →
    (∀ S ∈ B, S.Nonempty) →
    ∃ f : Fin n ↪ Fin (2 * n), ∀ A : Finset (Fin n), A.map f ∉ B

-- An alteration problem. Both types of obstruction share a single budget.
def H3 : Prop :=
  ∃ b K N : ℕ, 3 ≤ b ∧ 1 ≤ K ∧ ∀ n : ℕ, N ≤ n →
    ∃ G : SimpleGraph (Fin (2 * n)), ∃ B : Finset (Finset (Fin (2 * n))),
      B.card ≤ n ∧ (∀ S ∈ B, S.Nonempty) ∧
      ∀ S : Finset (Fin (2 * n)), S ∉ B →
        (S.card = 7 → ∃ u ∈ S, ∃ v ∈ S, ∃ w ∈ S,
          G.Adj u v ∧ G.Adj v w ∧ G.Adj u w) ∧
        ((∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) →
          S.card ^ (2 * b) ≤ K ^ (2 * b) * n ^ (b - 2))

theorem main : H1 → H2 → H3 → OMA.R_Erdos813_erdos_813_R1.H2 := by
  rintro ⟨N, lower⟩ avoid ⟨b, K, M, hb, hK, build⟩
  constructor
  · refine ⟨24, 1, N, by decide, by decide, ?_⟩
    intro n hn G hG
    obtain ⟨C, hc, h⟩ := lower n hn G hG
    refine ⟨C, hc, ?_⟩
    have hp := Nat.pow_le_pow_left h 9
    rw [← pow_mul, ← pow_mul] at hp
    rw [one_mul]
    exact hp
  · refine ⟨b, K, M, hb, hK, ?_⟩
    intro n hn
    obtain ⟨G, B, hB, hne, good⟩ := build n hn
    obtain ⟨f, hf⟩ := avoid n B hB hne
    refine ⟨G.comap f, ?_, ?_⟩
    · intro S hs
      obtain ⟨u, hu, v, hv, w, hw, ht⟩ :=
        (good _ (hf S)).1 (by rwa [Finset.card_map])
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hv
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hw
      exact ⟨x, hx, y, hy, z, hz, ht⟩
    · intro C hc
      rw [← Finset.card_map (s := C) f]
      apply (good _ (hf C)).2
      intro u hu v hv huv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hv
      exact hc x hx y hy (fun e => huv (congrArg f e))

end OMA.R_Erdos813_erdos_813_R1_H2_R1
