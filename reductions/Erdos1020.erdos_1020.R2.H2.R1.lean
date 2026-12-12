import OMAReductions.R_Erdos1020_erdos_1020_R2

namespace OMA.R_Erdos1020_erdos_1020_R2_H2_R1

open Finset FinsetFamily UV
open OMA.R_Erdos1020_erdos_1020_R2.Shifting

/- Fix a forbidden edge E off the centres. Randomly partition the remaining
noncentres into labelled petals of size r-1 and leftovers. Each missing edge
with exactly one centre has probability at most the reciprocal of the
displayed binomial of occurring. A union bound gives the desired packing. -/
def H1 : Prop :=
  ∀ (n r s : ℕ) (T E : Finset (Fin n)) (B : Finset (Finset (Fin n))),
    0 < r → r * (s + 1) ≤ n → T.card = s → E.card = r → E ⊆ Tᶜ →
    B.card < (n - s - r).choose (r - 1) →
    ∃ M ⊆ ((univ : Finset (Fin n)).powersetCard r \ (Tᶜ).powersetCard r) \ B, M.card = s ∧ (M : Set (Finset (Fin n))).Pairwise Disjoint ∧
      ∀ A ∈ M, Disjoint E A

/-- The remaining shifted families have many edges avoiding every set of
k-1 centres. It suffices to charge the edges avoiding the initial segment
to missing edges meeting it. -/
def H2 : Prop :=
  ∀ (r k n : ℕ), 3 ≤ r → 3 ≤ k → r * k < n → n ≤ r * k + (k - 1) / 2 →
    (r * k - 1).choose r ≤ n.choose r - (n - k + 1).choose r →
    (n - 1).choose r - (n - 1 - k + 1).choose r < (r * k - 1).choose r →
    ∀ G : Finset (Finset (Fin n)), (∀ A ∈ G, A.card = r) →
      (∀ i j : Fin n, i < j → 𝓒 {i} {j} G = G) →
      (∀ T : Finset (Fin n), T.card = k - 1 →
        (n - (k - 1) - r).choose (r - 1) < (G \ ((univ : Finset (Fin n)).powersetCard r \ (Tᶜ).powersetCard r)).card) →
      ¬ G.HasHypergraphMatching k →
      let I := univ.filter (fun i : Fin n => i.val < k - 1)
      (G \ ((univ : Finset (Fin n)).powersetCard r \ (Iᶜ).powersetCard r)).card ≤ (((univ : Finset (Fin n)).powersetCard r \ (Iᶜ).powersetCard r) \ G).card

lemma compare {n r k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (G : Finset (Finset (Fin n))) (T : Finset (Fin n)) (ht : T.card = k - 1)
    (h : (G \ ((univ : Finset (Fin n)).powersetCard r \ (Tᶜ).powersetCard r)).card ≤ (((univ : Finset (Fin n)).powersetCard r \ (Tᶜ).powersetCard r) \ G).card) :
    G.card ≤ n.choose r - (n - k + 1).choose r := by
  have hs : (((univ : Finset (Fin n)).powersetCard r \ (Tᶜ).powersetCard r)).card = n.choose r - (n - k + 1).choose r := by
    rw [card_sdiff_of_subset (powersetCard_mono (subset_univ _)), card_powersetCard,
      card_powersetCard, card_univ, Fintype.card_fin, card_compl, Fintype.card_fin, ht,
      show n - (k - 1) = n - k + 1 by omega]
  have a := card_sdiff_add_card_inter G (((univ : Finset (Fin n)).powersetCard r \ (Tᶜ).powersetCard r))
  have b := card_sdiff_add_card_inter (((univ : Finset (Fin n)).powersetCard r \ (Tᶜ).powersetCard r)) G
  rw [inter_comm] at b
  omega

theorem main : H1 → H2 → OMA.R_Erdos1020_erdos_1020_R2.H2 := by
  intro pack far r k n hr hk hn hu hd hp
  apply f_le_forall
  intro F hF hM
  obtain ⟨G, hc, hg, hm, shift⟩ := exists_shifted r k F
    (fun _ ha => (mem_powersetCard.mp (hF ha)).2) hM
  rw [← hc]
  have hkn : k ≤ n := by
    have := Nat.mul_le_mul_right k hr
    omega
  by_cases hfar : ∀ T : Finset (Fin n), T.card = k - 1 →
      (n - (k - 1) - r).choose (r - 1) < (G \ ((univ : Finset (Fin n)).powersetCard r \ (Tᶜ).powersetCard r)).card
  · exact compare (by omega) hkn G _ (card_lt (k - 1) (by omega))
      (far r k n hr hk hn hu hd hp G hg shift hfar hm)
  push Not at hfar
  obtain ⟨T, ht, hsmall⟩ := hfar
  apply compare (by omega) hkn G T ht
  by_contra! hbad
  obtain ⟨E, he⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hbad)
  obtain ⟨heg, hes⟩ := mem_sdiff.mp he
  have her := hg E heg
  have het : E ⊆ Tᶜ := by
    by_contra h
    exact hes (mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, her⟩,
      fun h' => h (mem_powersetCard.mp h').1⟩)
  have ek : k - 1 + 1 = k := by omega
  obtain ⟨M, hsub, hsize, hpair, hdis⟩ :=
    pack n r (k - 1) T E (((univ : Finset (Fin n)).powersetCard r \ (Tᶜ).powersetCard r) \ G) (by omega) (by rw [ek]; omega)
      ht her het (lt_of_lt_of_le hbad hsmall)
  have hem : E ∉ M := fun h => hes (mem_sdiff.mp (hsub h)).1
  apply hm
  refine ⟨insert E M, ?_, by rw [card_insert_of_notMem hem, hsize, ek], ?_⟩
  · intro A ha
    rcases mem_insert.mp ha with rfl | ha
    · exact heg
    obtain ⟨hs, hb⟩ := mem_sdiff.mp (hsub ha)
    exact Classical.byContradiction fun h => hb (mem_sdiff.mpr ⟨hs, h⟩)
  · intro A ha B hb hne
    rcases mem_insert.mp ha with rfl | haM <;> rcases mem_insert.mp hb with rfl | hbM
    · exact False.elim (hne rfl)
    · exact hdis _ hbM
    · exact (hdis _ haM).symm
    · exact hpair haM hbM hne

end OMA.R_Erdos1020_erdos_1020_R2_H2_R1
