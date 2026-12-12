import OMAReductions.R_Erdos101_erdos_101_R54

namespace OMA.R_Erdos101_erdos_101_R54_H2_R1

open EuclideanGeometry
open scoped Classical
open OMA.R_Erdos101_erdos_101_R54 (pair_bound)

/-- A four-point line survives deletion of an external point. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (p : ℝ²) (L : AffineSubspace ℝ ℝ²),
    L ∈ linesWithPointsFor 4 (S : Set ℝ²) → p ∉ L →
    L ∈ linesWithPointsFor 4 (↑(S.erase p) : Set ℝ²)

theorem deletion : H1 := by
  intro S p L h hp
  have he : (L : Set ℝ²) ∩ ↑(S.erase p) = (L : Set ℝ²) ∩ ↑S := by
    ext x
    simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_erase]
    exact ⟨fun a => ⟨a.1, a.2.2⟩, fun a =>
      ⟨a.1, fun e => hp (e ▸ a.1), a.2⟩⟩
  refine ⟨?_, by rw [he]; exact h.2⟩
  obtain ⟨a, ha, b, hb, hab, rfl⟩ := h.1
  have ha' : a ≠ p := by
    rintro rfl
    exact hp (left_mem_affineSpan_pair ℝ a b)
  have hb' : b ≠ p := by
    rintro rfl
    exact hp (right_mem_affineSpan_pair ℝ a b)
  exact ⟨a, Finset.mem_erase.mpr ⟨ha', ha⟩, b, Finset.mem_erase.mpr ⟨hb', hb⟩, hab, rfl⟩

/-- Local problem. Every large five-free configuration has a point of
sublinear four-line degree, even when counting the full family. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ S : Finset ℝ², M < S.card →
    NonCollinearFor 5 (S : Set ℝ²) →
    ∃ p ∈ S, (({L ∈ linesWithPointsFor 4 (S : Set ℝ²) | p ∈ L}).ncard : ℝ)
      ≤ δ * (S.card : ℝ)

/-- Peel a low-degree vertex at each step. An additive constant pays for
the entire configuration remaining below the threshold. -/
lemma peel (hd : H1) (δ : ℝ) (hdp : 0 < δ) (M : ℕ)
    (low : ∀ S : Finset ℝ², M < S.card → NonCollinearFor 5 (S : Set ℝ²) →
      ∃ p ∈ S, (({L ∈ linesWithPointsFor 4 (S : Set ℝ²) | p ∈ L}).ncard : ℝ)
        ≤ δ * (S.card : ℝ))
    (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²))
    (hc : NonCollinearFor 5 (S : Set ℝ²))
    (hb : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (B.card : ℝ) ≤ δ * (S.card : ℝ)^2 + (M : ℝ)^2 := by
  induction S using Finset.strongInductionOn generalizing B with
  | _ S ih =>
    by_cases hs : M < S.card
    · obtain ⟨p, hp, hdeg⟩ := low S hs hc
      have hi := ih (S.erase p) (Finset.erase_ssubset hp) (B.filter fun L => p ∉ L)
        (hc.subset (by exact_mod_cast Finset.erase_subset p S))
        (fun L hL => hd S p L (hb L (Finset.mem_filter.mp hL).1) (Finset.mem_filter.mp hL).2)
      have hsub : (↑(B.filter fun L => p ∈ L) : Set (AffineSubspace ℝ ℝ²)) ⊆
          {L ∈ linesWithPointsFor 4 (S : Set ℝ²) | p ∈ L} := by
        intro L hL
        obtain ⟨hL, h⟩ := Finset.mem_filter.mp hL
        exact ⟨hb L hL, h⟩
      have hle := Set.ncard_le_ncard hsub
        ((OMA.R_Erdos101_erdos_101_R54.four_lines_finite S).subset (Set.sep_subset _ _))
      rw [Set.ncard_coe_finset] at hle
      have hcount := Finset.card_filter_add_card_filter_not (s := B) (fun L => p ∈ L)
      have hn : 1 ≤ S.card := Finset.card_pos.mpr ⟨p, hp⟩
      rw [Finset.card_erase_of_mem hp, Nat.cast_sub hn, Nat.cast_one] at hi
      have hn' : (1 : ℝ) ≤ S.card := by exact_mod_cast hn
      have deg := le_trans (Nat.cast_le.mpr hle) hdeg
      rw [← hcount, Nat.cast_add]
      nlinarith [mul_nonneg hdp.le (sub_nonneg.mpr hn')]
    · have small : B.card ≤ M^2 := by
        have h := pair_bound hb
        have t := Nat.mul_le_mul (le_of_not_gt hs) (le_trans (Nat.sub_le S.card 1) (le_of_not_gt hs))
        rw [sq]
        omega
      exact le_add_of_nonneg_of_le (by positivity) (by exact_mod_cast small)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R54.H2 := by
  intro hd hl ε ep _
  obtain ⟨M, low⟩ := hl (ε / 2) (by positivity)
  obtain ⟨N, hn⟩ := exists_nat_gt ((M : ℝ)^2 / (ε / 2))
  refine ⟨N + 1, ?_⟩
  intro S B hs hc hb _ hlarge _
  have bound := peel hd _ (by positivity : 0 < ε / 2) M low S B hc
    (fun L h => (hb L).mp h)
  have ht : (N : ℝ) ≤ (S.card : ℝ)^2 := by
    exact_mod_cast (show N ≤ S.card ^ 2 by nlinarith)
  have hm := (div_lt_iff₀ (by positivity : 0 < ε / 2)).mp (hn.trans_le ht)
  nlinarith

end OMA.R_Erdos101_erdos_101_R54_H2_R1
