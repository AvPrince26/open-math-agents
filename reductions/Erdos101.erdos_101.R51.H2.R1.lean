import OMAReductions.R_Erdos101_erdos_101_R51

/-!
Use the shadow graph of the four-point lines. Each line supplies a K₄,
and its edges belong to no other such block. Triangle removal therefore
turns a cubic triangle estimate into a quadratic line estimate.
-/

namespace OMA.R_Erdos101_erdos_101_R51_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Graph triangle removal, with the deleted edges recorded as ordered pairs.
Both orientations can be included by halving the error parameter. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ (S : Finset ℝ²) (E : ℝ² → ℝ² → Prop),
      N ≤ S.card → (∀ x y, E x y → E y x) → (∀ x, ¬ E x x) →
      (((S ×ˢ (S ×ˢ S)).filter fun t =>
        E t.1 t.2.1 ∧ E t.2.1 t.2.2 ∧ E t.2.2 t.1).card : ℝ) ≤ δ * (S.card : ℝ) ^ 3 →
      ∃ D : Finset (ℝ² × ℝ²), (D.card : ℝ) ≤ ε * (S.card : ℝ) ^ 2 ∧
        ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, E x y → E y z → E z x →
          (x,y) ∈ D ∨ (y,z) ∈ D ∨ (z,x) ∈ D

/-- Among ordered triples, those with all three pairs on four-point
lines have vanishing density. This count includes collinear triples. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ rich : ℝ² → ℝ² → Prop, (∀ x y, rich x y ↔
      x ≠ y ∧ ∃ L ∈ linesWithPointsFor 4 (S : Set ℝ²), x ∈ L ∧ y ∈ L) →
    (((S ×ˢ (S ×ˢ S)).filter fun t =>
      rich t.1 t.2.1 ∧ rich t.2.1 t.2.2 ∧ rich t.2.2 t.1).card : ℝ) ≤ δ * (S.card : ℝ) ^ 3

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R51.H2 := by
  intro remove sparse ε hε _
  obtain ⟨δ, hδ, n, hr⟩ := remove ε hε
  obtain ⟨m, hs⟩ := sparse δ hδ
  refine ⟨max n m, ?_⟩
  intro S B hsize hfive hB _ hdense _
  obtain ⟨hn, hm⟩ := max_le_iff.mp hsize
  let rich : ℝ² → ℝ² → Prop := fun x y =>
      x ≠ y ∧ ∃ L ∈ linesWithPointsFor 4 (S : Set ℝ²), x ∈ L ∧ y ∈ L
  have symm : ∀ x y, rich x y → rich y x := by
    rintro x y ⟨hne, L, hL, hx, hy⟩
    exact ⟨hne.symm, L, hL, hy, hx⟩
  obtain ⟨D, hD, hit⟩ := hr S (rich) hn symm
    (fun _ h => h.1 rfl) (hs S hm hfive rich (fun _ _ => Iff.rfl))
  let joinPair : ℝ² × ℝ² → AffineSubspace ℝ ℝ² := fun p => line[ℝ, p.1, p.2]
  have cover : B ⊆ D.image joinPair := by
    intro L hL
    have hl := (hB L).mp hL
    have hc := OMA.R_Erdos101_erdos_101_R51.four_points hl
    obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ :=
      Finset.two_lt_card.mp (show 2 < (S.filter fun p => p ∈ L).card by omega)
    obtain ⟨xs, xl⟩ := Finset.mem_filter.mp hx
    obtain ⟨ys, yl⟩ := Finset.mem_filter.mp hy
    obtain ⟨zs, zl⟩ := Finset.mem_filter.mp hz
    have usePair : ∀ a b : ℝ², a ∈ L → b ∈ L → a ≠ b → (a,b) ∈ D →
        L ∈ D.image joinPair := by
      intro a b ha hb hab hd
      exact Finset.mem_image.mpr ⟨(a,b), hd,
        OMA.R_Erdos101_erdos_101_R51.line_through hl ha hb hab⟩
    rcases hit x xs y ys z zs ⟨hxy, L, hl, xl, yl⟩ ⟨hyz, L, hl, yl, zl⟩
        ⟨hxz.symm, L, hl, zl, xl⟩ with h | h | h
    · exact usePair x y xl yl hxy h
    · exact usePair y z yl zl hyz h
    · exact usePair z x zl xl hxz.symm h
  have hle : B.card ≤ D.card := (Finset.card_le_card cover).trans Finset.card_image_le
  exact (not_lt_of_ge hD) (hdense.trans_le (by exact_mod_cast hle))

end OMA.R_Erdos101_erdos_101_R51_H2_R1
