import OMAReductions.R_Erdos101_erdos_101_R43

namespace OMA.R_Erdos101_erdos_101_R43_H2_R1

open EuclideanGeometry
open scoped Classical Finset

/-- Colour each vertex independently. Each prescribed ordered edge survives
with probability 1/256, even when different edges overlap. -/
def H1 : Prop :=
  ∀ (V E : Type) [DecidableEq V] (B : Finset E) (a b c d : E → V),
    (∀ e ∈ B, ({a e, b e, c e, d e} : Finset V).card = 4) →
    ∃ (f : V → Fin 4) (C : Finset E), C ⊆ B ∧ B.card ≤ 256 * C.card ∧
      ∀ e ∈ C, f (a e) = 0 ∧ f (b e) = 1 ∧ f (c e) = 2 ∧ f (d e) = 3

/-- Local obstruction. No nonempty support can sustain linear minimum
degree in an ordered four-colour family. The scale is the ambient size. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ (S : Finset ℝ²), N ≤ S.card →
    NonCollinearFor 5 (S : Set ℝ²) →
    ∀ (f : ℝ² → Fin 4) (T : Finset ℝ²) (C : Finset (AffineSubspace ℝ ℝ²)),
      T ⊆ S → T.Nonempty →
      (∀ L ∈ C, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ (∃ (a b c d : ℝ²) (u v : ℝ),
    S.filter (fun p => p ∈ L) = {a,b,c,d} ∧
    f a = 0 ∧ f b = 1 ∧ f c = 2 ∧ f d = 3 ∧
    0 < u ∧ u < v ∧ v < 1 ∧ AffineMap.lineMap a d u = b ∧ AffineMap.lineMap a d v = c) ∧
        S.filter (fun p => p ∈ L) ⊆ T) →
      ∃ p ∈ T, ((C.filter (fun L => p ∈ L)).card : ℝ) ≤ δ * S.card

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R43.H2 := by
  intro colour localBound ε he _
  obtain ⟨N, hN⟩ := localBound (ε / 256) (by positivity)
  refine ⟨N, ?_⟩
  intro S B a b c d u v large cap mem _ dense data
  have four : ∀ L ∈ B, ({a L,b L,c L,d L} : Finset ℝ²).card = 4 := by
    intro L h
    rw [← (data L h).1]
    exact OMA.R_Erdos101_erdos_101_R43.four_points ((mem L).mp h)
  obtain ⟨f, C, sub, size, good⟩ := colour _ _ B a b c d four
  have ord : ∀ L ∈ C, (∃ (a b c d : ℝ²) (u v : ℝ),
    S.filter (fun p => p ∈ L) = {a,b,c,d} ∧
    f a = 0 ∧ f b = 1 ∧ f c = 2 ∧ f d = 3 ∧
    0 < u ∧ u < v ∧ v < 1 ∧ AffineMap.lineMap a d u = b ∧ AffineMap.lineMap a d v = c) := by
    intro L h
    obtain ⟨ha,hb,hc,hd⟩ := good L h
    obtain ⟨eq,hu,huv,hv,hb',hc',_⟩ := data L (sub h)
    exact ⟨a L,b L,c L,d L,u L,v L,eq,ha,hb,hc,hd,hu,huv,hv,hb',hc'⟩
  have peel : ∀ T : Finset ℝ², T ⊆ S → ∀ D : Finset (AffineSubspace ℝ ℝ²),
      D ⊆ C → (∀ L ∈ D, S.filter (fun p => p ∈ L) ⊆ T) →
      (D.card : ℝ) ≤ ε / 256 * S.card * T.card := by
    intro T
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      intro ts D dc covered
      by_cases ht : T.Nonempty
      · obtain ⟨p,hp,low⟩ := hN S large cap f T D ts ht
          (fun L h => ⟨(mem L).mp (sub (dc h)), ord L (dc h), covered L h⟩)
        have rest := ih (T.erase p) (Finset.erase_ssubset hp)
          ((Finset.erase_subset _ _).trans ts) (D.filter (fun L => p ∉ L))
          ((Finset.filter_subset _ _).trans dc) (by
            intro L h x hx
            obtain ⟨hl,hn⟩ := Finset.mem_filter.mp h
            exact Finset.mem_erase.mpr ⟨fun e => hn (e ▸ (Finset.mem_filter.mp hx).2),
              covered L hl hx⟩)
        have splitD : ((D.filter (fun L => p ∈ L)).card : ℝ) +
            (D.filter (fun L => p ∉ L)).card = D.card := by
          exact_mod_cast Finset.card_filter_add_card_filter_not (s := D) (fun L => p ∈ L)
        have splitT : ((T.erase p).card : ℝ) + 1 = T.card := by
          exact_mod_cast Finset.card_erase_add_one hp
        rw [← splitD, ← splitT, mul_add, mul_one, add_comm]
        exact add_le_add rest low
      · have empty : D = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro L h
          have eq := (data L (sub (dc h))).1
          exact ht ⟨a L, covered L h (by rw [eq]; exact Finset.mem_insert_self _ _)⟩
        rw [empty, Finset.card_empty, Nat.cast_zero]
        positivity
  have bound := peel S (Finset.Subset.refl S) C (Finset.Subset.refl C)
    (fun _ _ => Finset.filter_subset _ _)
  have scale : (B.card : ℝ) ≤ 256 * C.card := by exact_mod_cast size
  nlinarith

end OMA.R_Erdos101_erdos_101_R43_H2_R1
