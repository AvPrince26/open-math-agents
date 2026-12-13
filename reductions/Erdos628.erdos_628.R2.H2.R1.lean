import OMAReductions.R_Erdos628_erdos_628_R2

namespace OMA.R_Erdos628_erdos_628_R2_H2_R1

open OMA.R_Erdos628_erdos_628_R2 (color_minimum join_facts)

/-- A colour class missing the common neighbourhood can be absorbed into Q
by assigning each member the colour of a non-neighbour in Q. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (W Q : Finset V),
    Q ⊆ W → ∀ c : V → ℕ,
    (∀ p ∈ W \ Q, ∀ q ∈ W \ Q, G.Adj p q → c p ≠ c q) →
    Q.card + ((W \ Q).image c).card ≤ (G.induce (W : Set V)).chromaticNumber.toNat →
    ∀ i ∈ (W \ Q).image c, ∃ x ∈ W \ Q, c x = i ∧ ∀ q ∈ Q, G.Adj x q

/-- Structural core. Simultaneous rigidity forces a full chromatic clique. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (W : Finset V),
    let χ := fun S : Finset V => (G.induce (S : Set V)).chromaticNumber.toNat
    (∀ v ∈ W, χ (W.erase v) < χ W) →
    (∀ B ⊆ W, B.Nonempty → (W \ B).Nonempty →
      ¬ (∀ p ∈ W \ B, ∀ q ∈ B, G.Adj p q)) →
    2 * χ W ≤ W.card + 1 →
    let rigid := fun a b : ℕ =>
      (∀ A ⊆ W, χ A < a → (∀ x ∈ W \ A, a ≤ χ (insert x A)) →
        χ (W \ A) = b ∧ ∀ x ∈ W \ A, χ ((W \ A).erase x) < b) ∧
      (∀ Q ⊆ W, G.IsClique (Q : Set V) → Q.card = a →
        ∃ T ⊆ W \ Q, b - 1 ≤ T.card ∧ ∀ x ∈ T, ∀ q ∈ Q, G.Adj x q)
    ∀ a b : ℕ, 2 ≤ a → a ≤ b → a + b = χ W + 1 →
      rigid a b → rigid b a →
      ∃ Q ⊆ W, G.IsClique (Q : Set V) ∧ χ W ≤ Q.card

theorem main : H1 → H2 → OMA.R_Erdos628_erdos_628_R2.H2 := by
  intro absorb core V _ _ G W χ crit prime large gap a b ha hb hab
  classical
  obtain ⟨mono, add, _, _⟩ := join_facts G χ (color_minimum G)
  by_contra fail
  let rigid := fun a b : ℕ =>
    (∀ A ⊆ W, χ A < a → (∀ x ∈ W \ A, a ≤ χ (insert x A)) →
      χ (W \ A) = b ∧ ∀ x ∈ W \ A, χ ((W \ A).erase x) < b) ∧
    (∀ Q ⊆ W, G.IsClique (Q : Set V) → Q.card = a →
      ∃ T ⊆ W \ Q, b - 1 ≤ T.card ∧ ∀ x ∈ T, ∀ q ∈ Q, G.Adj x q)
  have build (i j : ℕ) (hj : 2 ≤ j) (sum : i + j = χ W + 1)
      (no : ∀ S ⊆ W, i ≤ χ S → χ (W \ S) < j) : rigid i j := by
    have bound (A : Finset V) (sub : A ⊆ W) : χ W ≤ χ (W \ A) + χ A := by
      simpa only [Finset.sdiff_union_of_subset sub] using add (W \ A) A
    constructor
    · intro A sub low maximal
      have lower := bound A sub
      have erase (x : V) (hx : x ∈ W \ A) : χ ((W \ A).erase x) < j := by
        have eq : (W \ A).erase x = W \ insert x A := by
          ext y
          simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert]
          tauto
        rw [eq]
        exact no _ (Finset.insert_subset (Finset.mem_sdiff.mp hx).1 sub) (maximal x hx)
      refine ⟨?_, erase⟩
      by_cases ne : (W \ A).Nonempty
      · obtain ⟨x, hx⟩ := ne
        have h := erase x hx
        have one : χ {x} ≤ 1 := by
          have t : χ {x} ≤ (({x} : Finset V).image (fun _ => 0)).card :=
            (color_minimum G {x}).2 ⟨fun _ => 0, by simp, rfl⟩
          simpa using t
        have u := add ((W \ A).erase x) {x}
        rw [Finset.union_comm, Finset.singleton_union, Finset.insert_erase hx] at u
        omega
      · have eq := Finset.not_nonempty_iff_eq_empty.mp ne
        have z : χ (W \ A) ≤ ((W \ A).image (fun _ => 0)).card :=
          (color_minimum G _).2 ⟨fun _ => 0, by simp [eq], rfl⟩
        simp [eq] at z
        rw [eq] at lower ⊢
        omega
    · intro Q sub cl size
      obtain ⟨d, hd, ed⟩ := (color_minimum G Q).1
      have inj : Set.InjOn d (Q : Set V) := by
        intro x hx y hy e
        by_contra h
        exact hd x hx y hy (cl hx hy h) e
      have cq : χ Q = i := ed.symm.trans ((Finset.card_image_of_injOn inj).trans size)
      have upper := no Q sub cq.ge
      have lower := bound Q sub
      obtain ⟨c, hc, ec⟩ := (color_minimum G (W \ Q)).1
      change ((W \ Q).image c).card = χ (W \ Q) at ec
      have hit := absorb V G W Q sub c hc (by change _ ≤ χ W; omega)
      let T := (W \ Q).filter (fun x => ∀ q ∈ Q, G.Adj x q)
      have cover : (W \ Q).image c ⊆ T.image c := by
        intro n hn
        obtain ⟨x, hx, e, adj⟩ := hit n hn
        exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, adj⟩, e⟩
      refine ⟨T, Finset.filter_subset _ _, ?_, fun x hx => (Finset.mem_filter.mp hx).2⟩
      have t : ((W \ Q).image c).card ≤ T.card :=
        (Finset.card_le_card cover).trans Finset.card_image_le
      omega
  have ab := build a b hb hab (fun S sub h => lt_of_not_ge fun k => fail ⟨S, sub, h, k⟩)
  have ba := build b a ha (by omega) (by
    intro S sub h
    apply lt_of_not_ge
    intro k
    exact fail ⟨W \ S, Finset.sdiff_subset, k, h.trans (mono (by
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨sub hx, fun m => (Finset.mem_sdiff.mp m).2 hx⟩))⟩)
  have f := core V G W crit prime large
  rcases le_total a b with le | le
  · obtain ⟨Q, sub, cl, h⟩ := f a b ha le hab ab ba
    exact (gap Q sub cl).not_ge h
  · obtain ⟨Q, sub, cl, h⟩ := f b a hb le ((Nat.add_comm b a).trans hab) ba ab
    exact (gap Q sub cl).not_ge h

end OMA.R_Erdos628_erdos_628_R2_H2_R1
