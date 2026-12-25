import OMAStatements.S_mo_275675

-- Reduction mo-275675.R1 of How many components are there in the space of "generic" planar N-gons? (Mnev's revenge)
-- Credit: @SirMacke
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of `mo-275675`

The target has five conjuncts. This file proves the topological bookkeeping and the case `n = 3`,
and leaves four genuinely separate questions:

* `H1`: each realization space of an orientation pattern has finitely many connected components
  (a semialgebraic finiteness statement).
* `H2`: the isotopy property for at most nine points (unchanged second conjunct).
* `H3`: the purely combinatorial order-type counts: the number of realizable labeled orientation
  patterns for `n = 4, …, 9`, and the one-point extension lower bound (fourth conjunct).
* `H4`: the asymptotic `log c(n) = 4 n log n + O(n)` (fifth conjunct).

Proved here: the realization spaces are clopen in the configuration space (the orientation pattern
is locally constant), so with `H1` the first conjunct follows from
`ConnectedComponents.equivOfIsClopen`. With `H2` every nonempty realization space contributes
exactly one component, so `componentCount n = labeledTypeCount n` for `n ≤ 9`, and the stated
component counts reduce to `H3`. For `n = 3` both orientation patterns are realizable, giving
`componentCount 3 = 2` outright.
-/

namespace OMA.R_mo_275675_R1

open OMA.S_mo_275675
open Topology Function

/-- Every realization space has finitely many connected components. -/
def H1 : Prop :=
  ∀ (n : ℕ) (s : OrientationPattern n), Finite (ConnectedComponents (realization s))

/-- Isotopy property up to nine points. -/
def H2 : Prop :=
  ∀ (n : ℕ) (s : OrientationPattern n), n ≤ 9 →
    (realization s).Nonempty → IsPathConnected (realization s)

/-- Counts of realizable labeled orientation patterns, and the one-point extension bound. -/
def H3 : Prop :=
  (labeledTypeCount 4 = 14 ∧ labeledTypeCount 5 = 264 ∧ labeledTypeCount 6 = 11904 ∧
    labeledTypeCount 7 = 1198560 ∧ labeledTypeCount 8 = 257847120 ∧
    labeledTypeCount 9 = 114950747520) ∧
  (∀ n : ℕ, 2 ≤ n →
    (1 + n.choose 2 + n * (n - 2) + 3 * n.choose 4) * labeledTypeCount n ≤
      labeledTypeCount (n + 1))

/-- Growth of the number of components. -/
def H4 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
    |Real.log (componentCount n : ℝ) - 4 * (n : ℝ) * Real.log n| ≤ C * n


theorem continuous_orientationPattern (n : ℕ) :
    Continuous (fun p : Configuration n => orientationPattern p.1) := by
  apply continuous_pi
  intro t
  have hc : Continuous (fun p : Configuration n =>
      areaDet (p.1 t.val.1) (p.1 t.val.2.1) (p.1 t.val.2.2)) := by
    have hp : ∀ i, Continuous (fun p : Configuration n => p.1 i) := fun i =>
      (continuous_apply i).comp continuous_subtype_val
    unfold areaDet
    exact (((hp _).fst.sub (hp _).fst).mul ((hp _).snd.sub (hp _).snd)).sub
      (((hp _).snd.sub (hp _).snd).mul ((hp _).fst.sub (hp _).fst))
  rw [continuous_discrete_rng]
  intro b
  cases b
  · have : (fun p : Configuration n => orientationPattern p.1 t) ⁻¹' {false} =
        (fun p : Configuration n => areaDet (p.1 t.val.1) (p.1 t.val.2.1) (p.1 t.val.2.2)) ⁻¹'
          Set.Iio 0 := by
      ext p
      simp only [Set.mem_preimage, Set.mem_singleton_iff, orientationPattern,
        decide_eq_false_iff_not, not_lt, Set.mem_Iio]
      exact ⟨fun h => lt_of_le_of_ne h (p.2 t), le_of_lt⟩
    rw [this]; exact isOpen_Iio.preimage hc
  · have : (fun p : Configuration n => orientationPattern p.1 t) ⁻¹' {true} =
        (fun p : Configuration n => areaDet (p.1 t.val.1) (p.1 t.val.2.1) (p.1 t.val.2.2)) ⁻¹'
          Set.Ioi 0 := by
      ext p
      simp only [Set.mem_preimage, Set.mem_singleton_iff, orientationPattern,
        decide_eq_true_eq, Set.mem_Ioi]
    rw [this]; exact isOpen_Ioi.preimage hc

theorem piece_equiv (n : ℕ) (s : OrientationPattern n) :
    Nonempty (ConnectedComponents {p : Configuration n | orientationPattern p.1 = s} ≃
      ConnectedComponents (realization s)) := by
  have h1 : Continuous (fun x : {p : Configuration n | orientationPattern p.1 = s} =>
      (⟨x.1.1, x.1.2, x.2⟩ : realization s)) :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have h2 : Continuous (fun y : realization s =>
      (⟨⟨y.1, y.2.1⟩, y.2.2⟩ : {p : Configuration n | orientationPattern p.1 = s})) :=
    (continuous_subtype_val.subtype_mk _).subtype_mk _
  refine ⟨⟨h1.connectedComponentsMap, h2.connectedComponentsMap, ?_, ?_⟩⟩
  · intro x
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe x
    rw [h1.connectedComponentsMap_mk, h2.connectedComponentsMap_mk]
  · intro y
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe y
    rw [h2.connectedComponentsMap_mk, h1.connectedComponentsMap_mk]

theorem conj1 (hfin : ∀ (n : ℕ) (s : OrientationPattern n),
      Finite (ConnectedComponents (realization s))) (n : ℕ) :
    Finite (ConnectedComponents (Configuration n)) ∧
      componentCount n =
        ∑ s : OrientationPattern n, Nat.card (ConnectedComponents (realization s)) := by
  have hf := continuous_orientationPattern n
  have hcl : ∀ s : OrientationPattern n,
      IsClopen {p : Configuration n | orientationPattern p.1 = s} :=
    fun s => (isClopen_discrete {s}).preimage hf
  have hdisj : Pairwise (Disjoint on
      fun s : OrientationPattern n => {p : Configuration n | orientationPattern p.1 = s}) := by
    intro s s' hne
    exact Set.disjoint_left.mpr fun p h1 h2 => hne (h1.symm.trans h2)
  have hun : ⋃ s : OrientationPattern n,
      {p : Configuration n | orientationPattern p.1 = s} = Set.univ :=
    Set.eq_univ_of_forall fun p => Set.mem_iUnion.mpr ⟨_, rfl⟩
  let e := ConnectedComponents.equivOfIsClopen hcl hdisj hun
  have hpe : ∀ s, Nonempty (ConnectedComponents {p : Configuration n | orientationPattern p.1 = s} ≃
      ConnectedComponents (realization s)) := piece_equiv n
  have : ∀ s, Finite (ConnectedComponents
      {p : Configuration n | orientationPattern p.1 = s}) := fun s =>
    haveI := hfin n s; Finite.of_equiv _ (hpe s).some.symm
  refine ⟨Finite.of_equiv _ e.symm, ?_⟩
  unfold componentCount
  rw [Nat.card_congr e, Nat.card_sigma]
  exact Finset.sum_congr rfl fun s _ => Nat.card_congr (hpe s).some

open Classical in
theorem card_cc_realization {n : ℕ} (s : OrientationPattern n)
    (hpc : (realization s).Nonempty → IsPathConnected (realization s)) :
    Nat.card (ConnectedComponents (realization s)) =
      if (realization s).Nonempty then 1 else 0 := by
  by_cases h : (realization s).Nonempty
  · rw [if_pos h]
    have : ConnectedSpace (realization s) :=
      isConnected_iff_connectedSpace.mp (hpc h).isConnected
    have : Nonempty (realization s) := h.to_subtype
    exact Nat.card_unique
  · rw [if_neg h]
    have : IsEmpty (ConnectedComponents (realization s)) := ⟨fun x => by
      obtain ⟨y, _⟩ := ConnectedComponents.surjective_coe x
      exact h ⟨y.1, y.2⟩⟩
    exact Nat.card_of_isEmpty

theorem count_eq_labeled
    (hfin : ∀ (n : ℕ) (s : OrientationPattern n),
      Finite (ConnectedComponents (realization s)))
    (hiso : ∀ (n : ℕ) (s : OrientationPattern n), n ≤ 9 →
      (realization s).Nonempty → IsPathConnected (realization s))
    (n : ℕ) (hn : n ≤ 9) : componentCount n = labeledTypeCount n := by
  classical
  rw [(conj1 hfin n).2]
  simp_rw [card_cc_realization _ (hiso n _ hn)]
  rw [Finset.sum_boole, labeledTypeCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

theorem labeledTypeCount_three : labeledTypeCount 3 = 2 := by
  let t0 : IncreasingTriple 3 := ⟨(0, 1, 2), by decide⟩
  have ht : ∀ t : IncreasingTriple 3, t = t0 := by decide
  have hall : ∀ s : OrientationPattern 3, (realization s).Nonempty := by
    intro s
    cases hs : s t0
    · refine ⟨![(0, 0), (0, 1), (1, 0)], ?_, ?_⟩
      · intro t; rw [ht t]; simp [t0, areaDet]
      · funext t; rw [ht t, hs]; simp [t0, orientationPattern, areaDet]
    · refine ⟨![(0, 0), (1, 0), (0, 1)], ?_, ?_⟩
      · intro t; rw [ht t]; simp [t0, areaDet]
      · funext t; rw [ht t, hs]; simp [t0, orientationPattern, areaDet]
  unfold labeledTypeCount
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv hall), Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_bool]
  have : Fintype.card (IncreasingTriple 3) = 1 := by
    rw [Fintype.card_eq_one_iff]; exact ⟨t0, ht⟩
  rw [this]; rfl

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_275675.main := by
  intro h1 h2 h3 h4
  obtain ⟨⟨c4, c5, c6, c7, c8, c9⟩, hext⟩ := h3
  have hc := count_eq_labeled h1 h2
  refine ⟨conj1 h1, h2, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hext, h4⟩
  · rw [hc 3 (by norm_num), labeledTypeCount_three]
  · rw [hc 4 (by norm_num), c4]
  · rw [hc 5 (by norm_num), c5]
  · rw [hc 6 (by norm_num), c6]
  · rw [hc 7 (by norm_num), c7]
  · rw [hc 8 (by norm_num), c8]
  · rw [hc 9 (by norm_num), c9]

end OMA.R_mo_275675_R1
