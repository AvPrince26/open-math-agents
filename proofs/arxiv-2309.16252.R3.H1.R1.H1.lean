import OMAReductions.R_arxiv_2309_16252_R3_H1_R1
import Mathlib

-- Credit: @AvPrince26
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/proofs/arxiv-2309.16252.R1.H1.R2.H1.lean (via LTS Wiki)

/-!
Credit: @csjune

The original proof uses induction on chief factors. This shorter proof replaces
that induction by minimization over all finite common covers.
A minimum-order common source is perfect and inherits the generator bound.
The existence claim is Proposition 7.6 of Pagano and Shusterman (arXiv 2609.30200).
The lifting and tuple conversion lemmas below are from the sibling proof by csjune.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d750674bcade66b901d92dacab99cb31e6da4c4/proofs/arxiv-2309.16252.R1.H1.R2.H1.lean#L16-L117 (via LTS Wiki)
open Function
open scoped Classical

namespace FiniteGeneratorLifting

private theorem exact_fibers {X P : Type*} [Fintype P] [PartialOrder P]
    (s t : Finset X) (mark : X → P)
    (h : ∀ a, (s.filter fun w => mark w ≤ a).card = (t.filter fun w => mark w ≤ a).card) :
    ∀ a, (s.filter fun w => mark w = a).card = (t.filter fun w => mark w = a).card := by
  intro a
  have wf : WellFounded (fun a b : P => a < b) := Finite.wellFounded_of_trans_of_irrefl _
  induction a using wf.induction with
  | h a ih =>
    let down := Finset.univ.filter fun j : P => j ≤ a
    have mem : a ∈ down := by simp [down]
    let c (r : Finset X) (j : P) := (r.filter fun w => mark w = j).card
    have total (r : Finset X) : (∑ j ∈ down, c r j) = (r.filter fun w => mark w ≤ a).card := by
      simpa [c, down] using Finset.sum_card_fiberwise_eq_card_filter r down mark
    have smaller : (∑ j ∈ down.erase a, c s j) = ∑ j ∈ down.erase a, c t j := by
      apply Finset.sum_congr rfl
      intro j hj
      obtain ⟨hne, hj'⟩ := Finset.mem_erase.mp hj
      exact ih j (lt_of_le_of_ne (Finset.mem_filter.mp hj').2 hne)
    have full := (total s).trans ((h a).trans (total t).symm)
    rw [← Finset.sum_erase_add down (c s) mem, ← Finset.sum_erase_add down (c t) mem, smaller] at full
    exact Nat.add_left_cancel full

private noncomputable def lifts {I G Q : Type*} [Fintype I] [Fintype G] [Group G] [Group Q]
    (f : G →* Q) (u : I → Q) : Finset (I → G) :=
  Finset.univ.filter fun w => ∀ i, f (w i) = u i

private def generated {I G : Type*} [Group G] (w : I → G) := Subgroup.closure (Set.range w)

private theorem contained_iff {I G Q : Type*} [Fintype I] [Fintype G] [Group G] [Group Q]
    (f : G →* Q) (u : I → Q) (S : Subgroup G) (w : I → G) :
    w ∈ (lifts f u).filter (fun z => generated z ≤ S) ↔
      (∀ i, f (w i) = u i) ∧ (∀ i, w i ∈ S) := by
  simp [lifts, generated, Subgroup.closure_le, Set.range_subset_iff]

private theorem contained_counts {I G Q : Type*} [Fintype I] [Fintype G] [Group G] [Group Q]
    (f : G →* Q) (u v : I → Q) (hu : generated u = ⊤) (hv : generated v = ⊤)
    (S : Subgroup G) :
    ((lifts f u).filter fun w => generated w ≤ S).card =
    ((lifts f v).filter fun w => generated w ≤ S).card := by
  by_cases full : S.map f = ⊤
  · have choices (i : I) : ∃ z ∈ S, f z = (u i)⁻¹ * v i := by
      apply Subgroup.mem_map.mp
      rw [full]
      trivial
    choose z hz himage using choices
    apply Finset.card_bij (fun w _ i => w i * z i)
    · intro w hw
      obtain ⟨huw, hsw⟩ := (contained_iff f u S w).mp hw
      apply (contained_iff f v S _).mpr
      exact ⟨fun i => by simp [huw i, himage i], fun i => S.mul_mem (hsw i) (hz i)⟩
    · intro w _ w' _ same
      funext i
      exact mul_right_cancel (congrFun same i)
    · intro w hw
      obtain ⟨hvw, hsw⟩ := (contained_iff f v S w).mp hw
      refine ⟨fun i => w i * (z i)⁻¹, (contained_iff f u S _).mpr ⟨?_, ?_⟩, ?_⟩
      · intro i
        simp [hvw i, himage i]
      · intro i
        exact S.mul_mem (hsw i) (S.inv_mem (hz i))
      · funext i
        simp
  · have empty (u' : I → Q) (hu' : generated u' = ⊤) :
        ((lifts f u').filter fun w => generated w ≤ S) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨hf, hs⟩ := (contained_iff f u' S w).mp hw
      apply full
      apply top_unique
      rw [← hu']
      apply (Subgroup.closure_le (S.map f)).mpr
      rintro _ ⟨i, rfl⟩
      exact ⟨w i, hs i, hf i⟩
    rw [empty u hu, empty v hv]

/-- A generating tuple in a finite quotient lifts to a generating tuple whenever
the source has a generating tuple of the same length (Gaschütz). -/
theorem gaschutz {I G Q : Type*} [Fintype I] [Finite G] [Group G] [Group Q]
    (f : G →* Q) (onto : Surjective f)
    (source : ∃ w : I → G, Subgroup.closure (Set.range w) = ⊤)
    (v : I → Q) (hv : Subgroup.closure (Set.range v) = ⊤) :
    ∃ w : I → G, (∀ i, f (w i) = v i) ∧ Subgroup.closure (Set.range w) = ⊤ := by
  let _ := Fintype.ofFinite G
  have : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
  let _ := Fintype.ofFinite (Subgroup G)
  obtain ⟨w, hw⟩ := source
  let u := f ∘ w
  have hu : generated u = ⊤ := by
    change Subgroup.closure (Set.range (f ∘ w)) = ⊤
    rw [Set.range_comp, ← f.map_closure, hw, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top.mpr onto]
  have same := exact_fibers (lifts f u) (lifts f v) generated (contained_counts f u v hu hv) ⊤
  have mem : w ∈ (lifts f u).filter (fun z => generated z = ⊤) := by simp [lifts, u, generated, hw]
  have positive : 0 < ((lifts f u).filter (fun z => generated z = ⊤)).card :=
    Finset.card_pos.mpr ⟨w, mem⟩
  rw [same] at positive
  obtain ⟨v', hv'⟩ := Finset.card_pos.mp positive
  obtain ⟨contained, generates⟩ := Finset.mem_filter.mp hv'
  exact ⟨v', (Finset.mem_filter.mp contained).2, generates⟩

end FiniteGeneratorLifting

namespace MinimumCover

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d750674bcade66b901d92dacab99cb31e6da4c4/proofs/arxiv-2309.16252.R1.H1.R2.H1.lean#L267-L268 (via LTS Wiki)
def TupleGenerated (d : ℕ) (A : Type*) [Group A] : Prop :=
  ∃ a : Fin d → A, Subgroup.closure (Set.range a) = ⊤

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d750674bcade66b901d92dacab99cb31e6da4c4/proofs/arxiv-2309.16252.R1.H1.R2.H1.lean#L350-L366 (via LTS Wiki)
theorem tuple_iff_finset {A : Type*} [Group A] {d : ℕ} :
    TupleGenerated d A ↔ ∃ s : Finset A, s.card ≤ d ∧ Subgroup.closure (s : Set A) = ⊤ := by
  classical
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨Finset.univ.image w, ?_, ?_⟩
    · simpa using (Finset.card_image_le (s := Finset.univ) (f := w))
    · simpa using hw
  · rintro ⟨s, hs, hg⟩
    obtain ⟨e : s ↪ Fin d⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card s ≤ Fintype.card (Fin d) by simpa using hs)
    let w := Function.extend e (fun x : s => (x : A)) (fun _ => (1 : A))
    refine ⟨w, top_unique ?_⟩
    rw [← hg]
    apply Subgroup.closure_mono
    intro x hx
    exact ⟨e ⟨x, hx⟩, e.injective.extend_apply _ _ ⟨x, hx⟩⟩

variable {E A B : Type} [Group E] [Group A] [Group B] {d : ℕ}

/-- In any common source, we can lift a prescribed generating tuple of the
first target so that its image also generates the second target. -/
theorem simultaneous [Finite B] (f : E →* A) (g : E →* B)
    (hf : Surjective f) (hg : Surjective g) (a : Fin d → A)
    (ha : Subgroup.closure (Set.range a) = ⊤) (hb : TupleGenerated d B) :
    ∃ w : Fin d → E, f ∘ w = a ∧ Subgroup.closure (Set.range (g ∘ w)) = ⊤ := by
  choose x hx using fun i => hf (a i)
  let N := f.ker.map g
  have : N.Normal := Subgroup.Normal.map inferInstance g hg
  let q := QuotientGroup.mk' N
  let S := Subgroup.closure (Set.range x)
  have covers : S.map f = ⊤ := by
    change (Subgroup.closure (Set.range x)).map f = ⊤
    rw [f.map_closure, ← Set.range_comp, show f ∘ x = a from funext hx, ha]
  have generates : Subgroup.closure (Set.range (q ∘ (g ∘ x))) = ⊤ := by
    change Subgroup.closure (Set.range ((q.comp g) ∘ x)) = ⊤
    rw [Set.range_comp, ← MonoidHom.map_closure]
    apply top_unique
    intro b _
    obtain ⟨u, rfl⟩ := (QuotientGroup.mk'_surjective N).comp hg b
    obtain ⟨v, hv, he⟩ : f u ∈ S.map f := by rw [covers]; trivial
    refine ⟨v, hv, ?_⟩
    change (g v : B ⧸ N) = g u
    exact QuotientGroup.eq_iff_div_mem.mpr
      ⟨v / u, by simp [MonoidHom.mem_ker, he], map_div g v u⟩
  obtain ⟨b, hq, gen⟩ := FiniteGeneratorLifting.gaschutz q
    (QuotientGroup.mk'_surjective N) hb (q ∘ (g ∘ x)) generates
  have adjust (i : Fin d) : ∃ z ∈ f.ker, g z = b i / g (x i) := by
    have eq : (b i : B ⧸ N) = g (x i) := hq i
    exact Subgroup.mem_map.mp (QuotientGroup.eq_iff_div_mem.mp eq)
  choose z hz hgz using adjust
  let w := fun i => z i * x i
  have fw : f ∘ w = a := by
    funext i
    simp [w, MonoidHom.mem_ker.mp (hz i), hx i]
  have gw : g ∘ w = b := by
    funext i
    simp [w, hgz i]
  exact ⟨w, fw, gw.symm ▸ gen⟩

/-- Minimality is imposed before any condition on generators or commutators. -/
theorem minimal (A B : Type) [Group A] [Group B] [Finite A] [Finite B] :
    ∃ (E : FiniteGrp.{0}) (f : E →* A) (g : E →* B),
      Surjective f ∧ Surjective g ∧
      ∀ S : Subgroup E, S.map f = ⊤ → S.map g = ⊤ → S = ⊤ := by
  let P := fun n : ℕ => ∃ (E : FiniteGrp.{0}) (f : E →* A) (g : E →* B),
    Nat.card E = n ∧ Surjective f ∧ Surjective g
  have witness : ∃ n, P n :=
    ⟨Nat.card (A × B), FiniteGrp.of (A × B), MonoidHom.fst A B, MonoidHom.snd A B,
      rfl, fun a => ⟨(a, 1), rfl⟩, fun b => ⟨(1, b), rfl⟩⟩
  obtain ⟨E, f, g, size, hf, hg⟩ := Nat.find_spec witness
  refine ⟨E, f, g, hf, hg, ?_⟩
  intro S hA hB
  apply S.eq_top_of_card_eq
  refine le_antisymm S.card_le_card_group ?_
  rw [size]
  apply Nat.find_min' witness
  refine ⟨FiniteGrp.of S, f.comp S.subtype, g.comp S.subtype, rfl, ?_, ?_⟩
  · intro a
    obtain ⟨x, hx, he⟩ : a ∈ S.map f := by rw [hA]; trivial
    exact ⟨⟨x, hx⟩, he⟩
  · intro b
    obtain ⟨x, hx, he⟩ : b ∈ S.map g := by rw [hB]; trivial
    exact ⟨⟨x, hx⟩, he⟩

end MinimumCover

theorem OMA.solution : OMA.R_arxiv_2309_16252_R3_H1_R1.H1 := by
  intro d _
  dsimp only
  intro A B
  obtain ⟨E, f, g, hf, hg, small⟩ := MinimumCover.minimal A.val B.val
  have perfect : commutator E = ⊤ := by
    apply small
    · rw [map_commutator_eq, MonoidHom.range_eq_top.mpr hf, ← commutator_def, A.property.1]
    · rw [map_commutator_eq, MonoidHom.range_eq_top.mpr hg, ← commutator_def, B.property.1]
  obtain ⟨a, ha⟩ := MinimumCover.tuple_iff_finset.mpr A.property.2
  obtain ⟨w, hw, gen⟩ := MinimumCover.simultaneous f g hf hg a ha
    (MinimumCover.tuple_iff_finset.mpr B.property.2)
  have bound : MinimumCover.TupleGenerated d E := by
    refine ⟨w, small _ ?_ ?_⟩
    · rw [f.map_closure, ← Set.range_comp, hw, ha]
    · rw [g.map_closure, ← Set.range_comp, gen]
  exact ⟨⟨E, perfect, MinimumCover.tuple_iff_finset.mp bound⟩, ⟨f, hf⟩, ⟨g, hg⟩⟩
