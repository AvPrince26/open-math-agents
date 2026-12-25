import OMAStatements.S_mo_434611

-- Reduction mo-434611.R1 of whether attaining more GH-distances than a compact space implies compactness
-- Credit: @SirMacke
-- H1 is the unbounded case. H2 is the bounded case outside an explicit class of spaces.
-- Proved here: compact spaces attain at every unbounded space, and the whole class excluded in H2.

namespace OMA.R_mo_434611_R1

open OMA.S_mo_434611

/-- Every unbounded complete space fails to attain its distance to some unbounded complete space. -/
def H1 : Prop :=
  ∀ (Y : Type) [MetricSpace Y] [CompleteSpace Y],
    (¬ ∃ C : ℝ, ∀ y y' : Y, dist y y' ≤ C) →
      ∃ (Z : Type) (_ : MetricSpace Z) (_ : CompleteSpace Z),
        (¬ ∃ C : ℝ, ∀ z z' : Z, dist z z' ≤ C) ∧ ¬ AchievesDistance Y Z

/-- The bounded case, for spaces without the following structure: a diameter bound `D`, a radius
`R < D`, a point `p` whose far points are covered by sets `P α` of diameter at most `D / 2`, and a
family `s` of points pairwise more than `R` apart whose distances still approach `D` after
deleting any set of indices enumerated by finitely many labels together with the labels `α`. -/
def H2 : Prop :=
  ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] [CompleteSpace Y], CompactSpace X →
    (∃ C : ℝ, ∀ y y' : Y, dist y y' ≤ C) → ¬ CompactSpace Y →
    (¬ ∃ (A S : Type) (D R : ℝ) (p : Y) (P : A → Set Y) (s : S → Y),
      3 * D / 4 ≤ R ∧ R < D ∧ (∀ y y' : Y, dist y y' ≤ D) ∧
      (∀ y, dist p y ≤ R ∨ ∃ α, y ∈ P α) ∧
      (∀ α, ∀ y ∈ P α, ∀ y' ∈ P α, dist y y' ≤ D / 2) ∧
      (∀ i j, i ≠ j → R < dist (s i) (s j)) ∧
      (∀ (M : ℕ) (g : Fin M ⊕ A → Option S), ∀ r < D, ∃ i j,
        (∀ b, g b ≠ some i) ∧ (∀ b, g b ≠ some j) ∧ r < dist (s i) (s j))) →
      ∃ (Z : Type) (_ : MetricSpace Z) (_ : CompleteSpace Z),
        AchievesDistance X Z ∧ ¬ AchievesDistance Y Z

lemma glue {X Z I : Type} [MetricSpace X] [MetricSpace Z] [Nonempty I]
    (φ : I → X) (ψ : I → Z) (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ)
    (r : ℝ) (hr : 0 < r)
    (H : ∀ i j, |dist (φ i) (φ j) - dist (ψ i) (ψ j)| ≤ 2 * r) :
    ∃ e : CommonEmbedding X Z, separation e ≤ ENNReal.ofReal r := by
  letI m : MetricSpace (X ⊕ Z) := Metric.glueMetricApprox φ ψ r hr H
  have key : ∀ i, dist (Sum.inl (φ i) : X ⊕ Z) (Sum.inr (ψ i)) = r :=
    fun i => Metric.glueDist_glued_points φ ψ r i
  refine ⟨⟨X ⊕ Z, m, Sum.inl, Sum.inr, Isometry.of_dist_eq (fun _ _ => rfl),
    Isometry.of_dist_eq (fun _ _ => rfl)⟩, ?_⟩
  change Metric.hausdorffEDist (Set.range (Sum.inl : X → X ⊕ Z)) (Set.range Sum.inr) ≤ _
  apply Metric.hausdorffEDist_le_of_mem_edist
  · rintro _ ⟨x, rfl⟩
    obtain ⟨i, rfl⟩ := hφ x
    exact ⟨_, ⟨ψ i, rfl⟩, by rw [edist_dist, key]⟩
  · rintro _ ⟨z, rfl⟩
    obtain ⟨i, rfl⟩ := hψ z
    exact ⟨_, ⟨φ i, rfl⟩, by rw [edist_comm, edist_dist, key]⟩

lemma cross {X Z : Type} [MetricSpace X] [MetricSpace Z] (e : CommonEmbedding X Z) :
    ∃ f : X → Z → ℝ,
      (∀ x x' z z', dist x x' ≤ f x z + dist z z' + f x' z') ∧
      (∀ x x' z z', dist z z' ≤ f x z + dist x x' + f x' z') ∧
      ∀ r : ℝ, separation e < ENNReal.ofReal r →
        (∀ x, ∃ z, f x z < r) ∧ (∀ z, ∃ x, f x z < r) := by
  obtain ⟨W, m, l, r, hl, hr⟩ := e
  letI := m
  have hl' : Isometry l := hl
  have hr' : Isometry r := hr
  refine ⟨fun x z => dist (l x) (r z), ?_, ?_, ?_⟩
  · intro x x' z z'
    have h1 := dist_triangle4 (l x) (r z) (r z') (l x')
    rw [hl'.dist_eq, hr'.dist_eq, dist_comm (r z') (l x')] at h1
    exact h1
  · intro x x' z z'
    have h1 := dist_triangle4 (r z) (l x) (l x') (r z')
    rw [hl'.dist_eq, hr'.dist_eq, dist_comm (r z) (l x)] at h1
    exact h1
  · intro t ht
    change Metric.hausdorffEDist (Set.range l) (Set.range r) < _ at ht
    constructor
    · intro x
      obtain ⟨_, ⟨z, rfl⟩, hz⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt (Set.mem_range_self x) ht
      exact ⟨z, by
        rw [edist_dist] at hz
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).1 hz⟩
    · intro z
      rw [Metric.hausdorffEDist_comm] at ht
      obtain ⟨_, ⟨x, rfl⟩, hz⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt (Set.mem_range_self z) ht
      refine ⟨x, ?_⟩
      rw [edist_dist, dist_comm] at hz
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).1 hz

lemma some_embedding (X Z : Type) [MetricSpace X] [MetricSpace Z] [Nonempty Z] :
    Nonempty (CommonEmbedding X Z) := by
  classical
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x0⟩⟩
  · exact ⟨⟨Z, inferInstance, fun x => (hX.false x).elim, id,
      fun x => (hX.false x).elim, isometry_id⟩⟩
  · obtain ⟨z0⟩ := ‹Nonempty Z›
    letI m : MetricSpace (X ⊕ Z) := Metric.glueMetricApprox (fun _ : Unit => x0)
      (fun _ : Unit => z0) 1 one_pos (by intro _ _; simp)
    exact ⟨⟨X ⊕ Z, m, Sum.inl, Sum.inr, Isometry.of_dist_eq (fun _ _ => rfl),
      Isometry.of_dist_eq (fun _ _ => rfl)⟩⟩

/-- If every separation is infinite, the distance is attained. -/
lemma achieves_of_top {X Z : Type} [MetricSpace X] [MetricSpace Z] [Nonempty Z]
    (h : ∀ (f : CommonEmbedding X Z) (r : ℝ), ¬ separation f < ENNReal.ofReal r) :
    AchievesDistance X Z := by
  obtain ⟨e⟩ := some_embedding X Z
  refine ⟨e, fun f => ?_⟩
  by_contra hlt
  have h1 : separation f < ⊤ := lt_of_lt_of_le (not_le.1 hlt) le_top
  obtain ⟨r, _, hr, _⟩ := ENNReal.lt_iff_exists_real_btwn.1 h1
  exact h f r hr

lemma achieves_empty (X Z : Type) [MetricSpace X] [MetricSpace Z] [IsEmpty X] [Nonempty Z] :
    AchievesDistance X Z := by
  apply achieves_of_top
  intro f r hr
  obtain ⟨g, _, _, h3⟩ := cross f
  obtain ⟨z⟩ := ‹Nonempty Z›
  obtain ⟨x, _⟩ := (h3 r hr).2 z
  exact IsEmpty.false x

lemma achieves_unbounded (X Z : Type) [MetricSpace X] [MetricSpace Z] [CompactSpace X]
    (hZ : ¬ ∃ C : ℝ, ∀ z z' : Z, dist z z' ≤ C) : AchievesDistance X Z := by
  have : Nonempty Z := by
    by_contra h
    exact hZ ⟨0, fun z => (h ⟨z⟩).elim⟩
  apply achieves_of_top
  intro f r hr
  obtain ⟨g, _, h2, h3⟩ := cross f
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff).1 (isCompact_univ (X := X)).isBounded
  apply hZ
  refine ⟨r + C + r, fun z z' => ?_⟩
  obtain ⟨x, hx⟩ := (h3 r hr).2 z
  obtain ⟨x', hx'⟩ := (h3 r hr).2 z'
  have := h2 x x' z z'
  have := hC (Set.mem_univ x) (Set.mem_univ x')
  linarith

lemma metric_of (Z : Type) (g : Z → Z → ℝ) (a c : ℝ) (hc : 0 < c) (hac : a ≤ 2 * c)
    (hs : ∀ x y, g x y = g y x) (h1 : ∀ x y, c ≤ g x y) (h2 : ∀ x y, g x y ≤ a) :
    ∃ m : MetricSpace Z, CompleteSpace Z ∧ (∀ x : Z, dist x x = 0) ∧
      ∀ x y : Z, x ≠ y → dist x y = g x y := by
  classical
  let m : MetricSpace Z :=
    { dist := fun x y => if x = y then 0 else g x y
      dist_self := fun x => by simp
      dist_comm := fun x y => by
        by_cases h : x = y
        · simp [h]
        · simp [h, Ne.symm h, hs x y]
      dist_triangle := fun x y z => by
        have a1 := h1 x y
        have a2 := h1 y z
        have a3 := h2 x z
        by_cases hxy : x = y
        · subst hxy; simp
        · by_cases hyz : y = z
          · subst hyz; simp
          · by_cases hxz : x = z
            · simp only [hxz, if_true]
              have a4 := h1 z y
              have a5 := h1 y z
              split_ifs <;> linarith
            · simp only [hxy, hyz, hxz, if_false]
              linarith
      eq_of_dist_eq_zero := fun {x y} h => by
        by_contra hxy
        have h' : (if x = y then (0 : ℝ) else g x y) = 0 := h
        rw [if_neg hxy] at h'
        have := h1 x y
        linarith }
  have hd : ∀ x y : Z, x ≠ y → dist x y = g x y := fun x y h => if_neg h
  refine ⟨m, ?_, fun x => dist_self x, hd⟩
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hu c hc
  refine ⟨u N, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  by_contra h
  have h3 := hN n hn
  rw [hd _ _ (Ne.symm h)] at h3
  exact absurd h3 (not_lt.2 (h1 _ _))

lemma exists_layers (B Y : Type) (a c : ℝ) (en : ℕ → ℝ) (hc : 0 < c) (hca : c ≤ a)
    (hac : a ≤ 2 * c) (h1 : ∀ n, c ≤ en n) (h2 : ∀ n, en n ≤ a) :
    ∃ (Z : Type) (_ : MetricSpace Z) (_ : CompleteSpace Z) (K : B → Z) (L : ℕ → Y → Z),
      (∀ z, (∃ b, z = K b) ∨ ∃ n y, z = L n y) ∧
      (∀ b b', b ≠ b' → dist (K b) (K b') = a) ∧
      (∀ b n y, dist (K b) (L n y) = a) ∧
      (∀ n y y', y ≠ y' → dist (L n y) (L n y') = en n) ∧
      (∀ n m y y', n ≠ m → dist (L n y) (L m y') = c) := by
  classical
  let g : (B ⊕ (ℕ × Y)) → (B ⊕ (ℕ × Y)) → ℝ := fun u v =>
    match u, v with
    | Sum.inr p, Sum.inr q => if p.1 = q.1 then en p.1 else c
    | _, _ => a
  obtain ⟨m, hcomp, _, hd⟩ := metric_of (B ⊕ (ℕ × Y)) g a c hc hac
    (by
      rintro (b | p) (b' | q) <;> simp only [g]
      by_cases h : p.1 = q.1
      · simp [h]
      · simp [h, Ne.symm h])
    (by
      rintro (b | p) (b' | q) <;> simp only [g] <;> try exact hca
      split_ifs
      · exact h1 _
      · exact le_rfl)
    (by
      rintro (b | p) (b' | q) <;> simp only [g] <;> try exact le_rfl
      split_ifs
      · exact h2 _
      · exact hca)
  refine ⟨B ⊕ (ℕ × Y), m, hcomp, Sum.inl, fun n y => Sum.inr (n, y), ?_, ?_, ?_, ?_, ?_⟩
  · rintro (b | ⟨n, y⟩)
    · exact Or.inl ⟨b, rfl⟩
    · exact Or.inr ⟨n, y, rfl⟩
  · intro b b' h
    exact hd _ _ (by simpa using h)
  · intro b n y
    exact hd _ _ (by simp)
  · intro n y y' h
    rw [hd _ _ (by simpa using h)]
    simp [g]
  · intro n m y y' h
    rw [hd _ _ (by simp [h])]
    simp [g, h]

/-- The correspondence used on both sides: layers go to points, anchors to sets. -/
lemma corr {W Z B Y : Type} [MetricSpace W] [MetricSpace Z] [Nonempty W]
    (a c r : ℝ) (en : ℕ → ℝ) (hr : 0 < r) (hc : 0 < c) (hca : c ≤ a)
    (h1 : ∀ n, c ≤ en n) (h2 : ∀ n, en n ≤ a) (K : B → Z) (L : ℕ → Y → Z)
    (hz : ∀ z, (∃ b, z = K b) ∨ ∃ n y, z = L n y)
    (hKK : ∀ b b', b ≠ b' → dist (K b) (K b') = a)
    (hKL : ∀ b n y, dist (K b) (L n y) = a)
    (hLL : ∀ n y y', y ≠ y' → dist (L n y) (L n y') = en n)
    (hLM : ∀ n m y y', n ≠ m → dist (L n y) (L m y') = c)
    (F : ℕ → Y → W) (Q : B → Set W) (hQ : ∀ b, (Q b).Nonempty)
    (hcov : ∀ w, (∃ n y, w = F n y) ∨ ∃ b, w ∈ Q b)
    (hQd : ∀ b, ∀ w ∈ Q b, ∀ w' ∈ Q b, dist w w' ≤ 2 * r)
    (har : a ≤ 2 * r) (hW : ∀ w w' : W, dist w w' ≤ a + 2 * r)
    (hF : ∀ n y y', dist (F n y) (F n y') ≤ en n + 2 * r)
    (hF' : ∀ n m y y', n ≠ m → dist (F n y) (F m y') ≤ c + 2 * r) :
    ∃ e : CommonEmbedding W Z, separation e ≤ ENNReal.ofReal r := by
  let I : Type := {q : W × Z // (∃ n y, q.2 = L n y ∧ q.1 = F n y) ∨ ∃ b, q.2 = K b ∧ q.1 ∈ Q b}
  have hs1 : Function.Surjective (fun i : I => i.1.1) := by
    intro w
    rcases hcov w with ⟨n, y, h⟩ | ⟨b, h⟩
    · exact ⟨⟨(w, L n y), Or.inl ⟨n, y, rfl, h⟩⟩, rfl⟩
    · exact ⟨⟨(w, K b), Or.inr ⟨b, rfl, h⟩⟩, rfl⟩
  have hs2 : Function.Surjective (fun i : I => i.1.2) := by
    intro z
    rcases hz z with ⟨b, h⟩ | ⟨n, y, h⟩
    · obtain ⟨w, hw⟩ := hQ b
      exact ⟨⟨(w, z), Or.inr ⟨b, h, hw⟩⟩, rfl⟩
    · exact ⟨⟨(F n y, z), Or.inl ⟨n, y, h, rfl⟩⟩, rfl⟩
  haveI : Nonempty I := ⟨(hs1 (Classical.arbitrary W)).choose⟩
  refine glue (fun i : I => i.1.1) (fun i : I => i.1.2) hs1 hs2 r hr ?_
  rintro ⟨⟨w, z⟩, h⟩ ⟨⟨w', z'⟩, h'⟩
  simp only at h h' ⊢
  have p1 := hW w w'
  have p2 : 0 ≤ dist w w' := dist_nonneg
  rw [abs_le]
  rcases h with ⟨n, y, rfl, rfl⟩ | ⟨b, rfl, hb⟩ <;>
    rcases h' with ⟨m, y', rfl, rfl⟩ | ⟨b', rfl, hb'⟩
  · by_cases hnm : n = m
    · subst hnm
      by_cases hy : y = y'
      · subst hy
        simp only [dist_self]
        constructor <;> linarith
      · rw [hLL n y y' hy]
        have := hF n y y'
        have := h2 n
        constructor <;> linarith
    · rw [hLM n m y y' hnm]
      have := hF' n m y y' hnm
      constructor <;> linarith
  · rw [dist_comm (L n y), hKL]
    constructor <;> linarith
  · rw [hKL]
    constructor <;> linarith
  · by_cases hbb : b = b'
    · subst hbb
      have := hQd b w hb w' hb'
      rw [dist_self]
      constructor <;> linarith
    · rw [hKK b b' hbb]
      constructor <;> linarith

/-- Compact spaces attain their distance to a layered space with enough anchors. -/
lemma compact_side {X Z B Y : Type} [MetricSpace X] [MetricSpace Z] [CompactSpace X]
    [Nonempty X] [Infinite Y]
    (a c : ℝ) (en : ℕ → ℝ) (hc : 0 < c) (hca : c ≤ a)
    (h1 : ∀ n, c ≤ en n) (h2 : ∀ n, en n ≤ a) (h3 : ∀ r < a, ∃ n, r < en n)
    (K : B → Z) (L : ℕ → Y → Z)
    (hz : ∀ z, (∃ b, z = K b) ∨ ∃ n y, z = L n y)
    (hKK : ∀ b b', b ≠ b' → dist (K b) (K b') = a)
    (hKL : ∀ b n y, dist (K b) (L n y) = a)
    (hLL : ∀ n y y', y ≠ y' → dist (L n y) (L n y') = en n)
    (hLM : ∀ n m y y', n ≠ m → dist (L n y) (L m y') = c)
    (Q : B → Set X) (hQ : ∀ b, (Q b).Nonempty) (hcov : ∀ x, ∃ b, x ∈ Q b)
    (hQd : ∀ b, ∀ w ∈ Q b, ∀ w' ∈ Q b, dist w w' ≤ a) :
    AchievesDistance X Z := by
  obtain ⟨⟨x1, x2⟩, _, hmax⟩ := (isCompact_univ (X := X × X)).exists_isMaxOn
    Set.univ_nonempty (continuous_dist.continuousOn)
  have hmax' : ∀ x x' : X, dist x x' ≤ dist x1 x2 := fun x x' => hmax (Set.mem_univ (x, x'))
  have hdZ : ∀ z z' : Z, dist z z' ≤ a := by
    intro z z'
    rcases hz z with ⟨b, rfl⟩ | ⟨n, y, rfl⟩ <;> rcases hz z' with ⟨b', rfl⟩ | ⟨m, y', rfl⟩
    · by_cases h : b = b'
      · subst h; rw [dist_self]; linarith
      · rw [hKK _ _ h]
    · rw [hKL]
    · rw [dist_comm, hKL]
    · by_cases h : n = m
      · subst h
        by_cases h' : y = y'
        · subst h'; rw [dist_self]; linarith
        · rw [hLL _ _ _ h']; exact h2 n
      · rw [hLM _ _ _ _ h]; exact hca
  set r : ℝ := max a (dist x1 x2 - a) / 2 with hrdef
  have hr1 : a ≤ 2 * r := by have := le_max_left a (dist x1 x2 - a); linarith
  have hr2 : dist x1 x2 - a ≤ 2 * r := by have := le_max_right a (dist x1 x2 - a); linarith
  have x0 : X := Classical.arbitrary X
  obtain ⟨e, he⟩ := corr (W := X) a c r en (by linarith) hc hca h1 h2 K L hz hKK hKL hLL hLM
    (fun _ _ => x0) Q hQ (fun x => Or.inr (hcov x))
    (fun b w hw w' hw' => (hQd b w hw w' hw').trans hr1) hr1
    (fun w w' => by have := hmax' w w'; linarith)
    (fun n _ _ => by rw [dist_self]; have := h1 n; linarith)
    (fun _ _ _ _ _ => by rw [dist_self]; linarith)
  refine ⟨e, fun f => he.trans ?_⟩
  by_contra hlt
  obtain ⟨t, ht0, ht1, ht2⟩ := ENNReal.lt_iff_exists_real_btwn.1 (not_le.1 hlt)
  have htr : t < r := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht0).1 ht2
  obtain ⟨g, g1, g2, g3⟩ := cross f
  obtain ⟨g4, g5⟩ := g3 t ht1
  have hcase : 2 * t < a ∨ 2 * t < dist x1 x2 - a := by
    have : 2 * t < max a (dist x1 x2 - a) := by linarith
    exact lt_max_iff.1 this
  rcases hcase with hA | hB
  · obtain ⟨n, hn⟩ := h3 _ hA
    choose φ hφ using fun y => g5 (L n y)
    have hsep : ∀ y y', y ≠ y' → en n - 2 * t < dist (φ y) (φ y') := by
      intro y y' hy
      have q1 := g2 (φ y) (φ y') (L n y) (L n y')
      rw [hLL n y y' hy] at q1
      have := hφ y
      have := hφ y'
      linarith
    let ι := Infinite.natEmbedding Y
    obtain ⟨x, σ, hσ, hx⟩ := CompactSpace.tendsto_subseq (fun k => φ (ι k))
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hx.cauchySeq (en n - 2 * t) (by linarith)
    have q2 := hN (N + 1) (Nat.le_succ N)
    have q3 := hsep (ι (σ (N + 1))) (ι (σ N)) (fun h => by
      have := hσ.injective (ι.injective h)
      omega)
    exact absurd q2 (not_lt.2 q3.le)
  · obtain ⟨z1, hz1⟩ := g4 x1
    obtain ⟨z2, hz2⟩ := g4 x2
    have := g1 x1 x2 z1 z2
    have := hdZ z1 z2
    linarith

lemma no_exact {Y Z B S : Type} [MetricSpace Y] [MetricSpace Z]
    (a c : ℝ) (en : ℕ → ℝ) (hc : 0 < c) (hac : a ≤ 2 * c)
    (h1 : ∀ n, c ≤ en n) (h2 : ∀ n, en n < a) (K : B → Z) (L : ℕ → Y → Z)
    (hz : ∀ z, (∃ b, z = K b) ∨ ∃ n y, z = L n y)
    (hLL : ∀ n y y', y ≠ y' → dist (L n y) (L n y') = en n)
    (hLM : ∀ n m y y', n ≠ m → dist (L n y) (L m y') = c)
    (s : S → Y) (hs : ∀ i j, i ≠ j → a + c < dist (s i) (s j))
    (hrich : ∀ g : B → Option S, ∀ r < 2 * a, ∃ i j, (∀ b, g b ≠ some i) ∧
      (∀ b, g b ≠ some j) ∧ r < dist (s i) (s j))
    (e : CommonEmbedding Y Z) (he : separation e ≤ ENNReal.ofReal (a / 2)) : False := by
  classical
  obtain ⟨f, f1, _, f3⟩ := cross e
  have ha : 0 < a := lt_trans (lt_of_lt_of_le hc (h1 0)) (h2 0)
  have near : ∀ y, ∀ ε > 0, ∃ z, f y z < a / 2 + ε := by
    intro y ε hε
    refine (f3 _ (lt_of_le_of_lt he ?_)).1 y
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  have uniq : ∀ b i j, f (s i) (K b) < a / 2 + a / 8 → f (s j) (K b) < a / 2 + a / 8 →
      i = j := by
    intro b i j hi hj
    by_contra hij
    have q1 := f1 (s i) (s j) (K b) (K b)
    rw [dist_self] at q1
    have := hs i j hij
    linarith
  let g : B → Option S := fun b =>
    if h : ∃ i, f (s i) (K b) < a / 2 + a / 8 then some h.choose else none
  have layer : ∀ i, (∀ b, g b ≠ some i) → ∀ z, f (s i) z < a / 2 + a / 8 →
      ∃ n y, z = L n y := by
    intro i hi z hfz
    rcases hz z with ⟨b, rfl⟩ | h
    · exfalso
      apply hi b
      have h : ∃ i, f (s i) (K b) < a / 2 + a / 8 := ⟨i, hfz⟩
      have : g b = some h.choose := dif_pos h
      rw [this, uniq b _ _ h.choose_spec hfz]
    · exact h
  have same : ∀ i j, i ≠ j → ∃ ε > 0, ε ≤ a / 8 ∧ ∀ n y m y',
      f (s i) (L n y) < a / 2 + ε → f (s j) (L m y') < a / 2 + ε → n = m := by
    intro i j hij
    have q := hs i j hij
    refine ⟨min (a / 8) ((dist (s i) (s j) - (a + c)) / 2), lt_min (by linarith) (by linarith),
      min_le_left _ _, ?_⟩
    intro n y m y' hi hj
    by_contra hnm
    have q1 := f1 (s i) (s j) (L n y) (L m y')
    rw [hLM n m y y' hnm] at q1
    have := min_le_right (a / 8) ((dist (s i) (s j) - (a + c)) / 2)
    linarith
  obtain ⟨i0, j0, gi, gj, hij⟩ := hrich g (a + en 0) (by have := h2 0; linarith)
  have hne : i0 ≠ j0 := by
    rintro rfl
    rw [dist_self] at hij
    have := h1 0
    linarith
  obtain ⟨ε1, e1pos, e1le, E1⟩ := same i0 j0 hne
  obtain ⟨zj, hzj⟩ := near (s j0) ε1 e1pos
  obtain ⟨n0, yj, rfl⟩ := layer j0 gj zj (by linarith)
  have base : ∀ m y, f (s i0) (L m y) < a / 2 + ε1 → m = n0 :=
    fun m y h => E1 m y n0 yj h hzj
  have all : ∀ i, (∀ b, g b ≠ some i) → ∃ ε > 0, ε ≤ a / 8 ∧ ∀ m y,
      f (s i) (L m y) < a / 2 + ε → m = n0 := by
    intro i hi
    by_cases h : i = i0
    · subst h
      exact ⟨ε1, e1pos, e1le, base⟩
    · obtain ⟨ε2, e2pos, e2le, E2⟩ := same i i0 h
      refine ⟨ε2, e2pos, e2le, fun m y hm => ?_⟩
      obtain ⟨z, hz'⟩ := near (s i0) (min ε1 ε2) (lt_min e1pos e2pos)
      have m1 := min_le_left ε1 ε2
      have m2 := min_le_right ε1 ε2
      obtain ⟨k, y', rfl⟩ := layer i0 gi z (by linarith)
      rw [E2 m y k y' hm (by linarith)]
      exact base k y' (by linarith)
  obtain ⟨i, j, hi, hj, hd⟩ := hrich g (a + en n0) (by have := h2 n0; linarith)
  obtain ⟨εi, ip, il, Ei⟩ := all i hi
  obtain ⟨εj, jp, jl, Ej⟩ := all j hj
  set η := (dist (s i) (s j) - (a + en n0)) / 2 with hη
  have hηp : 0 < η := by linarith
  obtain ⟨z, hz1⟩ := near (s i) (min εi η) (lt_min ip hηp)
  obtain ⟨z', hz2⟩ := near (s j) (min εj η) (lt_min jp hηp)
  have m1 := min_le_left εi η
  have m2 := min_le_right εi η
  have m3 := min_le_left εj η
  have m4 := min_le_right εj η
  obtain ⟨n, y, rfl⟩ := layer i hi z (by linarith)
  obtain ⟨m, y', rfl⟩ := layer j hj z' (by linarith)
  obtain rfl := Ei n y (by linarith)
  obtain rfl := Ej m y' (by linarith)
  have q1 := f1 (s i) (s j) (L m y) (L m y')
  have q2 : dist (L m y) (L m y') ≤ en m := by
    by_cases h : y = y'
    · subst h; rw [dist_self]; have := h1 m; linarith
    · rw [hLL _ _ _ h]
  linarith

/-- Rich bounded spaces have a witness for every compact comparator. -/
lemma rich_witness (X Y : Type) [MetricSpace X] [MetricSpace Y] [CompactSpace X]
    (hY : ¬ CompactSpace Y) (A S : Type) (D R : ℝ) (p : Y) (P : A → Set Y) (s : S → Y)
    (hR : 3 * D / 4 ≤ R) (hRD : R < D) (hD : ∀ y y' : Y, dist y y' ≤ D)
    (hp : ∀ y, dist p y ≤ R ∨ ∃ α, y ∈ P α)
    (hP : ∀ α, ∀ y ∈ P α, ∀ y' ∈ P α, dist y y' ≤ D / 2)
    (hs : ∀ i j, i ≠ j → R < dist (s i) (s j))
    (hrich : ∀ (M : ℕ) (g : Fin M ⊕ A → Option S), ∀ r < D, ∃ i j,
      (∀ b, g b ≠ some i) ∧ (∀ b, g b ≠ some j) ∧ r < dist (s i) (s j)) :
    ∃ (Z : Type) (_ : MetricSpace Z) (_ : CompleteSpace Z),
      AchievesDistance X Z ∧ ¬ AchievesDistance Y Z := by
  classical
  have hD0 : 0 < D := by linarith
  haveI : Infinite Y := by
    by_contra h
    haveI := not_infinite_iff_finite.1 h
    exact hY inferInstance
  haveI : Nonempty Y := ⟨p⟩
  set a : ℝ := D / 2 with ha
  set c : ℝ := R - a with hcdef
  have hc : 0 < c := by linarith
  have hca : c < a := by linarith
  have hac : a ≤ 2 * c := by linarith
  let en : ℕ → ℝ := fun n => a - (a - c) / ((n : ℝ) + 1)
  have hq : ∀ n : ℕ, 0 < (a - c) / ((n : ℝ) + 1) := fun n => by
    have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    exact div_pos (by linarith) this
  have h1 : ∀ n, c ≤ en n := by
    intro n
    have h0 : (1 : ℝ) ≤ (n : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have : (a - c) / ((n : ℝ) + 1) ≤ a - c := div_le_self (by linarith) h0
    simp only [en]
    linarith
  have h2 : ∀ n, en n < a := by
    intro n
    have := hq n
    simp only [en]
    linarith
  have h3 : ∀ r < a, ∃ n, r < en n := by
    intro r hr
    obtain ⟨n, hn⟩ := exists_nat_gt ((a - c) / (a - r))
    refine ⟨n, ?_⟩
    have h0 : 0 < a - r := by linarith
    have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have : (a - c) / ((n : ℝ) + 1) < a - r := by
      rw [div_lt_iff₀ hn0]
      rw [div_lt_iff₀ h0] at hn
      nlinarith
    simp only [en]
    linarith
  -- anchors: enough for a cover of `X` by balls of radius `a / 2`
  obtain ⟨M, x, hx⟩ : ∃ (M : ℕ) (x : Fin M → X), ∀ u, ∃ i, dist u (x i) < a / 2 := by
    obtain ⟨t, _, htf, ht⟩ := finite_cover_balls_of_compact
      (isCompact_univ (X := X)) (show 0 < a / 2 by linarith)
    let eqv := htf.toFinset.equivFin
    refine ⟨_, fun i => (eqv.symm i : X), fun u => ?_⟩
    obtain ⟨v, hv, huv⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ u))
    refine ⟨eqv ⟨v, htf.mem_toFinset.2 hv⟩, ?_⟩
    simpa using huv
  obtain ⟨Z, mZ, cZ, K, L, hz, hKK, hKL, hLL, hLM⟩ :=
    exists_layers (Fin M ⊕ A) Y a c en hc hca.le hac h1 (fun n => (h2 n).le)
  haveI : Nonempty Z := ⟨L 0 p⟩
  refine ⟨Z, mZ, cZ, ?_, ?_⟩
  · rcases isEmpty_or_nonempty X with hX | hX
    · exact achieves_empty X Z
    · let x0 : X := Classical.arbitrary X
      refine compact_side a c en hc hca.le h1 (fun n => (h2 n).le) h3 K L hz hKK hKL hLL hLM
        (fun b => match b with
          | Sum.inl i => Metric.ball (x i) (a / 2)
          | Sum.inr _ => {x0}) ?_ ?_ ?_
      · rintro (i | α)
        · exact ⟨x i, Metric.mem_ball_self (by linarith)⟩
        · exact ⟨x0, rfl⟩
      · intro u
        obtain ⟨i, hi⟩ := hx u
        exact ⟨Sum.inl i, hi⟩
      · rintro (i | α) w hw w' hw'
        · have q1 : dist w (x i) < a / 2 := hw
          have q2 : dist w' (x i) < a / 2 := hw'
          have := dist_triangle_right w w' (x i)
          linarith
        · have q1 : w = x0 := hw
          have q2 : w' = x0 := hw'
          rw [q1, q2, dist_self]
          linarith
  · rintro ⟨e, he⟩
    apply no_exact a c en hc hac h1 h2 K L hz hLL hLM s
      (fun i j hij => by have := hs i j hij; linarith)
      (fun g r hr => hrich M g r (by linarith)) e
    by_contra hlt
    obtain ⟨t, ht0, ht1, ht2⟩ := ENNReal.lt_iff_exists_real_btwn.1 (not_le.1 hlt)
    have hta : a / 2 < t := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith)).1 ht1
    obtain ⟨n, hn⟩ := h3 (2 * a - 2 * t) (by linarith)
    let F : ℕ → Y → Y := fun m y => if m = n ∧ dist p y ≤ R then y else p
    let Q : Fin M ⊕ A → Set Y := fun b => match b with
      | Sum.inl _ => {p}
      | Sum.inr α => if (P α).Nonempty then P α else {p}
    have hFp : ∀ m y, dist p (F m y) ≤ R := by
      intro m y
      simp only [F]
      split_ifs with h
      · exact h.2
      · rw [dist_self]; linarith
    have hFo : ∀ m y, m ≠ n → F m y = p := by
      intro m y h
      simp [F, h]
    obtain ⟨e', he'⟩ := corr (W := Y) a c t en (by linarith) hc hca.le h1 (fun n => (h2 n).le)
      K L hz hKK hKL hLL hLM F Q
      (by
        rintro (i | α)
        · exact ⟨p, rfl⟩
        · simp only [Q]
          split_ifs with h
          · exact h
          · exact ⟨p, rfl⟩)
      (by
        intro w
        rcases hp w with h | ⟨α, h⟩
        · exact Or.inl ⟨n, w, by simp [F, h]⟩
        · refine Or.inr ⟨Sum.inr α, ?_⟩
          simp only [Q]
          rw [if_pos ⟨w, h⟩]
          exact h)
      (by
        rintro (i | α) w hw w' hw'
        · have q1 : w = p := hw
          have q2 : w' = p := hw'
          rw [q1, q2, dist_self]; linarith
        · simp only [Q] at hw hw'
          split_ifs at hw hw' with h
          · have := hP α w hw w' hw'
            linarith
          · have q1 : w = p := hw
            have q2 : w' = p := hw'
            rw [q1, q2, dist_self]; linarith)
      (by linarith)
      (fun w w' => by have := hD w w'; linarith)
      (by
        intro m y y'
        by_cases h : m = n
        · subst h
          have := hD (F m y) (F m y')
          linarith
        · rw [hFo m y h, hFo m y' h, dist_self]
          have := h1 m
          linarith)
      (by
        intro m m' y y' hmm
        by_cases h : m = n
        · have h' : m' ≠ n := fun h' => hmm (h.trans h'.symm)
          rw [hFo m' y' h', dist_comm]
          have := hFp m y
          linarith
        · rw [hFo m y h]
          have := hFp m' y'
          linarith)
    exact absurd ((he e').trans he') (not_le.2 ht2)

theorem main : H1 → H2 → type_of% @OMA.S_mo_434611.main := by
  intro h1 h2 X Y _ _ _ _ hX hXY
  by_contra hY
  by_cases hb : ∃ C : ℝ, ∀ y y' : Y, dist y y' ≤ C
  · by_cases hr : ∃ (A S : Type) (D R : ℝ) (p : Y) (P : A → Set Y) (s : S → Y),
      3 * D / 4 ≤ R ∧ R < D ∧ (∀ y y' : Y, dist y y' ≤ D) ∧
      (∀ y, dist p y ≤ R ∨ ∃ α, y ∈ P α) ∧
      (∀ α, ∀ y ∈ P α, ∀ y' ∈ P α, dist y y' ≤ D / 2) ∧
      (∀ i j, i ≠ j → R < dist (s i) (s j)) ∧
      (∀ (M : ℕ) (g : Fin M ⊕ A → Option S), ∀ r < D, ∃ i j,
        (∀ b, g b ≠ some i) ∧ (∀ b, g b ≠ some j) ∧ r < dist (s i) (s j))
    · obtain ⟨A, S, D, R, p, P, s, a1, a2, a3, a4, a5, a6, a7⟩ := hr
      obtain ⟨Z, mZ, cZ, hx, hy⟩ :=
        rich_witness X Y hY A S D R p P s a1 a2 a3 a4 a5 a6 a7
      exact hy (hXY Z hx)
    · obtain ⟨Z, mZ, cZ, hx, hy⟩ := h2 X Y hX hb hY hr
      exact hy (hXY Z hx)
  · obtain ⟨Z, mZ, cZ, hZ, hy⟩ := h1 Y hb
    exact hy (hXY Z (achieves_unbounded X Z hZ))

end OMA.R_mo_434611_R1
