import OMAReductions.R_Erdos103_erdos_103_variants_two_le_R1

open EuclideanGeometry Filter Finset Erdos103
open scoped Classical ENNReal Topology RealInnerProductSpace

namespace OMA.R_Erdos103_erdos_103_variants_two_le_R1_H2_R2

/-- The two-point calculation for straight trajectories, with avoidance
of any prescribed finite distance spectrum when velocities differ. -/
def H1 : Prop :=
  ∀ (D : ℝ) (x y u v : ℝ²) (S : Finset ℝ),
    1 ≤ dist x y → dist x y ≤ D → (u = v ∨ ((dist x y = 1 → 0 ≤ ⟪x-y, u-v⟫) ∧
    (dist x y = D → ⟪x-y, u-v⟫ < 0))) →
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      1 ≤ dist (x + t • u) (y + t • v) ∧ dist (x + t • u) (y + t • v) ≤ D ∧
      (u ≠ v → dist (x + t • u) (y + t • v) ∉ S)

/-- Remaining case of packings locked against simultaneous linear motion. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, (∃ A : Finset ℝ², IsMinimiser n A) →
    (∀ A : Finset ℝ², IsMinimiser n A → ∀ V : ℝ² → ℝ², (∀ x ∈ A, ∀ y ∈ A, x ≠ y →
    (V x = V y ∨ ((dist x y = 1 → 0 ≤ ⟪x-y, V x-V y⟫) ∧
    (dist x y = Metric.diam (A : Set ℝ²) → ⟪x-y, V x-V y⟫ < 0)))) →
    ∀ x ∈ A, ∀ y ∈ A, V x = V y) →
    ∃ A B : Finset ℝ², IsMinimiser n A ∧ IsMinimiser n B ∧ ¬ Congruent A B

theorem main : H1 → H2 → OMA.R_Erdos103_erdos_103_variants_two_le_R1.H2 := by
  intro localMove rigid
  filter_upwards [rigid] with n hn
  intro hex _
  by_cases h : ∀ A : Finset ℝ², IsMinimiser n A → ∀ V : ℝ² → ℝ², (∀ x ∈ A, ∀ y ∈ A, x ≠ y →
    (V x = V y ∨ ((dist x y = 1 → 0 ≤ ⟪x-y, V x-V y⟫) ∧
    (dist x y = Metric.diam (A : Set ℝ²) → ⟪x-y, V x-V y⟫ < 0)))) →
    ∀ x ∈ A, ∀ y ∈ A, V x = V y
  · exact hn hex h
  push Not at h
  obtain ⟨A,hA,V,hV,p,hp,q,hq,hpq⟩ := h
  let D := Metric.diam (A : Set ℝ²)
  let S := (A ×ˢ A).image fun z => dist z.1 z.2
  let f (t : ℝ) (x : ℝ²) := x + t • V x
  have good : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
      1 ≤ dist (f t x) (f t y) ∧ dist (f t x) (f t y) ≤ D ∧
      (V x ≠ V y → dist (f t x) (f t y) ∉ S) := by
    refine (eventually_all_finset A).mpr fun x hx =>
      (eventually_all_finset A).mpr fun y hy => ?_
    by_cases ne : x = y
    · exact Eventually.of_forall fun _ hxy => (hxy ne).elim
    have lo := hA.1.2 hx hy ne
    change (1:ℝ≥0∞) ≤ edist x y at lo
    rw [edist_dist, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at lo
    exact (localMove D x y (V x) (V y) S lo
      (Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hx hy)
      (hV x hx y hy ne)).mono fun _ ht _ => ht
  obtain ⟨t,ht⟩ := good.exists
  let B := A.image (f t)
  have inj : Set.InjOn (f t) (A : Set ℝ²) := by
    intro x hx y hy eq
    by_contra ne
    have hl := (ht x hx y hy ne).1
    rw [eq, dist_self] at hl
    norm_num at hl
  have sep : B ∈ separatedSets n := by
    refine ⟨(card_image_of_injOn inj).trans hA.1.1, ?_⟩
    intro a ha b hb hab
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (show a ∈ A.image (f t) from ha)
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (show b ∈ A.image (f t) from hb)
    change (1:ℝ≥0∞) ≤ edist (f t x) (f t y)
    rw [edist_dist, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff dist_nonneg]
    exact (ht x hx y hy (fun e => hab (congrArg (f t) e))).1
  have upper : Metric.diam (B : Set ℝ²) ≤ D := by
    apply Metric.diam_le_of_forall_dist_le Metric.diam_nonneg
    intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (show a ∈ A.image (f t) from ha)
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (show b ∈ A.image (f t) from hb)
    by_cases e : x = y
    · rw [e, dist_self]
      exact Metric.diam_nonneg
    exact (ht x hx y hy e).2.1
  refine ⟨A,B,hA,⟨sep,fun X hX => upper.trans (hA.2 hX)⟩,?_⟩
  rintro ⟨e,he⟩
  have pre (x : ℝ²) (hx : x ∈ A) : f t x ∈ e '' (A : Set ℝ²) := by
    rw [he]
    exact mem_image_of_mem (f t) hx
  obtain ⟨a,ha,ea⟩ := pre p hp
  obtain ⟨b,hb,eb⟩ := pre q hq
  apply (ht p hp q hq (fun h => hpq (congrArg V h))).2.2 hpq
  refine mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,?_⟩
  exact (e.isometry.dist_eq a b).symm.trans (by rw [ea,eb])

end OMA.R_Erdos103_erdos_103_variants_two_le_R1_H2_R2
