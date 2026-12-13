import OMAReductions.R_Erdos536_erdos_536_R1_H1_R1

open Finset

theorem OMA.solution : OMA.R_Erdos536_erdos_536_R1_H1_R1.H1 := by
  classical
  intro I J S D a b t test
  obtain ⟨i₀, hi₀, _⟩ := test 0 (fun _ _ => ⟨le_rfl, zero_le_one⟩)
  let X := Set.Icc (0 : J → ℝ) 1
  let Y := stdSimplex ℝ S
  let B (m : S → ℝ) (j : J) := ∑ i : S, m i * b i j
  let f (p : J → ℝ) (m : S → ℝ) :=
    ∑ j ∈ D, ((1 - p j) * a j + p j * B m j)
  have cx : Convex ℝ X := convex_Icc _ _
  have cy : Convex ℝ Y := convex_stdSimplex ℝ S
  have left (m : S → ℝ) : ConvexOn ℝ X (fun p => f p m) := by
    refine ⟨cx, ?_⟩
    intro x _ y _ u v _ _ huv
    apply le_of_eq
    simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    linear_combination -a j * huv
  have right (p : J → ℝ) : ConcaveOn ℝ Y (f p) := by
    refine ⟨cy, ?_⟩
    intro x _ y _ u v _ _ huv
    apply le_of_eq
    have mix (j : J) : B (u • x + v • y) j = u * B x j + v * B y j := by
      simp only [B, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intros
      ring
    simp only [f, mix, smul_eq_mul, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    linear_combination (1 - p j) * a j * huv
  obtain ⟨p,hp,m,hm,saddle⟩ := Sion.exists_isSaddlePointOn (f := f)
    (show X.Nonempty from ⟨0, le_rfl, fun _ => zero_le_one⟩) cx isCompact_Icc
    (fun m _ => (show Continuous (fun p => f p m) by unfold f; fun_prop).continuousOn.lowerSemicontinuousOn)
    (fun m _ => (left m).quasiconvexOn) cy
    ⟨_, single_mem_stdSimplex ℝ (⟨i₀,hi₀⟩ : S)⟩ (isCompact_stdSimplex ℝ S)
    (fun p _ => (show Continuous (f p) by unfold f B; fun_prop).continuousOn.upperSemicontinuousOn)
    (fun p _ => (right p).quasiconcaveOn)
  obtain ⟨i,hi,score⟩ := test p (fun j _ => ⟨hp.1 j,hp.2 j⟩)
  let q (j : J) : ℝ := if a j ≤ B m j then 0 else 1
  have hq : q ∈ X := by
    constructor <;> intro j <;> simp [q] <;> split <;> simp
  have win := saddle q hq _ (single_mem_stdSimplex ℝ (⟨i,hi⟩ : S))
  have pure (j : J) : B (Pi.single (⟨i,hi⟩ : S) 1) j = b i j := by
    simp [B, Pi.single_apply, ite_mul]
  let w (k : I) := if h : k ∈ S then m ⟨k,h⟩ else 0
  have avg (j : J) : ∑ k ∈ S, w k * b k j = B m j := by
    rw [← sum_attach]
    change ∑ k : S, w k * b k j = _
    simp [w,B]
  refine ⟨w, fun k hk => by simpa [w,hk] using hm.1 ⟨k,hk⟩, ?_, ?_⟩
  · rw [← sum_attach]
    change ∑ k : S, w k = 1
    simpa [w] using hm.2
  · simp only [f,pure] at win
    refine score.trans (win.trans (le_of_eq (sum_congr rfl ?_)))
    intro j _
    rw [avg]
    unfold q
    split
    · rename_i h
      simp [min_eq_left h]
    · rename_i h
      simp [min_eq_right (le_of_not_ge h)]
