import OMAStatements.S_mo_357708

open OMA.S_mo_357708

namespace OMA

lemma simpleReal : IsSimpleAlg ℝ := by
  refine ⟨inferInstance, ?_⟩
  intro I hI
  by_cases h : ∃ x ∈ I, x ≠ (0 : ℝ)
  · right
    obtain ⟨x, hxI, hx⟩ := h
    apply top_unique
    intro y _
    have hm := hI (y / x) x hxI
    rwa [div_mul_cancel₀ y hx] at hm
  · left
    apply bot_unique
    intro x hx
    rw [Submodule.mem_bot]
    by_contra hn
    exact h ⟨x, hx, hn⟩

def realForm : LinearMap.BilinForm ℝ ℝ :=
  (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (LinearMap.id : ℝ →ₗ[ℝ] ℝ)

lemma realForm_apply (x y : ℝ) : realForm x y = x * y := rfl

lemma innerReal : IsAssocInner (fun x y : ℝ => x * y) realForm := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    simp only [realForm_apply]
    ring
  · intro x hx
    rw [realForm_apply, ← sq]
    exact sq_pos_of_ne_zero hx
  · intro x y z
    simp only [realForm_apply]
    ring

def prodForm : LinearMap.BilinForm ℝ (ℝ × ℝ) :=
  (LinearMap.fst ℝ ℝ ℝ).smulRight (LinearMap.fst ℝ ℝ ℝ) +
  (2 : ℝ) • (LinearMap.snd ℝ ℝ ℝ).smulRight (LinearMap.snd ℝ ℝ ℝ)

lemma prodForm_apply (x y : ℝ × ℝ) :
    prodForm x y = x.1 * y.1 + 2 * (x.2 * y.2) := rfl

lemma innerProd : IsAssocInner (fun x y : ℝ × ℝ => (x.1 * y.1, x.2 * y.2)) prodForm := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    simp only [prodForm_apply]
    ring
  · rintro ⟨x, y⟩ h
    rw [prodForm_apply]
    change 0 < x * x + 2 * (y * y)
    by_cases hx : x = 0
    · have hy : y ≠ 0 := by
        intro hy
        exact h (Prod.ext hx hy)
      rw [hx, zero_mul, zero_add, ← sq]
      exact mul_pos (by norm_num) (sq_pos_of_ne_zero hy)
    · exact add_pos_of_pos_of_nonneg (by simpa only [pow_two] using sq_pos_of_ne_zero hx)
        (mul_nonneg (by norm_num) (mul_self_nonneg y))
  · intro x y z
    simp only [prodForm_apply]
    ring

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_357708.main) := by
  intro h
  obtain ⟨c, _, hc⟩ := h ℝ ℝ OMA.realForm OMA.realForm OMA.simpleReal OMA.simpleReal
    OMA.innerReal OMA.innerReal OMA.prodForm OMA.innerProd
  have h₁ := hc (1, 0) (1, 0)
  have h₂ := hc (0, 1) (0, 1)
  norm_num [OMA.prodForm_apply, OMA.realForm_apply] at h₁ h₂
  linarith
