import OMAReductions.R_mo_509588_R1_H1_R1
import Mathlib

/-- The projective slope `y / x ∈ P¹(𝔽_r)` of a Pell solution modulo `r`, represented
as `Option (ZMod r)` with `none` for `x ≡ 0 (mod r)`. -/
private noncomputable def pellSlope {d : ℤ} (r : ℕ) (z : Pell.Solution₁ d) :
    Option (ZMod r) :=
  if (z.x : ZMod r) = 0 then none else some ((z.y : ZMod r) / (z.x : ZMod r))

/-- Equal projective slopes modulo `r` force the cross product `x₁ y₂ - x₂ y₁` to vanish
modulo `r`. -/
private lemma cross_eq_zero_of_pellSlope_eq {d : ℤ} {r : ℕ} [Fact r.Prime]
    {u v : Pell.Solution₁ d} (h : pellSlope r u = pellSlope r v) :
    (u.x : ZMod r) * (v.y : ZMod r) - (v.x : ZMod r) * (u.y : ZMod r) = 0 := by
  unfold pellSlope at h
  by_cases hu : (u.x : ZMod r) = 0
  · simp only [hu, ↓reduceIte] at h
    by_cases hv : (v.x : ZMod r) = 0
    · simp [hu, hv]
    · simp [hv] at h
  · simp only [hu, ↓reduceIte] at h
    by_cases hv : (v.x : ZMod r) = 0
    · simp [hv] at h
    · simp only [hv, ↓reduceIte, Option.some.injEq] at h
      have hmul : (u.y : ZMod r) * (v.x : ZMod r) = (v.y : ZMod r) * (u.x : ZMod r) :=
        (div_eq_div_iff hu hv).mp h
      linear_combination -hmul

/-- If `a^u` and `a^(u + i)` have the same projective slope modulo a prime `r`, then
`r ∣ (a^i).y`. -/
private lemma dvd_y_of_pellSlope_eq {d : ℤ} {r : ℕ} [Fact r.Prime]
    (a : Pell.Solution₁ d) {u i : ℕ}
    (h : pellSlope r (a ^ u) = pellSlope r (a ^ (u + i))) :
    (r : ℤ) ∣ (a ^ i).y := by
  have hcross := cross_eq_zero_of_pellSlope_eq h
  let b := a ^ u
  let c := a ^ i
  have hmul : a ^ (u + i) = b * c := pow_add a u i
  rw [hmul] at hcross
  have hdet : b.x * (b * c).y - (b * c).x * b.y = c.y := by
    have hx : (b * c).x = b.x * c.x + d * b.y * c.y := Pell.Solution₁.mul_x b c
    have hy : (b * c).y = b.x * c.y + b.y * c.x := Pell.Solution₁.mul_y b c
    have hb : b.x ^ 2 - d * b.y ^ 2 = 1 := b.prop_x
    rw [hx, hy]
    linear_combination c.y * hb
  have hz : ((c.y : ℤ) : ZMod r) = 0 := by
    have hcast : ((b.x * (b * c).y - (b * c).x * b.y : ℤ) : ZMod r) = 0 := by
      push_cast
      exact hcross
    simpa [hdet] using hcast
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd c.y r).mp hz

theorem OMA.solution : OMA.R_mo_509588_R1_H1_R1.H3 := by
  intro d a j r hr hmin
  haveI : Fact r.Prime := ⟨hr⟩
  by_contra hgt
  have hj : r + 2 ≤ j := by omega
  let f : Fin (r + 2) → Option (ZMod r) := fun k => pellSlope r (a ^ k.val)
  have hcard : Fintype.card (Option (ZMod r)) < Fintype.card (Fin (r + 2)) := by
    simp [Fintype.card_option, ZMod.card]
  obtain ⟨u, v, huv, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hval_ne : u.val ≠ v.val := fun h => huv (Fin.ext h)
  rcases lt_or_gt_of_ne hval_ne with hlt | hlt
  · have hi_pos : 0 < v.val - u.val := by omega
    have hi_lt : v.val - u.val < j := by omega
    have hslope : pellSlope r (a ^ u.val) = pellSlope r (a ^ (u.val + (v.val - u.val))) := by
      simpa [f, Nat.add_sub_cancel' hlt.le] using heq
    exact hmin (v.val - u.val) hi_pos hi_lt (dvd_y_of_pellSlope_eq a hslope)
  · have hi_pos : 0 < u.val - v.val := by omega
    have hi_lt : u.val - v.val < j := by omega
    have hslope : pellSlope r (a ^ v.val) = pellSlope r (a ^ (v.val + (u.val - v.val))) := by
      simpa [f, Nat.add_sub_cancel' hlt.le] using heq.symm
    exact hmin (u.val - v.val) hi_pos hi_lt (dvd_y_of_pellSlope_eq a hslope)
