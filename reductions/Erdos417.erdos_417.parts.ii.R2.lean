import FormalConjectures.ErdosProblems.«417»

/-!
Reduces the extended-nonnegative-real limit statement to finite real limit existence (`H1`)
and uniform real separation strictly above `1` (`H2`), lifting the quotient from `ℝ` to `ENNReal`
via positivity of the denominator for `x ≥ 1`.
-/

namespace OMA.R_Erdos417_erdos_417_parts_ii_R2

open Nat Set Filter
open scoped Topology

/-- Existence of a finite real limit for the ratio `V(x) / V'(x)`. -/
def H1 : Prop :=
  ∃ L : ℝ, Tendsto (fun x : ℝ ↦
    ({ k | k ∈ range totient ∧ (k : ℝ) ≤ x }.ncard : ℝ) /
    ((totient '' { m | 1 ≤ m ∧ (m : ℝ) ≤ x }).ncard : ℝ))
    atTop (𝓝 L)

/-- Uniform eventual lower bound strictly above `1` for the real ratio `V(x) / V'(x)`. -/
def H2 : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x : ℝ in atTop,
    1 + δ ≤ ({ k | k ∈ range totient ∧ (k : ℝ) ≤ x }.ncard : ℝ) /
      ((totient '' { m | 1 ≤ m ∧ (m : ℝ) ≤ x }).ncard : ℝ)

theorem main : H1 → H2 → type_of% @Erdos417.erdos_417.parts.ii := by
  intro h1 h2
  obtain ⟨L, hL⟩ := h1
  obtain ⟨δ, hδ, hlb⟩ := h2
  have h1L : 1 + δ ≤ L := ge_of_tendsto hL hlb
  have hLgt : 1 < L := by linarith
  refine ⟨ENNReal.ofReal L, ?_, ?_⟩
  · rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hLgt
  · have hcont : Tendsto (fun x : ℝ => ENNReal.ofReal
        (({ k | k ∈ range totient ∧ (k : ℝ) ≤ x }.ncard : ℝ) /
        ((totient '' { m | 1 ≤ m ∧ (m : ℝ) ≤ x }).ncard : ℝ)))
        atTop (𝓝 (ENNReal.ofReal L)) :=
      (ENNReal.continuous_ofReal.tendsto L).comp hL
    refine Filter.Tendsto.congr' ?_ hcont
    refine Filter.eventually_atTop.mpr ⟨1, fun x hx => ?_⟩
    have hfin : ({ m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ x }).Finite := by
      refine (Set.finite_Iic ⌊x⌋₊).subset fun m hm => ?_
      exact Nat.le_floor hm.2
    have hne : (totient '' { m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ x }).Nonempty :=
      ⟨totient 1, 1, ⟨le_rfl, by simpa using hx⟩, rfl⟩
    have hpos_nat : 0 < (totient '' { m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ x }).ncard :=
      (Set.ncard_pos (hfin.image totient)).mpr hne
    have hpos : (0 : ℝ) < ((totient '' { m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ x }).ncard : ℝ) := by
      exact_mod_cast hpos_nat
    dsimp only
    rw [ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

end OMA.R_Erdos417_erdos_417_parts_ii_R2
