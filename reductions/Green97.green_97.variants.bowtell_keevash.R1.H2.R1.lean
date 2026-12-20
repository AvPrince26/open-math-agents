import OMAReductions.R_Green97_green_97_variants_bowtell_keevash_R1
import Mathlib

/-!
# Counting near-completable greedy toroidal queen histories

Credit: @ihor-sokoliuk

This is a sufficient greedy and absorption input for the lower-bound
direction of Bowtell and Keevash, The n-queens problem, Theorem 1.2
(https://arxiv.org/abs/2109.08083). The exact formulation H1 below is
a proposed interface for formalization. It still requires the substantive
construction and probabilistic estimates.
-/

namespace OMA.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1

open Green97 Filter

/-- On an allowed board, greedy play chooses uniformly from unblocked squares.
A family of legal histories has non-negligible total mass, a lower bound on
the product of available choices, and a completion with few changed rows.
The logarithmic product uses four powers of the remaining fraction at each
step. Its slack and the edit budget can be made arbitrarily small per row. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in toroidalDegrees,
    ∃ t r : ℕ, t ≤ n ∧
      (((n - t : ℕ) : ℝ) + 2 * (r : ℝ)) * Real.log n ≤ δ * n ∧
      ∃ B : Finset (Fin n × Fin n),
      ∃ H : Finset ((Fin t ↪ Fin n) × (Fin t → Fin n)),
        let A (h : (Fin t ↪ Fin n) × (Fin t → Fin n)) (i : Fin t) :=
          B.filter fun x => ∀ j : Fin t, j < i →
            x.1 ≠ h.1 j ∧ x.2 ≠ h.2 j ∧
            (x.2.val : ZMod n) - x.1.val ≠ ((h.2 j).val : ZMod n) - (h.1 j).val ∧
            (x.2.val : ZMod n) + x.1.val ≠ ((h.2 j).val : ZMod n) + (h.1 j).val
        Real.exp (-(δ * n)) ≤ ∑ h ∈ H, ∏ i, ((A h i).card : ℝ)⁻¹ ∧
        ∀ h ∈ H, (∀ i, (h.1 i, h.2 i) ∈ A h i) ∧
          4 * Real.log (n.descFactorial t : ℝ) - 2 * (t : ℝ) * Real.log n - δ * n ≤
            ∑ i, Real.log ((A h i).card : ℝ) ∧
          ∃ σ : Equiv.Perm (Fin n), IsToroidalQueens σ ∧
            (Finset.univ.filter fun i => h.2 i ≠ σ (h.1 i)).card ≤ r

/-- Counting transfer from ordered histories with at most r changed entries.
The omitted n-t rows cost no space in the edit list. -/
def H2 : Prop :=
  ∀ (n t r : ℕ), 0 < n →
    ∀ H : Finset ((Fin t ↪ Fin n) × (Fin t → Fin n)),
      (∀ h ∈ H, ∃ σ : Equiv.Perm (Fin n), IsToroidalQueens σ ∧
        (Finset.univ.filter fun i => h.2 i ≠ σ (h.1 i)).card ≤ r) →
      H.card ≤ numToroidalQueens n * n.descFactorial t * n ^ (2 * r)

/-- Elementary lower bound, obtained by telescoping the logarithmic increments. -/
lemma factorial_lower (n : ℕ) :
    (n : ℝ) * Real.log n - n ≤ Real.log (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      norm_num
    have hpos : (0 : ℝ) < n := by positivity
    have hf : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have step : Real.log (((n : ℝ) + 1) / n) ≤ ((n : ℝ) + 1) / n - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div (by positivity) hpos.ne'] at step
    have mul := mul_le_mul_of_nonneg_right step hpos.le
    rw [sub_mul _ 1, div_mul_cancel₀ _ hpos.ne'] at mul
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Real.log_mul (by positivity) hf.ne']
    linarith

lemma falling_lower {n t : ℕ} (hn : 0 < n) (ht : t ≤ n) :
    (t : ℝ) * Real.log n - n ≤ Real.log (n.descFactorial t : ℝ) := by
  have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmiss : (0 : ℝ) < (n - t).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hd : (0 : ℝ) < n.descFactorial t := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr ht)
  have upper : (n - t).factorial ≤ n ^ (n - t) :=
    (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (Nat.sub_le n t) _)
  have hlog := Real.log_le_log hmiss (Nat.cast_le.mpr upper)
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_sub ht] at hlog
  have hfact := factorial_lower n
  rw [← Nat.factorial_mul_descFactorial ht, Nat.cast_mul, Real.log_mul hmiss.ne' hd.ne'] at hfact
  linarith

/-- A lower bound for total mass and an upper bound on the probability
of any one path imply a lower bound on the number of distinct paths. -/
lemma history_mass {α : Type} {t : ℕ} (H : Finset α) (a : α → Fin t → ℝ) (b L : ℝ)
    (mass : Real.exp (-b) ≤ ∑ h ∈ H, ∏ i, (a h i)⁻¹)
    (good : ∀ h ∈ H, (∀ i, 0 < a h i) ∧ L ≤ ∑ i, Real.log (a h i)) :
    0 < H.card ∧ L - b ≤ Real.log (H.card : ℝ) := by
  have hsum : Real.exp (-b) ≤ H.card * Real.exp (-L) := by
    refine mass.trans ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum ?_
    intro h hh
    obtain ⟨pos, low⟩ := good h hh
    have hi := Real.exp_le_exp.mpr (neg_le_neg low)
    rw [Real.exp_neg, Real.exp_sum] at hi
    rw [Finset.prod_inv_distrib]
    have ex (i) := Real.exp_log (pos i)
    simpa only [ex] using hi
  have hbound : Real.exp (L - b) ≤ H.card := by
    rw [Real.exp_neg L] at hsum
    have he := (le_div_iff₀ (Real.exp_pos L)).mp (by simpa [div_eq_mul_inv] using hsum :
      Real.exp (-b) ≤ (H.card : ℝ) / Real.exp L)
    rw [show L - b = -b + L by ring, Real.exp_add]
    exact he
  have hpos := (Real.exp_pos _).trans_le hbound
  exact ⟨Nat.cast_pos.mp hpos, (Real.le_log_iff_exp_le hpos).mpr hbound⟩

/-- A finite transfer estimate independent of the greedy rule. The 4 in the
branching product becomes 3 after paying for the possible row orders. -/
lemma transfer {n t r T N : ℕ} {b : ℝ} (hn : 0 < n) (ht : t ≤ n) (hN : 0 < N)
    (mass : 4 * Real.log (n.descFactorial t : ℝ) - 2 * (t : ℝ) * Real.log n - b - b ≤
      Real.log (N : ℝ))
    (pack : N ≤ T * n.descFactorial t * n ^ (2 * r)) :
    0 < T ∧
      (n : ℝ) * Real.log n - 3 * n - (((n - t : ℕ) : ℝ) + 2 * (r : ℝ)) * Real.log n -
        2 * b ≤ Real.log (T : ℝ) := by
  have hT : 0 < T := by
    by_contra! hzero
    rw [show T = 0 by omega, zero_mul, zero_mul] at pack
    omega
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd : (0 : ℝ) < n.descFactorial t := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr ht)
  have high := Real.log_le_log (Nat.cast_pos.mpr hN) (Nat.cast_le.mpr pack)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) hd.ne', Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at high
  refine ⟨hT, ?_⟩
  rw [Nat.cast_sub ht]
  linarith [falling_lower hn ht]

/-- Convert a single finite collection of ordered histories. Each factor
of the product is a choice count for one step of that history. -/
lemma finite_lower (packing : H2) {n t r : ℕ} (hn : 0 < n) (ht : t ≤ n) (δ : ℝ)
    (budget : (((n - t : ℕ) : ℝ) + 2 * (r : ℝ)) * Real.log n ≤ δ * n)
    (H : Finset ((Fin t ↪ Fin n) × (Fin t → Fin n)))
    (A : ((Fin t ↪ Fin n) × (Fin t → Fin n)) → Fin t → Finset (Fin n × Fin n))
    (mass : Real.exp (-(δ * n)) ≤ ∑ h ∈ H, ∏ i, ((A h i).card : ℝ)⁻¹)
    (good : ∀ h ∈ H, (∀ i, (h.1 i, h.2 i) ∈ A h i) ∧
      4 * Real.log (n.descFactorial t : ℝ) - 2 * (t : ℝ) * Real.log n - δ * n ≤
        ∑ i, Real.log ((A h i).card : ℝ) ∧
      ∃ σ : Equiv.Perm (Fin n), IsToroidalQueens σ ∧
        (Finset.univ.filter fun i => h.2 i ≠ σ (h.1 i)).card ≤ r) :
    0 < numToroidalQueens n ∧
      -3 - 3 * δ ≤ Real.log (numToroidalQueens n : ℝ) / n - Real.log n := by
  have paths := history_mass H (fun h i => ((A h i).card : ℝ)) (δ * n)
    (4 * Real.log (n.descFactorial t : ℝ) - 2 * (t : ℝ) * Real.log n - δ * n) mass
    (fun h hh => ⟨fun i => Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, (good h hh).1 i⟩),
      (good h hh).2.1⟩)
  have count := packing n t r hn H (fun h hh => (good h hh).2.2)
  obtain ⟨pos, low⟩ := transfer hn ht paths.1 paths.2 count
  refine ⟨pos, ?_⟩
  rw [le_sub_iff_add_le, le_div_iff₀ (Nat.cast_pos.mpr hn)]
  linarith

theorem main : H1 → H2 → OMA.R_Green97_green_97_variants_bowtell_keevash_R1.H2 := by
  intro greedy packing ε hε
  have hpos : ∀ᶠ n : ℕ in toroidalDegrees, 1 ≤ n :=
    Filter.Eventually.filter_mono inf_le_left (eventually_ge_atTop 1)
  filter_upwards [greedy (ε / 3) (by positivity), hpos] with n h hn
  obtain ⟨t, r, ht, budget, B, H, data⟩ := h
  obtain ⟨pos, low⟩ := finite_lower packing hn ht (ε / 3) budget H _ data.1 data.2
  exact ⟨pos, by linarith⟩

end OMA.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1

