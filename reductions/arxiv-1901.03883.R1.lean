import OMAStatements.S_arxiv_1901_03883

-- Reduction arxiv-1901.03883.R1 of On power bounded operators with holomorphic eigenvectors, II
-- Credit: @SirMacke
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A positive answer to the polynomially bounded Uchiyama criterion from four steps

* `H1` (operator theory, Bourgain 1984): operators from the disc algebra to a Hilbert space are
  2-summing, so every orbit map `p ↦ p(T) x` is dominated by an `L²(μ)` norm on the circle.
* `H2` (outer functions): the domination and the lower bound at `l` give a bounded operator
  `W : ℓ² → H` with `T W = W S`. Then `X W` is an analytic Toeplitz operator with a symbol `u`,
  and `u` is bounded by `K` and at least `c` in modulus at `l`, with `K` and `c` independent of `l`.
* `H3` (complex analysis in the disc, no operators): a Carleson type gluing of such symbols.
* `H4` (sign averaging and the Toeplitz corona theorem with countably many generators): the glued
  symbols force `X` to be onto.

`main` assembles the steps and turns the bijection `X` into the similarity.

The steps are hypotheses here. Informal ideas for them:
* `H2`: drop the singular part of `μ`, let `w` be the density, take `ψ` outer with
  `|ψ|⁻² = 1 + w` on the circle and put `u = ψ · X x`, where `x` attains the lower bound at `l`.
  Jensen's inequality gives `|ψ(l)|² ≥ const · (1 - |l|)`.
* `H3`: a stopping time construction of Carleson boxes, starting a new box when the current symbol
  is small on a whole top half or when the sum of the kernels of earlier boxes exceeds a constant.
  Jones type functions attached to the boxes are the `φ j`. The zeros left over form a finite union
  of interpolating sequences and are treated by a second family.
* `H4`: averaging `‖∑ ± φ j (T)‖ ≤ C` over signs bounds `‖X† g‖²` below by a multiple of
  `∑ ‖(Toeplitz operator of φ j · u j)† g‖²`.
-/

namespace OMA.R_arxiv_1901_03883_R1

open OMA.S_arxiv_1901_03883 MeasureTheory

/-- Bourgain's domination theorem for polynomially bounded operators on a Hilbert space. -/
def H1 : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H),
    PolyBounded T →
    ∃ K : ℝ, 0 < K ∧ ∀ x : H, ∃ μ : Measure ℂ, μ Set.univ ≤ 1 ∧
      μ (Metric.sphere (0 : ℂ) 1)ᶜ = 0 ∧
      ∀ p : Polynomial ℂ,
        ‖Polynomial.aeval T p x‖ ^ 2 ≤ K * ‖x‖ ^ 2 * ∫ z, ‖p.eval z‖ ^ 2 ∂μ

/-- Local multipliers: `W` intertwines the shift with `T`, and the symbol of `X W` is bounded on
the disc and bounded below at the prescribed point, uniformly in that point. -/
def H2 : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (X : H →L[ℂ] lp (fun _ : ℕ => ℂ) 2),
    Function.Injective X → ShiftIntertwines T X →
    (∃ K : ℝ, 0 < K ∧ ∀ x : H, ∃ μ : Measure ℂ, μ Set.univ ≤ 1 ∧
      μ (Metric.sphere (0 : ℂ) 1)ᶜ = 0 ∧
      ∀ p : Polynomial ℂ,
        ‖Polynomial.aeval T p x‖ ^ 2 ≤ K * ‖x‖ ^ 2 * ∫ z, ‖p.eval z‖ ^ 2 ∂μ) →
    (∃ c : ℝ, 0 < c ∧ ∀ l : ℂ, ‖l‖ < 1 → ∃ x : H, ‖x‖ ≤ 1 ∧
      c / Real.sqrt (1 - ‖l‖ ^ 2) ≤ ‖∑' n : ℕ, X x n * l ^ n‖) →
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ l : ℂ, ‖l‖ < 1 →
      ∃ W : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] H, ‖W‖ ≤ K ∧
        (∀ v w : lp (fun _ : ℕ => ℂ) 2, w 0 = 0 → (∀ n : ℕ, w (n + 1) = v n) → W w = T (W v)) ∧
        DifferentiableOn ℂ
          (fun z : ℂ => ∑' n : ℕ, X (W (lp.single 2 0 (1 : ℂ))) n * z ^ n) (Metric.ball 0 1) ∧
        (∀ z : ℂ, ‖z‖ < 1 → ‖∑' n : ℕ, X (W (lp.single 2 0 (1 : ℂ))) n * z ^ n‖ ≤ K) ∧
        c ≤ ‖∑' n : ℕ, X (W (lp.single 2 0 (1 : ℂ))) n * l ^ n‖

/-- Gluing of bounded analytic functions, each large at one prescribed point of the disc. -/
def H3 : Prop :=
  ∀ (u : ℂ → ℂ → ℂ) (K c : ℝ), 0 < K → 0 < c →
    (∀ l : ℂ, ‖l‖ < 1 → DifferentiableOn ℂ (u l) (Metric.ball 0 1) ∧
      (∀ z : ℂ, ‖z‖ < 1 → ‖u l z‖ ≤ K) ∧ c ≤ ‖u l l‖) →
    ∃ (d : ℝ) (a : ℕ → ℂ) (φ : ℕ → ℂ → ℂ), 0 < d ∧ (∀ j, ‖a j‖ < 1) ∧
      (∀ j, DifferentiableOn ℂ (φ j) (Metric.ball 0 1)) ∧
      ∀ z : ℂ, ‖z‖ < 1 → Summable (fun j => ‖φ j z‖) ∧ ∑' j, ‖φ j z‖ ≤ 1 ∧
        d ≤ ∑' j, ‖φ j z * u (a j) z‖ ^ 2

/-- Sign averaging and the Toeplitz corona theorem: glued symbols make `X` surjective. -/
def H4 : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (X : H →L[ℂ] lp (fun _ : ℕ => ℂ) 2),
    PolyBounded T → ShiftIntertwines T X →
    ∀ (K d : ℝ) (W : ℕ → lp (fun _ : ℕ => ℂ) 2 →L[ℂ] H) (φ : ℕ → ℂ → ℂ), 0 < d →
      (∀ j, ‖W j‖ ≤ K) →
      (∀ j, ∀ v w : lp (fun _ : ℕ => ℂ) 2,
        w 0 = 0 → (∀ n : ℕ, w (n + 1) = v n) → W j w = T (W j v)) →
      (∀ j, DifferentiableOn ℂ (φ j) (Metric.ball 0 1)) →
      (∀ z : ℂ, ‖z‖ < 1 → Summable (fun j => ‖φ j z‖) ∧ ∑' j, ‖φ j z‖ ≤ 1 ∧
        d ≤ ∑' j, ‖φ j z * ∑' n : ℕ, X (W j (lp.single 2 0 (1 : ℂ))) n * z ^ n‖ ^ 2) →
      Function.Surjective X

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_1901_03883.main := by
  intro h1 h2 h3 h4 H _ _ _ T X hT hinj _ hX hlow
  obtain ⟨K, c, hK, hc, hW⟩ := h2 H T X hinj hX (h1 H T hT) hlow
  choose! W hWn hWT hWd hWb hWc using hW
  obtain ⟨d, a, φ, hd, ha, hφ, hsum⟩ :=
    h3 (fun l z => ∑' n : ℕ, X (W l (lp.single 2 0 (1 : ℂ))) n * z ^ n) K c hK hc
      (fun l hl => ⟨hWd l hl, hWb l hl, hWc l hl⟩)
  have hsurj : Function.Surjective X :=
    h4 H T X hT hX K d (fun j => W (a j)) φ hd (fun j => hWn _ (ha j))
      (fun j => hWT _ (ha j)) hφ hsum
  refine ⟨ContinuousLinearEquiv.ofBijective X (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsurj), fun x => ?_⟩
  simpa using hX x

end OMA.R_arxiv_1901_03883_R1
