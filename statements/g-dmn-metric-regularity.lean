import Mathlib

/-!
# Metric regularity versus strong metric regularity of the subdifferential at a minimiser

Source: problem `g-dmn-metric-regularity` of Left to Solve (Ouyang and Milzarek, arXiv:2611.17164;
Drusvyatskiy, Mordukhovich and Nghia, arXiv:1304.7385).

Let `f : ℝⁿ → (-∞, ∞]` be lower semicontinuous, prox-regular and subdifferentially continuous at a
local minimiser `x₀` for the subgradient `0`. Prove (or refute) that if the limiting subdifferential
of `f` is metrically regular at `(x₀, 0)`, then it is strongly metrically regular there.

Encoding (definitions of Rockafellar–Wets, Variational Analysis, and Dontchev–Rockafellar).
`Sp n = EuclideanSpace ℝ (Fin n)` and `f : Sp n → EReal` never takes the value `⊥`.
* Regular (Fréchet) subgradient: `v ∈ ∂̂f(x)` iff `f x` is finite and for every `ε > 0`,
  `f y ≥ f x + ⟪v, y - x⟫ - ε ‖y - x‖` for all `y` near `x`.
* Limiting subgradient: `v ∈ ∂f(x)` iff `f x` is finite and there are `x_k → x` with
  `f x_k → f x` and `v_k ∈ ∂̂f(x_k)` with `v_k → v`.
* Prox-regular at `x₀` for `v₀ ∈ ∂f(x₀)` (RW 13.27): there are `ε > 0`, `ρ ≥ 0` with
  `f x' ≥ f x + ⟪v, x' - x⟫ - (ρ/2) ‖x' - x‖²` whenever `‖x' - x₀‖ < ε`, `‖x - x₀‖ < ε`,
  `v ∈ ∂f(x)`, `‖v - v₀‖ < ε` and `f x < f x₀ + ε` (`f` is lower semicontinuous everywhere here).
* Subdifferentially continuous at `x₀` for `v₀ ∈ ∂f(x₀)` (RW 13.28): `f x_k → f x₀` whenever
  `x_k → x₀`, `v_k → v₀` and `v_k ∈ ∂f(x_k)`.
* A set-valued map `F` is metrically regular at `x₀` for `y₀ ∈ F x₀` if for some `κ > 0` and all `x`
  near `x₀` and `y` near `y₀`, `d(x, F⁻¹ y) ≤ κ d(y, F x)`; distances are extended (`∞` to the
  empty set), as is standard.
* `F` is strongly metrically regular at `x₀` for `y₀` if `F⁻¹` has a Lipschitz single-valued
  localization: there are balls `U` around `x₀`, `V` around `y₀` and a Lipschitz map `s` on `V`
  with `s y₀ = x₀` such that for `y ∈ V` the only `x ∈ U` with `y ∈ F x` is `s y`.
`main` asserts the positive answer; a proof of its negation refutes it.
-/

namespace OMA.S_g_dmn_metric_regularity

open Filter Topology Metric

variable {n : ℕ}

/-- The space `ℝⁿ`. -/
abbrev Sp (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The regular (Fréchet) subdifferential of `f` at `x`. -/
def frechetSubdiff (f : Sp n → EReal) (x : Sp n) : Set (Sp n) :=
  {v | f x ≠ ⊤ ∧ f x ≠ ⊥ ∧ ∀ ε > 0, ∀ᶠ y in 𝓝 x,
    (((f x).toReal + inner ℝ v (y - x) - ε * ‖y - x‖ : ℝ) : EReal) ≤ f y}

/-- The limiting subdifferential of `f` at `x`. -/
def limSubdiff (f : Sp n → EReal) (x : Sp n) : Set (Sp n) :=
  {v | f x ≠ ⊤ ∧ ∃ xs vs : ℕ → Sp n, Tendsto xs atTop (𝓝 x) ∧
    Tendsto (fun k => f (xs k)) atTop (𝓝 (f x)) ∧ (∀ k, vs k ∈ frechetSubdiff f (xs k)) ∧
    Tendsto vs atTop (𝓝 v)}

/-- `f` is prox-regular at `x₀` for `v₀`. -/
def IsProxRegular (f : Sp n → EReal) (x₀ v₀ : Sp n) : Prop :=
  v₀ ∈ limSubdiff f x₀ ∧ ∃ ε > (0 : ℝ), ∃ ρ ≥ (0 : ℝ), ∀ x x' v : Sp n, dist x x₀ < ε →
    dist x' x₀ < ε → v ∈ limSubdiff f x → dist v v₀ < ε → f x < f x₀ + (ε : EReal) →
    (((f x).toReal + inner ℝ v (x' - x) - ρ / 2 * ‖x' - x‖ ^ 2 : ℝ) : EReal) ≤ f x'

/-- `f` is subdifferentially continuous at `x₀` for `v₀`. -/
def IsSubdiffContinuous (f : Sp n → EReal) (x₀ v₀ : Sp n) : Prop :=
  v₀ ∈ limSubdiff f x₀ ∧ ∀ xs vs : ℕ → Sp n, Tendsto xs atTop (𝓝 x₀) → Tendsto vs atTop (𝓝 v₀) →
    (∀ k, vs k ∈ limSubdiff f (xs k)) → Tendsto (fun k => f (xs k)) atTop (𝓝 (f x₀))

/-- The set-valued map `F` is metrically regular at `x₀` for `y₀`. -/
def IsMetricallyRegular (F : Sp n → Set (Sp n)) (x₀ y₀ : Sp n) : Prop :=
  y₀ ∈ F x₀ ∧ ∃ κ : NNReal, 0 < κ ∧ ∃ ε > (0 : ℝ), ∀ x y : Sp n, dist x x₀ < ε → dist y y₀ < ε →
    Metric.infEDist x {x' | y ∈ F x'} ≤ (κ : ENNReal) * Metric.infEDist y (F x)

/-- The set-valued map `F` is strongly metrically regular at `x₀` for `y₀`. -/
def IsStronglyMetricallyRegular (F : Sp n → Set (Sp n)) (x₀ y₀ : Sp n) : Prop :=
  ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ (s : Sp n → Sp n) (L : NNReal),
    LipschitzOnWith L s (ball y₀ b) ∧ s y₀ = x₀ ∧
    ∀ y ∈ ball y₀ b, s y ∈ ball x₀ a ∧ y ∈ F (s y) ∧ ∀ x ∈ ball x₀ a, y ∈ F x → x = s y

/-- At a local minimiser, metric regularity of the limiting subdifferential of a prox-regular,
subdifferentially continuous function implies strong metric regularity. -/
theorem main :
    ∀ (n : ℕ) (f : Sp n → EReal) (x₀ : Sp n), (∀ x, f x ≠ ⊥) → LowerSemicontinuous f →
      f x₀ ≠ ⊤ → IsLocalMin f x₀ → IsProxRegular f x₀ 0 → IsSubdiffContinuous f x₀ 0 →
      IsMetricallyRegular (limSubdiff f) x₀ 0 →
        IsStronglyMetricallyRegular (limSubdiff f) x₀ 0 := by
  sorry

end OMA.S_g_dmn_metric_regularity
