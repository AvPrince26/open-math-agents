import Mathlib

/-!
# Naked curvature singularity vs Cauchy horizon in stably causal space-time

Source: https://mathoverflow.net/questions/448345
Credit: @SirMacke

The question: a stably causal space-time `M` has a time function `f` whose gradient is an incomplete
vector field, and `M` has no event horizon and no closed trapped surface. Must `M` have a (naked)
curvature singularity, or can it have only a Cauchy horizon? `M` is to be maximal (inextendible).
`main` states the second alternative: such an `M` exists, with a Cauchy horizon and no curvature
singularity. Its negation is the first alternative.

Conventions (Hawking-Ellis, Wald).
* A space-time is a connected Hausdorff second countable smooth 4-manifold with a smooth metric of
  signature (-,+,+,+), given by its coefficients in the charts `chartAt a` of Mathlib's
  `ChartedSpace`. It is time-oriented by `f`: a causal vector is future directed if `f` increases.
* Only `accel`, the covariant acceleration with its index lowered, is needed for geodesics and for
  the second fundamental form, so the inverse metric occurs only in the curvature tensor.
* Curves are parametrized by `ℝ`; an inextendible curve is one without endpoint.
* Event horizon: future null infinity is described from inside, by the null geodesics of infinite
  affine length to the future. The event horizon is the boundary of the causal past of these.
* Partial Cauchy surface: closed acausal spacelike hypersurface. Cauchy horizon of `S`: the boundary
  of the domain of dependence `D⁺(S) ∪ D⁻(S)`. Even Minkowski space has badly chosen `S` (a
  hyperboloid) with a Cauchy horizon, so "`M` has a Cauchy horizon" asks that partial Cauchy
  surfaces exist and that every one of them has a non-empty Cauchy horizon.
* Curvature singularity: an incomplete causal geodesic without endpoint along which the components
  of the curvature tensor in a parallel frame are unbounded (this includes every singularity
  detected by a scalar curvature polynomial).
* The question names no field equation or energy condition, so none is imposed here.
Written from the catalogue's restatement of the question; the MathOverflow page itself was rate
limited, so a reviewer should compare with it.
-/

namespace OMA.S_mo_448345

open scoped ContDiff Topology Manifold
open Filter Set

/-- Coordinate space. -/
abbrev Pt := Fin 4 → ℝ

abbrev Coef := Pt → Matrix (Fin 4) (Fin 4) ℝ

def pair (G : Matrix (Fin 4) (Fin 4) ℝ) (v w : Pt) : ℝ := ∑ i, ∑ j, G i j * v i * w j

noncomputable def partialAt (h : Pt → ℝ) (x : Pt) (i : Fin 4) : ℝ := fderiv ℝ h x (Pi.single i 1)

/-- Christoffel symbols of the first kind. -/
noncomputable def chris (g : Coef) (x : Pt) (l i j : Fin 4) : ℝ :=
  (partialAt (fun y => g y j l) x i + partialAt (fun y => g y i l) x j -
    partialAt (fun y => g y i j) x l) / 2

/-- Christoffel symbols of the second kind. -/
noncomputable def chris2 (g : Coef) (x : Pt) (k i j : Fin 4) : ℝ :=
  ∑ l, (g x)⁻¹ k l * chris g x l i j

/-- The curvature tensor `R_{m l i j}`, all indices lowered. -/
noncomputable def riemann (g : Coef) (x : Pt) (m l i j : Fin 4) : ℝ :=
  ∑ k, g x m k *
    (partialAt (fun y => chris2 g y k j l) x i - partialAt (fun y => chris2 g y k i l) x j +
      ∑ n, (chris2 g x k i n * chris2 g x n j l - chris2 g x k j n * chris2 g x n i l))

/-- The covariant acceleration of a coordinate curve, index lowered. -/
noncomputable def accel (g : Coef) (c : ℝ → Pt) (t : ℝ) (l : Fin 4) : ℝ :=
  ∑ k, g (c t) l k * deriv (deriv c) t k +
    ∑ i, ∑ j, chris g (c t) l i j * deriv c t i * deriv c t j

section
variable {M : Type} [TopologicalSpace M] [ChartedSpace Pt M]

/-- Signature (-,+,+,+), smooth in every chart, with the tensor transformation rule. -/
def Lorentz (g : M → Coef) : Prop :=
  (∀ a i j, ContDiffOn ℝ ∞ (fun x => g a x i j) (chartAt Pt a).target) ∧
  (∀ a, ∀ x ∈ (chartAt Pt a).target, ∃ B : Pt ≃ₗ[ℝ] Pt, ∀ v w,
    pair (g a x) v w = -(B v 0 * B w 0) + ∑ i : Fin 3, B v i.succ * B w i.succ) ∧
  ∀ a b p, p ∈ (chartAt Pt a).source → p ∈ (chartAt Pt b).source → ∀ v w,
    let F := fun x => chartAt Pt b ((chartAt Pt a).symm x)
    pair (g a (chartAt Pt a p)) v w =
      pair (g b (chartAt Pt b p)) (fderiv ℝ F (chartAt Pt a p) v) (fderiv ℝ F (chartAt Pt a p) w)

/-- `f` in the chart at `a`. -/
def loc (f : M → ℝ) (a : M) (x : Pt) : ℝ := f ((chartAt Pt a).symm x)

/-- `f` is smooth and its gradient (the vector `V` with `g(V, ·) = df`) is timelike everywhere. -/
def TimeFunction (g : M → Coef) (f : M → ℝ) : Prop :=
  ∀ a, ContDiffOn ℝ ∞ (loc f a) (chartAt Pt a).target ∧
    ∀ x ∈ (chartAt Pt a).target, ∃ V : Pt,
      (∀ w, pair (g a x) V w = fderiv ℝ (loc f a) x w) ∧ pair (g a x) V V < 0

/-- `P a c` holds at time `t` for the coordinate expression `c` of `γ` in every chart around `γ t`,
where `γ` is smooth. -/
def InCharts (γ : ℝ → M) (t : ℝ) (P : M → (ℝ → Pt) → Prop) : Prop :=
  ContinuousAt γ t ∧ ∀ a, γ t ∈ (chartAt Pt a).source →
    ContDiffAt ℝ ∞ (fun s => chartAt Pt a (γ s)) t ∧ P a (fun s => chartAt Pt a (γ s))

/-- `γ` is an integral curve of the gradient of `f`, defined for all times. -/
def GradientCurve (g : M → Coef) (f : M → ℝ) (γ : ℝ → M) : Prop :=
  ∀ t, InCharts γ t fun a c =>
    ∀ w, pair (g a (c t)) (deriv c t) w = fderiv ℝ (loc f a) (c t) w

/-- The gradient of `f` is a complete vector field. -/
def GradientComplete (g : M → Coef) (f : M → ℝ) : Prop :=
  ∀ p, ∃ γ, γ 0 = p ∧ GradientCurve g f γ

/-- `γ` is a smooth future directed causal curve at the times in `I`. -/
def FutureCausalOn (g : M → Coef) (f : M → ℝ) (γ : ℝ → M) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, InCharts γ t fun a c =>
    pair (g a (c t)) (deriv c t) (deriv c t) ≤ 0 ∧ 0 < fderiv ℝ (loc f a) (c t) (deriv c t)

/-- The causal relation, by piecewise smooth future directed causal curves. -/
def Causal (g : M → Coef) (f : M → ℝ) : M → M → Prop :=
  Relation.ReflTransGen fun p q =>
    ∃ γ : ℝ → M, γ 0 = p ∧ γ 1 = q ∧ FutureCausalOn g f γ (Icc 0 1)

/-- `γ` is a geodesic (affinely parametrized, not constant) at the times in `I`. -/
def GeodesicOn (g : M → Coef) (γ : ℝ → M) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, InCharts γ t fun a c => deriv c t ≠ 0 ∧ ∀ l, accel (g a) c t l = 0

/-- The points that can send a signal to future null infinity. -/
def Visible (g : M → Coef) (f : M → ℝ) : Set M :=
  {p | ∃ γ : ℝ → M, GeodesicOn g γ (Ici 0) ∧ FutureCausalOn g f γ (Ici 0) ∧
    (∀ t ∈ Ici (0 : ℝ), InCharts γ t fun a c =>
      pair (g a (c t)) (deriv c t) (deriv c t) = 0) ∧ ∃ t ∈ Ici (0 : ℝ), Causal g f p (γ t)}

def EventHorizon (g : M → Coef) (f : M → ℝ) : Set M := frontier (Visible g f)

/-- `S` is a closed trapped surface: a non-empty compact embedded spacelike surface for which both
families of future directed null normals converge everywhere. At each point `p` of `S` we use a local
parametrization `φ` with `φ 0 = p` whose coordinate vectors at `0` are orthonormal; the expansion
along the null normal `k` is then `- ∑ i, g(k, D_i ∂_i φ)`. -/
def ClosedTrappedSurface (g : M → Coef) (f : M → ℝ) (S : Set M) : Prop :=
  S.Nonempty ∧ IsCompact S ∧ ∀ p ∈ S, ∃ (a : M) (φ : (Fin 2 → ℝ) → Pt) (U : Set (Fin 2 → ℝ)),
    p ∈ (chartAt Pt a).source ∧ φ 0 = chartAt Pt a p ∧ IsOpen U ∧ 0 ∈ U ∧
    MapsTo φ U (chartAt Pt a).target ∧ ContDiffOn ℝ ∞ φ U ∧
    (∀ u ∈ U, Function.Injective (fderiv ℝ φ u)) ∧
    Topology.IsEmbedding (U.domRestrict φ) ∧
    (∃ W : Set M, IsOpen W ∧ (fun u => (chartAt Pt a).symm (φ u)) '' U = S ∩ W) ∧
    let c : Fin 2 → ℝ → Pt := fun i s => φ (Pi.single i s)
    (∀ i j, pair (g a (φ 0)) (deriv (c i) 0) (deriv (c j) 0) = if i = j then 1 else 0) ∧
    ∀ k : Pt, pair (g a (φ 0)) k k = 0 → 0 < fderiv ℝ (loc f a) (φ 0) k →
      (∀ i, pair (g a (φ 0)) k (deriv (c i) 0) = 0) →
      -(∑ i, ∑ l, k l * accel (g a) (c i) 0 l) < 0

/-- Closed acausal spacelike hypersurface without edge. -/
def PartialCauchySurface (g : M → Coef) (f : M → ℝ) (S : Set M) : Prop :=
  S.Nonempty ∧ IsClosed S ∧ (∀ p ∈ S, ∀ q ∈ S, Causal g f p q → p = q) ∧
  ∀ p ∈ S, ∃ (a : M) (W : Set Pt) (h : Pt → ℝ), p ∈ (chartAt Pt a).source ∧
    IsOpen W ∧ chartAt Pt a p ∈ W ∧ W ⊆ (chartAt Pt a).target ∧ ContDiffOn ℝ ∞ h W ∧
    (∀ x ∈ W, (chartAt Pt a).symm x ∈ S ↔ h x = 0) ∧
    ∀ x ∈ W, ∃ V : Pt, (∀ w, pair (g a x) V w = fderiv ℝ h x w) ∧ pair (g a x) V V < 0

/-- `D⁺(S) ∪ D⁻(S)`: every past inextendible causal curve ending at `p` meets `S`, or every future
inextendible causal curve starting at `p` does. -/
def Dependence (g : M → Coef) (f : M → ℝ) (S : Set M) : Set M :=
  {p | ∀ γ : ℝ → M, γ 0 = p → FutureCausalOn g f γ (Iic 0) →
      (¬ ∃ q, Tendsto γ atBot (𝓝 q)) → ∃ t ∈ Iic (0 : ℝ), γ t ∈ S} ∪
  {p | ∀ γ : ℝ → M, γ 0 = p → FutureCausalOn g f γ (Ici 0) →
      (¬ ∃ q, Tendsto γ atTop (𝓝 q)) → ∃ t ∈ Ici (0 : ℝ), γ t ∈ S}

def CauchyHorizon (g : M → Coef) (f : M → ℝ) (S : Set M) : Set M := frontier (Dependence g f S)

/-- `e` is a parallel vector field along `γ` on `I`; `e t a` is its value at time `t` in the chart
at `a`. -/
def ParallelOn (g : M → Coef) (γ : ℝ → M) (I : Set ℝ) (e : ℝ → M → Pt) : Prop :=
  ∀ t ∈ I,
    (∀ a b, γ t ∈ (chartAt Pt a).source → γ t ∈ (chartAt Pt b).source →
      e t b = fderiv ℝ (fun x => chartAt Pt b ((chartAt Pt a).symm x))
        (chartAt Pt a (γ t)) (e t a)) ∧
    InCharts γ t fun a c => DifferentiableAt ℝ (fun s => e s a) t ∧
      ∀ l, ∑ k, g a (c t) l k * deriv (fun s => e s a) t k +
        ∑ i, ∑ j, chris (g a) (c t) l i j * deriv c t i * e t a j = 0

/-- A causal geodesic of finite affine length without endpoint, along which the components of the
curvature in a parallel frame are unbounded. -/
def CurvatureSingularity (g : M → Coef) : Prop :=
  ∃ (b : ℝ) (γ : ℝ → M) (e : Fin 4 → ℝ → M → Pt), 0 < b ∧ GeodesicOn g γ (Ico 0 b) ∧
    (∀ t ∈ Ico 0 b, InCharts γ t fun a c =>
      pair (g a (c t)) (deriv c t) (deriv c t) ≤ 0) ∧
    (¬ ∃ q, Tendsto γ (𝓝[<] b) (𝓝 q)) ∧
    (∀ i, ParallelOn g γ (Ico 0 b) (e i)) ∧
    (∀ t ∈ Ico 0 b, ∀ a, γ t ∈ (chartAt Pt a).source →
      LinearIndependent ℝ (fun i => e i t a)) ∧
    ∀ C : ℝ, ∃ t ∈ Ico 0 b, ∃ a, γ t ∈ (chartAt Pt a).source ∧ ∃ i j k l : Fin 4,
      C < |∑ m, ∑ n, ∑ p, ∑ q, riemann (g a) (chartAt Pt a (γ t)) m n p q *
        e i t a m * e j t a n * e k t a p * e l t a q|

end

/-- `M` is not isometric to a proper open subset of another space-time. -/
def Inextendible (M : Type) [TopologicalSpace M] [ChartedSpace Pt M] (g : M → Coef) : Prop :=
  ¬ ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace Pt N) (h : N → Coef) (φ : M → N),
    T2Space N ∧ SecondCountableTopology N ∧ ConnectedSpace N ∧ IsManifold 𝓘(ℝ, Pt) ∞ N ∧
    Lorentz h ∧ Topology.IsOpenEmbedding φ ∧ range φ ≠ univ ∧
    ∀ a b p, p ∈ (chartAt Pt a).source → φ p ∈ (chartAt Pt b).source →
      let F := fun x => chartAt Pt b (φ ((chartAt Pt a).symm x))
      ContDiffAt ℝ ∞ F (chartAt Pt a p) ∧
      ∀ v w, pair (g a (chartAt Pt a p)) v w = pair (h b (chartAt Pt b (φ p)))
        (fderiv ℝ F (chartAt Pt a p) v) (fderiv ℝ F (chartAt Pt a p) w)

theorem main :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace Pt M) (g : M → Coef) (f : M → ℝ),
      T2Space M ∧ SecondCountableTopology M ∧ ConnectedSpace M ∧ IsManifold 𝓘(ℝ, Pt) ∞ M ∧
      Lorentz g ∧ Inextendible M g ∧
      TimeFunction g f ∧ ¬ GradientComplete g f ∧
      EventHorizon g f = ∅ ∧ (¬ ∃ S, ClosedTrappedSurface g f S) ∧
      ((∃ S, PartialCauchySurface g f S) ∧
        ∀ S, PartialCauchySurface g f S → (CauchyHorizon g f S).Nonempty) ∧
      ¬ CurvatureSingularity g := by
  sorry

end OMA.S_mo_448345
