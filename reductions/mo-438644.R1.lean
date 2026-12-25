import OMAStatements.S_mo_438644

-- Reduction mo-438644.R1 of About infinite loop space and $\Omega$ spectrum
-- Credit: @SirMacke
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_438644_R1

open OMA.S_mo_438644 Topology unitInterval

/-- The identity component is a topological abelian group up to weak equivalence. For every topological abelian monoid
`A` with a CW structure there are a path connected, completely metrizable topological abelian group `G`, locally
`n`-connected for every `n` (small spheres near `0` bound small balls), and a pointed map `A → G` which is bijective on
`π_n` at the base point `0` for every `n ≥ 1`. (Expected proof: the path component `A₀` of `0` is a connected abelian
monoid, hence a generalized Eilenberg-MacLane space. Take `G = ∏_{n ≥ 1} K(π_n(A, 0), n)`, each factor an iterated
classifying group of a discrete group, and send the other components of `A` to `0`.) -/
def H1 : Prop :=
  ∀ (A : Type) [TopologicalSpace A] [T2Space A] [AddCommMonoid A] [ContinuousAdd A]
    [Topology.CWComplex (Set.univ : Set A)],
    ∃ (G : Type) (_ : TopologicalSpace G) (_ : AddCommGroup G),
      PathConnectedSpace G ∧ IsTopologicalAddGroup G ∧ TopologicalSpace.IsCompletelyMetrizableSpace G ∧
      (∀ (n : ℕ), ∀ U ∈ nhds (0 : G), ∃ V ∈ nhds (0 : G),
        ∀ f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, G), (∀ x, f x ∈ V) →
          ∃ g : C(EuclideanSpace ℝ (Fin n), G), (∀ y ∈ Metric.closedBall 0 1, g y ∈ U) ∧ ∀ x, g x.1 = f x) ∧
      ∃ f : C(A, G), f 0 = 0 ∧ ∀ n : ℕ, Function.Bijective (mapPi f 0 (n + 1))

/-- Contractible envelope. Every completely metrizable topological abelian group `G` is a closed subgroup of a completely
metrizable topological abelian group `E` which is locally `n`-connected for every `n` and has a contraction `h` to `0`
through additive maps. (Expected proof: `E` is the group of measurable maps `[0,1] → G` modulo null sets, with
convergence in measure; `G` is embedded as the constant maps, and `h (e, s)` is `e` on `[0,s)` and `0` elsewhere.) -/
def H2 : Prop :=
  ∀ (G : Type) [TopologicalSpace G] [AddCommGroup G],
    IsTopologicalAddGroup G → TopologicalSpace.IsCompletelyMetrizableSpace G →
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : AddCommGroup E),
      IsTopologicalAddGroup E ∧ TopologicalSpace.IsCompletelyMetrizableSpace E ∧
      (∀ (n : ℕ), ∀ U ∈ nhds (0 : E), ∃ V ∈ nhds (0 : E),
        ∀ f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, E), (∀ x, f x ∈ V) →
          ∃ g : C(EuclideanSpace ℝ (Fin n), E), (∀ y ∈ Metric.closedBall 0 1, g y ∈ U) ∧ ∀ x, g x.1 = f x) ∧
      (∃ i : G →+ E, IsClosedEmbedding i) ∧
      ∃ h : C(E × I, E), (∀ a b s, h (a + b, s) = h (a, s) + h (b, s)) ∧ (∀ a, h (a, 0) = 0) ∧ ∀ a, h (a, 1) = a

/-- Lifting to a group from its quotient by a locally `n`-connected closed subgroup. Let `G` be a closed subgroup of `E`,
both completely metrizable topological abelian groups that are locally `n`-connected for every `n`. Then `E ⧸ G` is of
the same kind, and every map `I^m × I → E ⧸ G` which is `0` on `I^m × {0} ∪ ∂I^m × I` lifts to a map to `E` which is `0`
there. (Expected proof: Michael's selection theorem for finite-dimensional domains.) -/
def H3 : Prop :=
  ∀ (G E : Type) [TopologicalSpace G] [AddCommGroup G] [TopologicalSpace E] [AddCommGroup E],
    IsTopologicalAddGroup G → TopologicalSpace.IsCompletelyMetrizableSpace G →
    (∀ (n : ℕ), ∀ U ∈ nhds (0 : G), ∃ V ∈ nhds (0 : G),
        ∀ f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, G), (∀ x, f x ∈ V) →
          ∃ g : C(EuclideanSpace ℝ (Fin n), G), (∀ y ∈ Metric.closedBall 0 1, g y ∈ U) ∧ ∀ x, g x.1 = f x) →
    IsTopologicalAddGroup E → TopologicalSpace.IsCompletelyMetrizableSpace E →
    (∀ (n : ℕ), ∀ U ∈ nhds (0 : E), ∃ V ∈ nhds (0 : E),
        ∀ f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, E), (∀ x, f x ∈ V) →
          ∃ g : C(EuclideanSpace ℝ (Fin n), E), (∀ y ∈ Metric.closedBall 0 1, g y ∈ U) ∧ ∀ x, g x.1 = f x) →
    ∀ i : G →+ E, IsClosedEmbedding i →
      TopologicalSpace.IsCompletelyMetrizableSpace (E ⧸ i.range) ∧
      (∀ (n : ℕ), ∀ U ∈ nhds (0 : E ⧸ i.range), ∃ V ∈ nhds (0 : E ⧸ i.range),
        ∀ f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, E ⧸ i.range), (∀ x, f x ∈ V) →
          ∃ g : C(EuclideanSpace ℝ (Fin n), E ⧸ i.range), (∀ y ∈ Metric.closedBall 0 1, g y ∈ U) ∧ ∀ x, g x.1 = f x) ∧
      ∀ (m : ℕ) (K : C((Fin m → I) × I, E ⧸ i.range)),
        (∀ z, z.2 = 0 ∨ z.1 ∈ Cube.boundary (Fin m) → K z = 0) →
        ∃ L : C((Fin m → I) × I, E), (∀ z, (L z : E ⧸ i.range) = K z) ∧
          ∀ z, z.2 = 0 ∨ z.1 ∈ Cube.boundary (Fin m) → L z = 0

/-! ### Change of base point for homotopy groups, by a collar -/

/-- The collar construction. `F L δ a` is the cube `L`, whose boundary value is `δ 0`, shrunk and surrounded by a collar
running along `δ` from `δ 0` to `δ a`. -/
lemma collar (n : ℕ) (X : Type) [TopologicalSpace X] :
    ∃ F : ((Fin n → I) → X) → (ℝ → X) → ℝ → (Fin n → I) → X,
      (∀ L δ t, F L δ 0 t = L t) ∧
      (∀ L δ a t, 0 ≤ a → t ∈ Cube.boundary (Fin n) → (∀ t ∈ Cube.boundary (Fin n), L t = δ 0) →
        F L δ a t = δ a) ∧
      ∀ (T : Type) [TopologicalSpace T] (L : T → (Fin n → I) → X) (δ : T → ℝ → X) (a : T → ℝ),
        Continuous (fun z : T × (Fin n → I) => L z.1 z.2) → Continuous (fun z : T × ℝ => δ z.1 z.2) →
        Continuous a → (∀ τ, 0 ≤ a τ) → (∀ τ, ∀ t ∈ Cube.boundary (Fin n), L τ t = δ τ 0) →
        Continuous fun z : T × (Fin n → I) => F (L z.1) (δ z.1) (a z.1) z.2 := by
  have hle : ∀ t : Fin n → I, ‖fun i => 2 * (t i : ℝ) - 1‖ ≤ 1 := by
    intro t
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(t i).2.1, (t i).2.2]
  have hbd : ∀ t ∈ Cube.boundary (Fin n), ‖fun i => 2 * (t i : ℝ) - 1‖ = 1 := by
    rintro t ⟨i, hi⟩
    refine le_antisymm (hle t) ?_
    have h1 := norm_le_pi_norm (fun i => 2 * (t i : ℝ) - 1) i
    refine le_trans (le_of_eq ?_) h1
    rcases hi with hi | hi
    · simp [hi]
    · simp [hi]; norm_num
  have hid : ∀ t : Fin n → I,
      (fun i => Set.projIcc (0 : ℝ) 1 zero_le_one ((1 + 0) * ((t i : ℝ) - 1 / 2) + 1 / 2)) = t := by
    intro t
    funext i
    have : (1 + 0) * ((t i : ℝ) - 1 / 2) + 1 / 2 = t i := by ring
    rw [this]
    exact Set.projIcc_val _ _
  refine ⟨fun L δ a t => if (1 + a) * ‖fun i => 2 * (t i : ℝ) - 1‖ ≤ 1 then
        L (fun i => Set.projIcc (0 : ℝ) 1 zero_le_one ((1 + a) * ((t i : ℝ) - 1 / 2) + 1 / 2))
      else δ ((1 + a) * ‖fun i => 2 * (t i : ℝ) - 1‖ - 1), ?_, ?_, ?_⟩
  · intro L δ t
    dsimp only
    rw [if_pos (by linarith [hle t]), hid]
  · intro L δ a t ha ht hL
    dsimp only
    rw [hbd t ht]
    rcases ha.eq_or_lt with h | h
    · subst h
      rw [if_pos (by norm_num), hid, hL t ht]
    · rw [if_neg (by linarith)]
      congr 1
      ring
  intro T _ L δ a hL hδ ha ha0 hb
  have hm : Continuous fun z : T × (Fin n → I) => (1 + a z.1) * ‖fun i => 2 * (z.2 i : ℝ) - 1‖ := by
    fun_prop
  have hc : ∀ i, Continuous fun z : T × (Fin n → I) => (1 + a z.1) * ((z.2 i : ℝ) - 1 / 2) + 1 / 2 := by
    intro i
    fun_prop
  refine Continuous.if_le ?_ ?_ hm continuous_const ?_
  · exact hL.comp (continuous_fst.prodMk (continuous_pi fun i =>
      (continuous_projIcc (h := zero_le_one)).comp (hc i)))
  · exact hδ.comp (continuous_fst.prodMk (hm.sub continuous_const))
  · rintro ⟨τ, t⟩ h
    dsimp only at h ⊢
    rw [h, sub_self]
    apply hb
    have hpos : 0 < 1 + a τ := by linarith [ha0 τ]
    have : ∃ i, 1 ≤ (1 + a τ) * |2 * (t i : ℝ) - 1| := by
      by_contra hcon
      have hcon' : ∀ i, (1 + a τ) * |2 * (t i : ℝ) - 1| < 1 := fun i => not_le.mp fun hi => hcon ⟨i, hi⟩
      have : ‖fun i => 2 * (t i : ℝ) - 1‖ < (1 + a τ)⁻¹ := by
        rw [pi_norm_lt_iff (inv_pos.mpr hpos)]
        intro i
        rw [Real.norm_eq_abs, ← one_div, lt_div_iff₀ hpos]
        linarith [hcon' i]
      have h2 := mul_lt_mul_of_pos_left this hpos
      rw [mul_inv_cancel₀ hpos.ne'] at h2
      exact absurd h h2.ne
    obtain ⟨i, hi⟩ := this
    refine ⟨i, ?_⟩
    rcases le_total 0 (2 * (t i : ℝ) - 1) with h0 | h0
    · right
      rw [abs_of_nonneg h0] at hi
      exact Set.projIcc_of_right_le _ (by nlinarith)
    · left
      rw [abs_of_nonpos h0] at hi
      exact Set.projIcc_of_le_left _ (by nlinarith)

lemma homotopic_of_map {n : ℕ} {X : Type} [TopologicalSpace X] {x : X} {p q : GenLoop (Fin n) X x}
    (h : I × (Fin n → I) → X) (hc : Continuous h) (h0 : ∀ t, h (0, t) = p t) (h1 : ∀ t, h (1, t) = q t)
    (hb : ∀ s, ∀ t ∈ Cube.boundary (Fin n), h (s, t) = x) : GenLoop.Homotopic p q :=
  ⟨{ toFun := h
     continuous_toFun := hc
     map_zero_left := h0
     map_one_left := h1
     prop' := fun s t ht => (hb s t ht).trans (p.2 t ht).symm }⟩

lemma map_of_homotopic {n : ℕ} {X : Type} [TopologicalSpace X] {x : X} {p q : GenLoop (Fin n) X x}
    (h : GenLoop.Homotopic p q) : ∃ J : I × (Fin n → I) → X, Continuous J ∧ (∀ t, J (0, t) = p t) ∧
      (∀ t, J (1, t) = q t) ∧ ∀ s, ∀ t ∈ Cube.boundary (Fin n), J (s, t) = x := by
  obtain ⟨H⟩ := h
  exact ⟨H, H.continuous, H.apply_zero, H.apply_one, fun s t ht => (H.prop' s t ht).trans (p.2 t ht)⟩

/-- Transport of generalized loops along a path `γ`. The loops `p` and `q` are related when a homotopy from `p` to `q`
moves the boundary of the cube along `γ`. -/
lemma transport {n : ℕ} {X : Type} [TopologicalSpace X] {x y : X} (γ : Path x y) :
    ∃ c : GenLoop (Fin n) X x → GenLoop (Fin n) X y,
      (∀ p p', GenLoop.Homotopic p p' → GenLoop.Homotopic (c p) (c p')) ∧
      (∀ p, ∃ K : I × (Fin n → I) → X, Continuous K ∧ (∀ t, K (0, t) = p t) ∧ (∀ t, K (1, t) = c p t) ∧
        ∀ s, ∀ t ∈ Cube.boundary (Fin n), K (s, t) = γ s) ∧
      ∀ (p : GenLoop (Fin n) X x) (q : GenLoop (Fin n) X y) (K : I × (Fin n → I) → X), Continuous K →
        (∀ t, K (0, t) = p t) → (∀ t, K (1, t) = q t) →
        (∀ s, ∀ t ∈ Cube.boundary (Fin n), K (s, t) = γ s) → GenLoop.Homotopic (c p) q := by
  obtain ⟨F, F0, Fb, Fc⟩ := collar n X
  have hγ : Continuous fun z : I × ℝ => γ.extend z.2 := γ.continuous_extend.comp continuous_snd
  have e0 : γ.extend 0 = x := γ.extend_zero
  have e1 : γ.extend 1 = y := γ.extend_one
  have hK : ∀ p : GenLoop (Fin n) X x, Continuous fun z : I × (Fin n → I) => F p γ.extend (z.1 : ℝ) z.2 := by
    intro p
    refine Fc I (fun _ => p) (fun _ => γ.extend) (fun s => (s : ℝ)) (p.1.continuous.comp continuous_snd) hγ
      continuous_subtype_val (fun s => s.2.1) fun _ t ht => ?_
    rw [e0]
    exact p.2 t ht
  have hpb : ∀ p : GenLoop (Fin n) X x, ∀ t ∈ Cube.boundary (Fin n), p t = γ.extend 0 := fun p t ht => by
    rw [e0]
    exact p.2 t ht
  refine ⟨fun p => ⟨⟨fun t => F p γ.extend 1 t, ?_⟩, ?_⟩, ?_, ?_, ?_⟩
  · have := (hK p).comp (Continuous.prodMk_right (1 : I))
    exact this
  · intro t ht
    exact (Fb _ _ _ t zero_le_one ht (hpb p)).trans e1
  · intro p p' h
    obtain ⟨J, Jc, J0, J1, Jb⟩ := map_of_homotopic h
    refine homotopic_of_map (fun z => F (fun t => J (z.1, t)) γ.extend 1 z.2) ?_ ?_ ?_ ?_
    · exact Fc I (fun s t => J (s, t)) (fun _ => γ.extend) (fun _ => 1) Jc hγ continuous_const
        (fun _ => zero_le_one) fun s t ht => (Jb s t ht).trans e0.symm
    · intro t
      have : (fun t => J (0, t)) = p := funext J0
      dsimp only
      rw [this]
      rfl
    · intro t
      have : (fun t => J (1, t)) = p' := funext J1
      dsimp only
      rw [this]
      rfl
    · intro s t ht
      exact (Fb _ _ _ t zero_le_one ht fun t ht => (Jb s t ht).trans e0.symm).trans e1
  · intro p
    refine ⟨fun z => F p γ.extend (z.1 : ℝ) z.2, hK p, ?_, ?_, ?_⟩
    · intro t
      exact F0 _ _ t
    · intro t
      rfl
    · intro s t ht
      exact (Fb _ _ _ t s.2.1 ht (hpb p)).trans (γ.extend_apply s.2)
  · intro p q K Kc K0 K1 Kb
    refine homotopic_of_map
      (fun z => F (fun t => K (z.1, t)) (fun e => γ.extend ((z.1 : ℝ) + e)) (1 - (z.1 : ℝ)) z.2) ?_ ?_ ?_ ?_
    · refine Fc I (fun s t => K (s, t)) (fun s e => γ.extend ((s : ℝ) + e)) (fun s => 1 - (s : ℝ)) Kc ?_ ?_ ?_ ?_
      · exact γ.continuous_extend.comp (by fun_prop)
      · fun_prop
      · exact fun s => sub_nonneg.mpr s.2.2
      · intro s t ht
        rw [Kb s t ht, add_zero]
        exact (γ.extend_apply s.2).symm
    · intro t
      have h1 : (fun t => K (0, t)) = p := funext K0
      have h2 : (fun e : ℝ => γ.extend (((0 : I) : ℝ) + e)) = γ.extend := by
        funext e
        simp
      dsimp only
      rw [h1, h2]
      simp only [Set.Icc.coe_zero, sub_zero]
      rfl
    · intro t
      dsimp only
      simp only [Set.Icc.coe_one, sub_self]
      rw [F0]
      exact K1 t
    · intro s t ht
      refine (Fb _ _ _ t (sub_nonneg.mpr s.2.2) ht fun t ht => ?_).trans ?_
      · rw [Kb s t ht, add_zero]
        exact (γ.extend_apply s.2).symm
      · dsimp only
        rw [add_sub_cancel]
        exact e1

lemma mapPi_injective_iff {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (x : X) (n : ℕ) :
    Function.Injective (mapPi f x n) ↔ ∀ p p' : GenLoop (Fin n) X x,
      GenLoop.Homotopic (mapGenLoop f x n p) (mapGenLoop f x n p') → GenLoop.Homotopic p p' := by
  constructor
  · intro h p p' hp
    have : mapPi f x n (Quotient.mk _ p) = mapPi f x n (Quotient.mk _ p') := Quotient.sound hp
    exact Quotient.exact (h this)
  · intro h q q'
    induction q using Quotient.inductionOn with
    | h p =>
      induction q' using Quotient.inductionOn with
      | h p' => exact fun e => Quotient.sound (h p p' (Quotient.exact e))

lemma mapPi_surjective_iff {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (x : X) (n : ℕ) :
    Function.Surjective (mapPi f x n) ↔ ∀ r : GenLoop (Fin n) Y (f x),
      ∃ p : GenLoop (Fin n) X x, GenLoop.Homotopic (mapGenLoop f x n p) r := by
  constructor
  · intro h r
    obtain ⟨q, hq⟩ := h (Quotient.mk _ r)
    induction q using Quotient.inductionOn with
    | h p => exact ⟨p, Quotient.exact hq⟩
  · intro h q
    induction q using Quotient.inductionOn with
    | h r =>
      obtain ⟨p, hp⟩ := h r
      exact ⟨Quotient.mk _ p, Quotient.sound hp⟩

lemma mapGenLoop_homotopic {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (x : X) (n : ℕ)
    {p p' : GenLoop (Fin n) X x} (h : GenLoop.Homotopic p p') :
    GenLoop.Homotopic (mapGenLoop f x n p) (mapGenLoop f x n p') :=
  ContinuousMap.HomotopicRel.comp_continuousMap h f

/-- Transport along `γ` is bijective on homotopy classes, with inverse the transport along `γ.symm`. -/
lemma transport_equiv {n : ℕ} {X : Type} [TopologicalSpace X] {x y : X} (γ : Path x y) :
    ∃ (c : GenLoop (Fin n) X x → GenLoop (Fin n) X y) (d : GenLoop (Fin n) X y → GenLoop (Fin n) X x),
      (∀ p p', GenLoop.Homotopic p p' → GenLoop.Homotopic (c p) (c p')) ∧
      (∀ p p', GenLoop.Homotopic p p' → GenLoop.Homotopic (d p) (d p')) ∧
      (∀ p, GenLoop.Homotopic (d (c p)) p) ∧ (∀ q, GenLoop.Homotopic (c (d q)) q) ∧
      (∀ p, ∃ K : I × (Fin n → I) → X, Continuous K ∧ (∀ t, K (0, t) = p t) ∧ (∀ t, K (1, t) = c p t) ∧
        ∀ s, ∀ t ∈ Cube.boundary (Fin n), K (s, t) = γ s) ∧
      ∀ (p : GenLoop (Fin n) X x) (q : GenLoop (Fin n) X y) (K : I × (Fin n → I) → X), Continuous K →
        (∀ t, K (0, t) = p t) → (∀ t, K (1, t) = q t) →
        (∀ s, ∀ t ∈ Cube.boundary (Fin n), K (s, t) = γ s) → GenLoop.Homotopic (c p) q := by
  obtain ⟨c, c1, c2, c3⟩ := transport (n := n) γ
  obtain ⟨d, d1, d2, d3⟩ := transport (n := n) γ.symm
  refine ⟨c, d, c1, d1, fun p => ?_, fun q => ?_, c2, c3⟩
  · obtain ⟨K, Kc, K0, K1, Kb⟩ := c2 p
    refine d3 (c p) p (fun z => K (σ z.1, z.2)) (by fun_prop) ?_ ?_ ?_
    · intro t; simp [K1]
    · intro t; simp [K0]
    · intro s t ht; exact Kb (σ s) t ht
  · obtain ⟨K, Kc, K0, K1, Kb⟩ := d2 q
    refine c3 (d q) q (fun z => K (σ z.1, z.2)) (by fun_prop) ?_ ?_ ?_
    · intro t; simp [K1]
    · intro t; simp [K0]
    · intro s t ht
      refine (Kb (σ s) t ht).trans ?_
      simp [Path.symm]

lemma bijective_of_homotopy {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X, Y)}
    (H : f.Homotopy g) (x : X) (n : ℕ) (hf : Function.Bijective (mapPi f x n)) :
    Function.Bijective (mapPi g x n) := by
  obtain ⟨hi, hs⟩ := hf
  rw [mapPi_injective_iff] at hi
  rw [mapPi_surjective_iff] at hs
  let γ : Path (f x) (g x) :=
    { toFun := fun s => H (s, x)
      continuous_toFun := by fun_prop
      source' := H.apply_zero x
      target' := H.apply_one x }
  obtain ⟨c, d, c1, d1, dc, cd, -, c3⟩ := transport_equiv (n := n) γ
  have key : ∀ p : GenLoop (Fin n) X x, GenLoop.Homotopic (c (mapGenLoop f x n p)) (mapGenLoop g x n p) := by
    intro p
    refine c3 _ _ (fun z => H (z.1, p z.2)) ?_ ?_ ?_ ?_
    · exact H.continuous.comp (continuous_fst.prodMk (p.1.continuous.comp continuous_snd))
    · exact fun t => H.apply_zero _
    · exact fun t => H.apply_one _
    · intro s t ht
      exact congrArg (fun u => H (s, u)) (p.2 t ht)
  constructor
  · rw [mapPi_injective_iff]
    intro p p' h
    apply hi
    have h1 : GenLoop.Homotopic (c (mapGenLoop f x n p)) (c (mapGenLoop f x n p')) :=
      ((key p).trans h).trans (key p').symm
    exact ((dc _).symm.trans (d1 _ _ h1)).trans (dc _)
  · rw [mapPi_surjective_iff]
    intro r
    obtain ⟨p, hp⟩ := hs (d r)
    exact ⟨p, ((key p).symm.trans (c1 _ _ hp)).trans (cd r)⟩

lemma bijective_of_joined {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) {x y : X}
    (h : Joined x y) (n : ℕ) (hf : Function.Bijective (mapPi f x n)) : Function.Bijective (mapPi f y n) := by
  obtain ⟨γ⟩ := h
  obtain ⟨hi, hs⟩ := hf
  rw [mapPi_injective_iff] at hi
  rw [mapPi_surjective_iff] at hs
  obtain ⟨c, d, c1, d1, dc, cd, c2, -⟩ := transport_equiv (n := n) γ
  obtain ⟨c', d', c1', d1', dc', cd', -, c3'⟩ := transport_equiv (n := n) (γ.map f.continuous)
  have key : ∀ p : GenLoop (Fin n) X x,
      GenLoop.Homotopic (c' (mapGenLoop f x n p)) (mapGenLoop f y n (c p)) := by
    intro p
    obtain ⟨K, Kc, K0, K1, Kb⟩ := c2 p
    exact c3' _ _ (fun z => f (K z)) (f.continuous.comp Kc) (fun t => congrArg f (K0 t))
      (fun t => congrArg f (K1 t)) fun s t ht => congrArg f (Kb s t ht)
  constructor
  · rw [mapPi_injective_iff]
    intro q q' h
    have h1 : GenLoop.Homotopic (c' (mapGenLoop f x n (d q))) (c' (mapGenLoop f x n (d q'))) :=
      (((key _).trans (mapGenLoop_homotopic f y n (cd q))).trans h).trans
        ((key _).trans (mapGenLoop_homotopic f y n (cd q'))).symm
    have h2 := hi _ _ (((dc' _).symm.trans (d1' _ _ h1)).trans (dc' _))
    exact ((cd q).symm.trans (c1 _ _ h2)).trans (cd q')
  · rw [mapPi_surjective_iff]
    intro r
    obtain ⟨p, hp⟩ := hs (d' r)
    exact ⟨c p, ((key p).symm.trans (c1' _ _ hp)).trans (cd' r)⟩

lemma mapPi_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) (x : X) (n : ℕ) :
    mapPi (g.comp f) x n = mapPi g (f x) n ∘ mapPi f x n := by
  funext q
  induction q using Quotient.inductionOn with
  | h p => rfl

lemma mapPi_id_bijective (X : Type) [TopologicalSpace X] (x : X) (n : ℕ) :
    Function.Bijective (mapPi (ContinuousMap.id X) x n) := by
  have h : mapPi (ContinuousMap.id X) x n = id := by
    funext q
    induction q using Quotient.inductionOn with
    | h p => rfl
  rw [h]
  exact Function.bijective_id

/-- In a CW complex, a union of path components is closed. -/
lemma isClosed_of_joined {A : Type} [TopologicalSpace A] [T2Space A]
    [Topology.CWComplex (Set.univ : Set A)] (S : Set A) (hS : ∀ a b, Joined a b → a ∈ S → b ∈ S) :
    IsClosed S := by
  rw [Topology.CWComplex.closed (Set.univ : Set A) S (Set.subset_univ _)]
  intro n j
  have hpc : IsPathConnected (Topology.RelCWComplex.closedCell n j) := by
    refine IsPathConnected.image' ?_ (Topology.RelCWComplex.continuousOn n j)
    exact (convex_closedBall _ _).isPathConnected ⟨0, by simp⟩
  by_cases h : ∃ a ∈ S, a ∈ Topology.RelCWComplex.closedCell n j
  · obtain ⟨a, ha, haj⟩ := h
    have : S ∩ Topology.RelCWComplex.closedCell n j = Topology.RelCWComplex.closedCell n j :=
      Set.inter_eq_right.mpr fun b hb => hS a b (hpc.joinedIn a haj b hb).joined ha
    rw [this]
    exact Topology.RelCWComplex.isClosed_closedCell
  · have : S ∩ Topology.RelCWComplex.closedCell n j = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun b hb => h ⟨b, hb.1, hb.2⟩
    rw [this]
    exact isClosed_empty

/-- The group `π₀(A)`. -/
lemma exists_piZero {A : Type} [TopologicalSpace A] [AddCommMonoid A] [ContinuousAdd A] (hA : PiZeroIsGroup A) :
    ∃ (D : Type) (_ : AddCommGroup D) (q : A → D), Function.Surjective q ∧ q 0 = 0 ∧
      (∀ a b, q (a + b) = q a + q b) ∧ ∀ a b, q a = q b ↔ Joined a b := by
  let c : AddCon A :=
    { r := Joined
      iseqv := ⟨Joined.refl, Joined.symm, Joined.trans⟩
      add' := by
        rintro w x y z ⟨γ⟩ ⟨δ⟩
        exact ⟨γ.add δ⟩ }
  have hneg : ∀ d : c.Quotient, ∃ e : c.Quotient, e + d = 0 := by
    intro d
    induction d using AddCon.induction_on with
    | H a =>
      obtain ⟨b, hb⟩ := hA a
      refine ⟨(b : c.Quotient), ?_⟩
      have : ((b + a : A) : c.Quotient) = ((0 : A) : c.Quotient) := by
        rw [add_comm]
        exact (AddCon.eq c).mpr hb
      exact this
  choose e he using hneg
  let g : AddCommGroup c.Quotient :=
    { (inferInstance : AddCommMonoid c.Quotient) with
      neg := e
      zsmul := @zsmulRec _ _ _ ⟨e⟩ nsmulRec
      neg_add_cancel := he }
  exact ⟨c.Quotient, g, fun a => (a : c.Quotient), Quotient.mk_surjective, rfl, fun _ _ => rfl,
    fun a b => AddCon.eq c⟩

lemma translate_bijective {A : Type} [TopologicalSpace A] [AddCommMonoid A] [ContinuousAdd A] {b b' : A}
    (h : Joined (b + b') 0) (x : A) (n : ℕ) :
    Function.Bijective (mapPi (⟨fun a => a + b, by fun_prop⟩ : C(A, A)) x n) := by
  have key : ∀ {b b' : A}, Joined (b + b') 0 → ∀ x : A, Function.Bijective
      (mapPi (⟨fun a => a + b', by fun_prop⟩ : C(A, A)) (x + b) n ∘
        mapPi (⟨fun a => a + b, by fun_prop⟩ : C(A, A)) x n) := by
    intro b b' h x
    obtain ⟨γ⟩ := h.symm
    have H : (ContinuousMap.id A).Homotopy
        ((⟨fun a => a + b', by fun_prop⟩ : C(A, A)).comp ⟨fun a => a + b, by fun_prop⟩) :=
      { toFun := fun z => z.2 + γ z.1
        continuous_toFun := by fun_prop
        map_zero_left := by intro a; simp
        map_one_left := by intro a; simp [add_assoc] }
    have := bijective_of_homotopy H x n (mapPi_id_bijective A x n)
    rwa [mapPi_comp] at this
  have h' : Joined (b' + b) 0 := by rwa [add_comm]
  have outer : Function.Bijective (mapPi (⟨fun a => a + b', by fun_prop⟩ : C(A, A)) (x + b) n) :=
    ⟨(key h' (x + b)).1.of_comp, (key h x).2.of_comp⟩
  exact (Function.Bijective.of_comp_iff' outer _).mp (key h x)

/-- `A ≃ π₀(A) × A₀`: a map which is an isomorphism on the higher homotopy groups at `0` extends to a weak
equivalence from `A` to `π₀(A) × G`. -/
lemma split_components {A : Type} [TopologicalSpace A] [T2Space A] [AddCommMonoid A] [ContinuousAdd A]
    [Topology.CWComplex (Set.univ : Set A)] {G : Type} [TopologicalSpace G] [AddCommGroup G]
    [PathConnectedSpace G] (f : C(A, G)) (f0 : f 0 = 0)
    (hf : ∀ n, Function.Bijective (mapPi f 0 (n + 1)))
    {D : Type} [AddCommGroup D] [TopologicalSpace D] [DiscreteTopology D] (q : A → D)
    (qs : Function.Surjective q) (q0 : q 0 = 0) (qa : ∀ a b, q (a + b) = q a + q b)
    (qj : ∀ a b, q a = q b ↔ Joined a b) :
    ∃ F : C(A, D × G), F 0 = 0 ∧ IsWeakEquivalence F := by
  have qc : Continuous q := by
    refine continuous_def.mpr fun s _ => ?_
    rw [← isClosed_compl_iff]
    refine isClosed_of_joined _ fun a b hab ha hb => ha ?_
    change q a ∈ s
    rw [(qj a b).mpr hab]
    exact hb
  have hb : ∃ b : D → A, b 0 = 0 ∧ ∀ d, q (b d) = -d := by
    classical
    choose r hr using qs
    refine ⟨fun d => if d = 0 then 0 else r (-d), by simp, fun d => ?_⟩
    dsimp only
    split_ifs with h
    · rw [h, q0, neg_zero]
    · exact hr _
  obtain ⟨b, b0, hb⟩ := hb
  have hbj : ∀ x, Joined 0 (x + b (q x)) := fun x => by
    rw [← qj, qa, hb, q0, add_neg_cancel]
  have bc : Continuous b := continuous_of_discreteTopology
  let F : C(A, D × G) := ⟨fun a => (q a, f (a + b (q a))), by fun_prop⟩
  refine ⟨F, ?_, ?_⟩
  · change (q 0, f (0 + b (q 0))) = 0
    rw [q0, b0, add_zero, f0]
    rfl
  intro x n
  rcases n with _ | n
  · have hbdry : ∀ t : Fin 0 → I, t ∉ Cube.boundary (Fin 0) := fun t ⟨i, _⟩ => i.elim0
    constructor
    · rw [mapPi_injective_iff]
      intro p p' h
      obtain ⟨J, Jc, J0, J1, -⟩ := map_of_homotopic h
      have h1 : (J (0, 0)).1 = (J (1, 0)).1 :=
        PreconnectedSpace.constant (f := fun s : I => (J (s, 0)).1) inferInstance (by fun_prop)
      rw [J0, J1] at h1
      obtain ⟨γ⟩ := (qj (p 0) (p' 0)).mp h1
      refine homotopic_of_map (fun z => γ z.1) (by fun_prop) ?_ ?_ fun s t ht => (hbdry t ht).elim
      · intro t; rw [Subsingleton.elim t 0]; exact γ.source
      · intro t; rw [Subsingleton.elim t 0]; exact γ.target
    · rw [mapPi_surjective_iff]
      intro r
      obtain ⟨a, ha⟩ := qs (r 0).1
      obtain ⟨γ⟩ := PathConnectedSpace.joined (f (a + b (q a))) (r 0).2
      refine ⟨⟨ContinuousMap.const _ a, fun t ht => (hbdry t ht).elim⟩, ?_⟩
      refine homotopic_of_map (fun z => (q a, γ z.1)) (by fun_prop) ?_ ?_ fun s t ht => (hbdry t ht).elim
      · intro t; exact Prod.ext rfl γ.source
      · intro t; rw [Subsingleton.elim t 0]; exact Prod.ext ha γ.target
  -- positive degrees
  have h0 : (0 : Fin (n + 1) → I) ∈ Cube.boundary (Fin (n + 1)) := ⟨0, Or.inl rfl⟩
  have hconst : ∀ g : (Fin (n + 1) → I) → D, Continuous g → ∀ t, g t = g 0 := fun g hg t =>
    PreconnectedSpace.constant inferInstance hg
  let φ : C(A, G) := f.comp ⟨fun a => a + b (q x), by fun_prop⟩
  have hφ : Function.Bijective (mapPi φ x (n + 1)) := by
    have h1 : Function.Bijective (mapPi f (x + b (q x)) (n + 1)) :=
      bijective_of_joined f (hbj x) (n + 1) (hf n)
    have h2 := translate_bijective (b := b (q x)) (b' := x) (by rw [add_comm]; exact (hbj x).symm) x (n + 1)
    have := h1.comp h2
    rwa [mapPi_comp]
  have hp : ∀ (p : GenLoop (Fin (n + 1)) A x) t, F (p t) = (q x, φ (p t)) := by
    intro p t
    have : q (p t) = q x := by
      rw [hconst (fun t => q (p t)) (qc.comp p.1.continuous) t]
      exact congrArg q (p.2 0 h0)
    change (q (p t), f (p t + b (q (p t)))) = (q x, f (p t + b (q x)))
    rw [this]
  obtain ⟨hi, hs⟩ := hφ
  rw [mapPi_injective_iff] at hi
  rw [mapPi_surjective_iff] at hs
  constructor
  · rw [mapPi_injective_iff]
    intro p p' h
    obtain ⟨J, Jc, J0, J1, Jb⟩ := map_of_homotopic h
    refine hi p p' (homotopic_of_map (fun z => (J z).2) (by fun_prop) ?_ ?_ ?_)
    · intro t; exact congrArg Prod.snd ((J0 t).trans (hp p t))
    · intro t; exact congrArg Prod.snd ((J1 t).trans (hp p' t))
    · intro s t ht; exact congrArg Prod.snd (Jb s t ht)
  · rw [mapPi_surjective_iff]
    intro r
    have rc : Continuous r := r.1.continuous
    obtain ⟨p, h⟩ := hs ⟨⟨fun t => (r t).2, by fun_prop⟩, fun t ht => congrArg Prod.snd (r.2 t ht)⟩
    obtain ⟨J, Jc, J0, J1, Jb⟩ := map_of_homotopic h
    refine ⟨p, homotopic_of_map (fun z => (q x, J z)) (by fun_prop) ?_ ?_ ?_⟩
    · intro t
      have h1 : (q x, J (0, t)) = (q x, φ (p t)) := congrArg (Prod.mk (q x)) (J0 t)
      exact h1.trans (hp p t).symm
    · intro t
      refine Prod.ext ?_ (J1 t)
      change q x = (r t).1
      rw [hconst (fun t => (r t).1) (by fun_prop) t]
      exact (congrArg Prod.fst (r.2 0 h0)).symm
    · intro s t ht; exact Prod.ext rfl (Jb s t ht)

/-- If `E` has an additive contraction and cubes in `E ⧸ G` lift to `E`, then `G` is weakly equivalent to the loop space
of `E ⧸ G` by the map sending `g` to the image of the contraction path of `g`. -/
lemma loop_weakEquivalence {G E : Type} [TopologicalSpace G] [AddCommGroup G] [IsTopologicalAddGroup G]
    [TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E] (i : G →+ E) (hi : IsClosedEmbedding i)
    (h : C(E × I, E)) (hadd : ∀ a b s, h (a + b, s) = h (a, s) + h (b, s)) (h0 : ∀ a, h (a, 0) = 0)
    (h1 : ∀ a, h (a, 1) = a)
    (lift : ∀ (m : ℕ) (K : C((Fin m → I) × I, E ⧸ i.range)),
      (∀ z, z.2 = 0 ∨ z.1 ∈ Cube.boundary (Fin m) → K z = 0) →
      ∃ L : C((Fin m → I) × I, E), (∀ z, (L z : E ⧸ i.range) = K z) ∧
        ∀ z, z.2 = 0 ∨ z.1 ∈ Cube.boundary (Fin m) → L z = 0) :
    ∃ f : C(G, Path (0 : E ⧸ i.range) 0), f 0 = Path.refl 0 ∧ IsWeakEquivalence f := by
  have hz : ∀ s, h (0, s) = 0 := fun s => by simpa using hadd 0 0 s
  have hsub : ∀ a b s, h (a - b, s) = h (a, s) - h (b, s) := fun a b s => by
    rw [eq_sub_iff_add_eq, ← hadd, sub_add_cancel]
  have mk0 : ∀ g : G, ((i g : E) : E ⧸ i.range) = 0 := fun g =>
    (QuotientAddGroup.eq_zero_iff _).mpr ⟨g, rfl⟩
  have mkc : Continuous fun e : E => (e : E ⧸ i.range) := continuous_quotient_mk'
  let θ : C(G, Path (0 : E ⧸ i.range) 0) :=
    { toFun := fun g =>
        { toFun := fun s => ((h (i g, s) : E) : E ⧸ i.range)
          continuous_toFun := mkc.comp (h.continuous.comp (by fun_prop))
          source' := by rw [h0]; rfl
          target' := by rw [h1]; exact mk0 g }
      continuous_toFun := by
        refine Path.continuous_uncurry_iff.mp ?_
        exact mkc.comp (h.continuous.comp ((hi.continuous.comp continuous_fst).prodMk continuous_snd)) }
  have hθ : ∀ g s, θ g s = ((h (i g, s) : E) : E ⧸ i.range) := fun _ _ => rfl
  -- a continuous family of points of `E` which die in the quotient comes from `G`
  have back : ∀ {T : Type} [TopologicalSpace T] (e : T → E), Continuous e →
      (∀ t, (e t : E ⧸ i.range) = 0) → ∃ q : T → G, Continuous q ∧ ∀ t, i (q t) = e t := by
    intro T _ e he hq
    choose q hq using fun t => (QuotientAddGroup.eq_zero_iff _).mp (hq t)
    refine ⟨q, hi.isInducing.continuous_iff.mpr ?_, hq⟩
    exact he.congr fun t => (hq t).symm
  refine ⟨θ, ?_, ?_⟩
  · ext s
    rw [hθ, map_zero, hz]
    rfl
  intro x n
  constructor
  · rw [mapPi_injective_iff]
    intro p p' hpp
    obtain ⟨J, Jc, J0, J1, Jb⟩ := map_of_homotopic hpp
    have pc : Continuous p := p.1.continuous
    have pc' : Continuous p' := p'.1.continuous
    have ic : Continuous i := hi.continuous
    let W : C((Fin (n + 1) → I) × I, E) :=
      ⟨fun z => h (h (i (p (Fin.tail z.1) - p' (Fin.tail z.1)), z.2), σ (z.1 0)), by
        unfold Fin.tail
        fun_prop⟩
    have hW : ∀ w s, W (w, s) = h (h (i (p (Fin.tail w) - p' (Fin.tail w)), s), σ (w 0)) := fun _ _ => rfl
    have Jc' : Continuous fun z : (Fin (n + 1) → I) × I => J (z.1 0, Fin.tail z.1) z.2 := by
      refine (Path.continuous_uncurry_iff (g := fun w : Fin (n + 1) → I => J (w 0, Fin.tail w))).mpr ?_
      unfold Fin.tail
      fun_prop
    have θc : Continuous fun z : (Fin (n + 1) → I) × I => θ (p' (Fin.tail z.1)) z.2 := by
      refine (Path.continuous_uncurry_iff (g := fun w : Fin (n + 1) → I => θ (p' (Fin.tail w)))).mpr ?_
      unfold Fin.tail
      fun_prop
    obtain ⟨L, L1, L0⟩ := lift (n + 1)
      ⟨fun z => J (z.1 0, Fin.tail z.1) z.2 - θ (p' (Fin.tail z.1)) z.2 - ((W z : E) : E ⧸ i.range),
        (Jc'.sub θc).sub (mkc.comp W.continuous)⟩ (by
        rintro ⟨w, s⟩ hzs
        change J (w 0, Fin.tail w) s - θ (p' (Fin.tail w)) s - ((W (w, s) : E) : E ⧸ i.range) = 0
        rcases hzs with hs | ⟨j, hj⟩
        · obtain rfl : s = 0 := hs
          rw [hW, h0, hz, Path.source, Path.source]
          simp
        · refine Fin.cases (motive := fun j => w j = 0 ∨ w j = 1 → _) ?_ ?_ j hj
          · rintro (hj | hj)
            · rw [hj, J0, hW, hj, unitInterval.symm_zero, h1, map_sub, hsub]
              change θ (p (Fin.tail w)) s - _ - _ = 0
              rw [hθ, hθ, QuotientAddGroup.mk_sub, sub_self]
            · rw [hj, J1, hW, hj, unitInterval.symm_one, h0]
              change θ (p' (Fin.tail w)) s - _ - _ = 0
              simp
          · intro j hj
            have ht : Fin.tail w ∈ Cube.boundary (Fin n) := ⟨j, hj⟩
            have e1 : p (Fin.tail w) = x := p.2 _ ht
            have e2 : p' (Fin.tail w) = x := p'.2 _ ht
            rw [Jb _ _ ht, hW, e1, e2, sub_self, sub_self x, map_zero, hz, hz]
            simp)
    obtain ⟨q, qc, hq⟩ := back (fun z : I × (Fin n → I) => L (Fin.cons z.1 z.2, 1) + W (Fin.cons z.1 z.2, 1))
      (by
        have : Continuous fun z : I × (Fin n → I) => (Fin.cons z.1 z.2 : Fin (n + 1) → I) :=
          Continuous.finCons continuous_fst continuous_snd
        fun_prop) (by
        intro z
        rw [QuotientAddGroup.mk_add, L1]
        change J _ 1 - θ _ 1 - _ + _ = 0
        rw [Path.target, Path.target]
        simp)
    have q0 : ∀ t, q (0, t) = p t - p' t := fun t => hi.injective (by
      rw [hq, L0 _ (Or.inr ⟨0, Or.inl rfl⟩), hW, h1, zero_add]
      simp [h1])
    have q1 : ∀ t, q (1, t) = 0 := fun t => hi.injective (by
      rw [hq, L0 _ (Or.inr ⟨0, Or.inr rfl⟩), hW, h1, zero_add]
      simp [h0])
    have qb : ∀ s, ∀ t ∈ Cube.boundary (Fin n), q (s, t) = 0 := fun s t ht => hi.injective (by
      obtain ⟨j, hj⟩ := ht
      have e1 : p t = x := p.2 _ ⟨j, hj⟩
      have e2 : p' t = x := p'.2 _ ⟨j, hj⟩
      rw [hq, L0 _ (Or.inr ⟨j.succ, by simpa using hj⟩), hW, h1, zero_add]
      simp [e1, e2, hz])
    refine homotopic_of_map (fun z => p' z.2 + q z) (by fun_prop) ?_ ?_ ?_
    · intro t
      rw [q0]
      exact add_sub_cancel _ _
    · intro t
      rw [q1]
      exact add_zero _
    · intro s t ht
      rw [qb s t ht, add_zero]
      exact p'.2 t ht
  · rw [mapPi_surjective_iff]
    intro r
    have rc : Continuous fun z : (Fin n → I) × I => r z.1 z.2 :=
      (Path.continuous_uncurry_iff (g := fun t => r t)).mpr r.1.continuous
    have rb : ∀ t ∈ Cube.boundary (Fin n), r t = θ x := r.2
    obtain ⟨L, L1, L0⟩ := lift n ⟨fun z => r z.1 z.2 - θ x z.2, by fun_prop⟩ (by
      rintro ⟨t, s⟩ (hs | ht)
      · obtain rfl : s = 0 := hs
        change r t 0 - θ x 0 = 0
        rw [Path.source, Path.source, sub_zero]
      · change r t s - θ x s = 0
        rw [rb t ht, sub_self])
    obtain ⟨q, qc, hq⟩ := back (fun t : Fin n → I => L (t, 1)) (by fun_prop) (by
      intro t
      rw [L1]
      change r t 1 - θ x 1 = 0
      rw [Path.target, Path.target, sub_zero])
    have qb : ∀ t ∈ Cube.boundary (Fin n), q t = 0 := fun t ht => hi.injective (by
      rw [hq, L0 _ (Or.inr ht), map_zero])
    have ic : Continuous i := hi.continuous
    refine ⟨⟨⟨fun t => x + q t, by fun_prop⟩, fun t ht => ?_⟩, ?_⟩
    · change x + q t = x
      rw [qb t ht, add_zero]
    let P : I × (Fin n → I) → I → E := fun z s =>
      h (i (q z.2), s) + h (L (z.2, s) - h (i (q z.2), s), z.1)
    have Pc : Continuous fun z : (I × (Fin n → I)) × I => P z.1 z.2 := by
      dsimp only [P]
      fun_prop
    let H : I × (Fin n → I) → Path (0 : E ⧸ i.range) 0 := fun z =>
      { toFun := fun s => θ x s + ((P z s : E) : E ⧸ i.range)
        continuous_toFun := (θ x).continuous.add (mkc.comp (Pc.comp (Continuous.prodMk_right z)))
        source' := by
          dsimp only [P]
          rw [Path.source, h0, L0 _ (Or.inl rfl), sub_zero, hz]
          simp
        target' := by
          dsimp only [P]
          rw [Path.target, h1, ← hq, sub_self, hz, add_zero, mk0, add_zero] }
    have hH : ∀ z s, H z s = θ x s + ((P z s : E) : E ⧸ i.range) := fun _ _ => rfl
    refine homotopic_of_map H ?_ ?_ ?_ ?_
    · refine Path.continuous_uncurry_iff.mp ?_
      exact ((θ x).continuous.comp continuous_snd).add (mkc.comp Pc)
    · intro t
      ext s
      rw [hH]
      change _ = θ (x + q t) s
      dsimp only [P]
      rw [h0, add_zero, hθ, hθ, map_add, hadd, QuotientAddGroup.mk_add]
    · intro t
      ext s
      rw [hH]
      dsimp only [P]
      rw [h1, add_sub_cancel, L1]
      exact add_sub_cancel _ _
    · intro s t ht
      ext u
      rw [hH]
      dsimp only [P]
      rw [qb t ht, map_zero, hz, L0 _ (Or.inr ht), sub_zero, hz, add_zero]
      exact add_zero _

/-- `H2` and `H3` give a delooping `E ⧸ G` of `G` of the same kind. -/
lemma deloop (h2 : H2) (h3 : H3) (G : Type) [TopologicalSpace G] [AddCommGroup G]
    (hG : IsTopologicalAddGroup G) (mG : TopologicalSpace.IsCompletelyMetrizableSpace G)
    (lG : ∀ (n : ℕ), ∀ U ∈ nhds (0 : G), ∃ V ∈ nhds (0 : G),
        ∀ f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, G), (∀ x, f x ∈ V) →
          ∃ g : C(EuclideanSpace ℝ (Fin n), G), (∀ y ∈ Metric.closedBall 0 1, g y ∈ U) ∧ ∀ x, g x.1 = f x) :
    ∃ (B : Type) (_ : TopologicalSpace B) (_ : AddCommGroup B),
      IsTopologicalAddGroup B ∧ TopologicalSpace.IsCompletelyMetrizableSpace B ∧
      (∀ (n : ℕ), ∀ U ∈ nhds (0 : B), ∃ V ∈ nhds (0 : B),
        ∀ f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, B), (∀ x, f x ∈ V) →
          ∃ g : C(EuclideanSpace ℝ (Fin n), B), (∀ y ∈ Metric.closedBall 0 1, g y ∈ U) ∧ ∀ x, g x.1 = f x) ∧
      ∃ f : C(G, Path (0 : B) 0), f 0 = Path.refl 0 ∧ IsWeakEquivalence f := by
  obtain ⟨E, tE, aE, hE, mE, lE, ⟨i, hi⟩, h, hadd, h0, h1⟩ := h2 G hG mG
  obtain ⟨mB, lB, lift⟩ := h3 G E hG mG lG hE mE lE i hi
  exact ⟨E ⧸ i.range, inferInstance, inferInstance, inferInstance, mB, lB,
    loop_weakEquivalence i hi h hadd h0 h1 lift⟩

/-- `H1` for the component of `0` gives a weak equivalence from all of `A` to a group of the same kind. -/
lemma rectify (h1 : H1) (A : Type) [TopologicalSpace A] [T2Space A] [AddCommMonoid A] [ContinuousAdd A]
    [Topology.CWComplex (Set.univ : Set A)] (hA : PiZeroIsGroup A) :
    ∃ (G : Type) (_ : TopologicalSpace G) (_ : AddCommGroup G),
      IsTopologicalAddGroup G ∧ TopologicalSpace.IsCompletelyMetrizableSpace G ∧
      (∀ (n : ℕ), ∀ U ∈ nhds (0 : G), ∃ V ∈ nhds (0 : G),
        ∀ f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, G), (∀ x, f x ∈ V) →
          ∃ g : C(EuclideanSpace ℝ (Fin n), G), (∀ y ∈ Metric.closedBall 0 1, g y ∈ U) ∧ ∀ x, g x.1 = f x) ∧
      ∃ f : C(A, G), f 0 = 0 ∧ IsWeakEquivalence f := by
  obtain ⟨G, tG, aG, pG, hG, mG, lG, f, f0, hf⟩ := h1 A
  obtain ⟨D, aD, q, qs, q0, qa, qj⟩ := exists_piZero hA
  let tD : TopologicalSpace D := ⊥
  have dD : DiscreteTopology D := ⟨rfl⟩
  obtain ⟨F, F0, hF⟩ := split_components f f0 hf q qs q0 qa qj
  refine ⟨D × G, inferInstance, inferInstance, inferInstance, inferInstance, ?_, F, F0, hF⟩
  intro n U hU
  have hU' : (fun g : G => ((0 : D), g)) ⁻¹' U ∈ nhds (0 : G) :=
    (Continuous.prodMk_right (0 : D)).continuousAt.preimage_mem_nhds hU
  obtain ⟨V, hV, h⟩ := lG n _ hU'
  refine ⟨({0} : Set D) ×ˢ V, prod_mem_nhds (by simp) hV, fun s hs => ?_⟩
  obtain ⟨g, g1, g2⟩ := h (ContinuousMap.snd.comp s) fun x => (hs x).2
  exact ⟨(ContinuousMap.const _ (0 : D)).prodMk g, g1, fun x => Prod.ext (hs x).1.symm (g2 x)⟩

lemma isWeakEquivalence_id (X : Type) [TopologicalSpace X] :
    IsWeakEquivalence (ContinuousMap.id X) := by
  intro x n
  have h : mapPi (ContinuousMap.id X) x n = id := by
    funext q
    induction q using Quotient.inductionOn with
    | h p => rfl
  rw [h]
  exact Function.bijective_id

lemma isWeakEquivalence_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : C(X, Y)} {g : C(Y, Z)} (hf : IsWeakEquivalence f) (hg : IsWeakEquivalence g) :
    IsWeakEquivalence (g.comp f) := by
  intro x n
  have h : mapPi (g.comp f) x n = mapPi g (f x) n ∘ mapPi f x n := by
    funext q
    induction q using Quotient.inductionOn with
    | h p => rfl
  rw [h]
  exact (hg (f x) n).comp (hf x n)

/-- Dependent choice: a class of pointed spaces closed under delooping consists of zeroth spaces of Ω-spectra. -/
lemma exists_spectrum (Q : (Σ X : TopCat.{0}, X) → Prop)
    (step : ∀ p, Q p → ∃ q, Q q ∧ ∃ f : C(p.1, Path q.2 q.2), f p.2 = Path.refl q.2 ∧ IsWeakEquivalence f)
    (p : Σ X : TopCat.{0}, X) (hp : Q p) : ∃ E : OmegaSpectrum, E.space 0 = p.1 := by
  choose next hnext f hbase hweak using step
  let s : ℕ → {p // Q p} := fun n => Nat.rec ⟨p, hp⟩ (fun _ t => ⟨next t.1 t.2, hnext t.1 t.2⟩) n
  exact ⟨{ space := fun i => (s i).1.1
           base := fun i => (s i).1.2
           structureMap := fun i => f (s i).1 (s i).2
           based := fun i => hbase (s i).1 (s i).2
           weakEquivalence := fun i => hweak (s i).1 (s i).2 }, rfl⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_438644.main := by
  intro h1 h2 h3 A _ _ _ _ _ hA
  let Q : (Σ X : TopCat.{0}, X) → Prop := fun p =>
    ∃ (G : Type) (_ : TopologicalSpace G) (_ : AddCommGroup G),
      IsTopologicalAddGroup G ∧ TopologicalSpace.IsCompletelyMetrizableSpace G ∧
      (∀ (n : ℕ), ∀ U ∈ nhds (0 : G), ∃ V ∈ nhds (0 : G),
        ∀ f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, G), (∀ x, f x ∈ V) →
          ∃ g : C(EuclideanSpace ℝ (Fin n), G), (∀ y ∈ Metric.closedBall 0 1, g y ∈ U) ∧ ∀ x, g x.1 = f x) ∧
      ∃ f : C(p.1, G), f p.2 = 0 ∧ IsWeakEquivalence f
  have step : ∀ p, Q p → ∃ q, Q q ∧ ∃ f : C(p.1, Path q.2 q.2), f p.2 = Path.refl q.2 ∧ IsWeakEquivalence f := by
    rintro p ⟨G, tG, aG, hG, mG, lG, f, f0, hf⟩
    obtain ⟨B, tB, aB, hB, mB, lB, g, g0, hg⟩ := deloop h2 h3 G hG mG lG
    refine ⟨⟨TopCat.of B, (0 : B)⟩, ⟨B, tB, aB, hB, mB, lB, ContinuousMap.id B, rfl, isWeakEquivalence_id B⟩,
      g.comp f, ?_, isWeakEquivalence_comp hf hg⟩
    exact (congrArg g f0).trans g0
  obtain ⟨E, hE⟩ := exists_spectrum Q step ⟨TopCat.of A, (0 : A)⟩ (rectify h1 A hA)
  refine ⟨E, ?_⟩
  rw [hE]
  exact ⟨ContinuousMap.HomotopyEquiv.refl A⟩

end OMA.R_mo_438644_R1
