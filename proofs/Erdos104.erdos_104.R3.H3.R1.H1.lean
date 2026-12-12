import OMAReductions.R_Erdos104_erdos_104_R3_H3_R1
/-! Specialization by adjoining coordinates to a field of convergent sequence germs. -/

open Filter Topology Polynomial EuclideanGeometry

namespace Specialization

noncomputable section

abbrev A := algebraicClosure ℚ ℝ
abbrev G := Germ (atTop : Filter ℕ) ℝ
abbrev gr : (ℕ → ℝ) →+* G := Germ.coeRingHom atTop

def Good (x : ℝ) (g : G) : Prop :=
  ∃ u : ℕ → ℝ, (∀ n, u n ∈ A) ∧ Tendsto u atTop (𝓝 x) ∧ gr u = g

lemma unit {x : ℝ} {g : G} (h : Good x g) (hx : x ≠ 0) : IsUnit g := by
  obtain ⟨u, _, hu, rfl⟩ := h
  refine isUnit_iff_exists_inv.mpr ⟨gr u⁻¹, ?_⟩
  rw [← map_mul, ← map_one gr]
  apply Germ.coe_eq.mpr
  filter_upwards [hu.eventually_ne hx] with n hn
  exact mul_inv_cancel₀ hn

variable {K : Subfield ℝ} (f : K →+* G) (hf : ∀ a : K, Good a (f a))

lemma evC (z : G) (a : K) : eval₂RingHom f z (C a) = f a := eval₂_C _ _
lemma evX (z : G) : eval₂RingHom f z X = z := eval₂_X _ _

include hf in
lemma liftPoly (p : K[X]) :
    ∃ P : ℕ → A[X], (∀ (u : ℕ → ℝ) (x : ℝ), Tendsto u atTop (𝓝 x) →
      Tendsto (fun n => aeval (u n) (P n)) atTop (𝓝 (aeval x p))) ∧
      ∀ u : ℕ → ℝ, gr (fun n => aeval (u n) (P n)) = eval₂RingHom f (gr u) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P, hP, eP⟩ := hp
    obtain ⟨Q, hQ, eQ⟩ := hq
    refine ⟨fun n => P n + Q n, fun u x h => ?_, fun u => ?_⟩
    · simp only [map_add]
      exact (hP u x h).add (hQ u x h)
    · simp only [map_add, ← eP, ← eQ]
      rw [← map_add gr]; rfl
  | monomial n a =>
    obtain ⟨v, hv, tv, ev⟩ := hf a
    rw [← C_mul_X_pow_eq_monomial]
    refine ⟨fun i => C (⟨v i, hv i⟩ : A) * X ^ n, fun u x h => ?_, fun u => ?_⟩
    · simp only [map_mul, map_pow, aeval_C, aeval_X]
      exact tv.mul (h.pow n)
    · simp only [map_mul, map_pow, aeval_C, aeval_X, evC, evX, ← ev]
      rw [← map_pow gr, ← map_mul gr]
      rfl

include hf in
lemma goodEval {x : ℝ} {z : G} (hz : Good x z) (p : K[X]) :
    Good (aeval x p) (eval₂RingHom f z p) := by
  obtain ⟨P, hP, eP⟩ := liftPoly f hf p
  obtain ⟨u, hu, tu, rfl⟩ := hz
  refine ⟨_, ?_, hP u x tu, eP u⟩
  intro n
  induction P n using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact A.add_mem hp hq
  | monomial k a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, aeval_C, map_pow, aeval_X]
    exact A.mul_mem a.property (A.pow_mem (hu n) k)

lemma nearRoots (x : ℝ) (p : K[X]) (hp : aeval x p = 0)
    (hd : aeval x (derivative p) ≠ 0) (P : ℕ → A[X])
    (hP : ∀ y : ℝ, Tendsto (fun n => aeval y (P n)) atTop (𝓝 (aeval y p))) :
    ∃ u : ℕ → ℝ, (∀ n, u n ∈ A) ∧ Tendsto u atTop (𝓝 x) ∧
      ∀ᶠ n in atTop, aeval (u n) (P n) = 0 := by
  classical
  have near (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ n in atTop, ∃ y ∈ (P n).rootSet ℝ, dist y x < ε := by
    have neg : ∃ a : ℝ, dist a x < ε ∧ aeval a p < 0 := by
      by_contra! h
      have hm : IsLocalMin (fun t : ℝ => aeval t p) x := by
        filter_upwards [Metric.ball_mem_nhds x he] with t ht
        exact hp ▸ h t ht
      exact hd ((p.hasDerivAt_aeval x).deriv.symm.trans hm.deriv_eq_zero)
    have pos : ∃ b : ℝ, dist b x < ε ∧ 0 < aeval b p := by
      by_contra! h
      have hm : IsLocalMax (fun t : ℝ => aeval t p) x := by
        filter_upwards [Metric.ball_mem_nhds x he] with t ht
        exact hp ▸ h t ht
      exact hd ((p.hasDerivAt_aeval x).deriv.symm.trans hm.deriv_eq_zero)
    obtain ⟨a, ha, na⟩ := neg
    obtain ⟨b, hb, nb⟩ := pos
    filter_upwards [(hP a).eventually_lt_const na, (hP b).eventually_const_lt nb] with n hn hn'
    have hc : Continuous (fun t : ℝ => aeval t (P n)) :=
      continuous_iff_continuousAt.mpr fun t => ((P n).hasDerivAt_aeval t).continuousAt
    obtain ⟨y, hy, ey⟩ := intermediate_value_uIcc (a := a) (b := b) hc.continuousOn
      (Set.mem_uIcc_of_le hn.le hn'.le)
    refine ⟨y, mem_rootSet.mpr ⟨fun h => ?_, ey⟩, ?_⟩
    · simp [h] at hn
    · rw [Real.dist_eq, abs_lt] at ha hb ⊢
      rcases Set.mem_uIcc.mp hy with h | h <;> constructor <;> linarith
  have pick (n : ℕ) : ∃ y : ℝ, y ∈ A ∧
      ∀ z ∈ (P n).rootSet ℝ, aeval y (P n) = 0 ∧ dist y x ≤ dist z x := by
    by_cases h : ((P n).rootSet ℝ).Nonempty
    · obtain ⟨y, hy, hm⟩ := Set.exists_min_image _ (fun y => dist y x) ((P n).rootSet_finite ℝ) h
      have hy' := mem_rootSet.mp hy
      have alg : IsAlgebraic A y := ⟨P n, hy'⟩
      letI : Algebra.IsAlgebraic ℚ A := algebraicClosure.isAlgebraic ℚ ℝ
      refine ⟨y, mem_algebraicClosure_iff.mpr (alg.restrictScalars ℚ),
        fun z hz => ⟨hy'.2, ?_⟩⟩
      exact hm z hz
    · exact ⟨0, A.zero_mem, fun z hz => (h ⟨z, hz⟩).elim⟩
  choose u hu eu using pick
  refine ⟨u, hu, Metric.tendsto_nhds.mpr ?_, ?_⟩
  · intro ε he
    filter_upwards [near ε he] with n hn
    obtain ⟨z, hz, dz⟩ := hn
    exact lt_of_le_of_lt (eu n z hz).2 dz
  · filter_upwards [near 1 one_pos] with n hn
    obtain ⟨z, hz, _⟩ := hn
    exact (eu n z hz).1

include hf in
lemma generator (x : ℝ) : ∃ z : G, Good x z ∧
    ∀ p : K[X], aeval x p = 0 → eval₂RingHom f z p = 0 := by
  by_cases hx : IsAlgebraic K x
  · let p := minpoly K x
    have hp : aeval x p = 0 := minpoly.aeval K x
    have hd := (minpoly.irreducible hx.isIntegral).separable.aeval_derivative_ne_zero hp
    obtain ⟨P, hP, eP⟩ := liftPoly f hf p
    obtain ⟨u, hu, tu, eu⟩ := nearRoots x p hp hd P
      (fun y => hP (fun _ => y) y tendsto_const_nhds)
    refine ⟨gr u, ⟨u, hu, tu, rfl⟩, fun q hq => ?_⟩
    obtain ⟨r, hr⟩ := minpoly.dvd K x hq
    change q = p * r at hr
    have h : eval₂RingHom f (gr u) p = 0 := by
      rw [← eP, ← map_zero gr]
      exact Germ.coe_eq.mpr eu
    rw [hr, map_mul, h, zero_mul]
  · obtain ⟨u, hu, tu⟩ := mem_closure_iff_seq_limit.mp (Rat.denseRange_cast x)
    refine ⟨gr u, ⟨u, fun n => ?_, tu, rfl⟩, fun q hq => ?_⟩
    · obtain ⟨r, hr⟩ := hu n
      rw [← hr]
      exact mem_algebraicClosure_iff.mpr (isAlgebraic_ratCast ℚ r)
    · have eq : q = 0 := by
        by_contra hn
        exact hx ⟨q, hn, hq⟩
      rw [eq, map_zero]

def Rep (x : ℝ) (E : K[X] →+* G) (y : ℝ) (g : G) : Prop :=
  ∃ p q : K[X], aeval x q ≠ 0 ∧ y * aeval x q = aeval x p ∧ g * E q = E p

def Can (L : Subfield ℝ) : Prop := ∃ φ : L →+* G, ∀ y : L, Good y (φ y)

lemma extend (h : Can K) (x : ℝ) : Can (IntermediateField.adjoin K {x}).toSubfield := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨z, hz, zero⟩ := generator φ hφ x
  let E := eval₂RingHom φ z
  have ge : ∀ p, Good (aeval x p) (E p) := goodEval φ hφ hz
  have uniq {y : ℝ} {a b : G} (ha : Rep x E y a) (hb : Rep x E y b) : a = b := by
    obtain ⟨p, q, hq, hp, ea⟩ := ha
    obtain ⟨r, s, hs, hr, eb⟩ := hb
    have eq : E (p * s - r * q) = 0 := zero _ (by
      rw [map_sub, map_mul, map_mul, ← hp, ← hr]; ring)
    rw [map_sub, map_mul, map_mul, ← ea, ← eb, sub_eq_zero] at eq
    apply ((unit (ge q) hq).mul (unit (ge s) hs)).mul_right_cancel
    calc
      _ = a * E q * E s := by ring
      _ = _ := eq
      _ = _ := by ring
  let L := (IntermediateField.adjoin K {x}).toSubfield
  have ex (y : L) : ∃ a, Rep x E y a ∧ Good y a := by
    obtain ⟨p, q, hy⟩ := (IntermediateField.mem_adjoin_simple_iff K (α := x) (y : ℝ)).mp y.property
    rw [hy]
    by_cases hq : aeval x q = 0
    · rw [hq, div_zero]
      exact ⟨0, ⟨0, 1, by simp, by simp, by simp⟩,
        0, fun _ => A.zero_mem, tendsto_const_nhds, map_zero gr⟩
    obtain ⟨u, hu, tu, eu⟩ := ge p
    obtain ⟨v, hv, tv, ev⟩ := ge q
    refine ⟨gr (u / v), ⟨p, q, hq, div_mul_cancel₀ _ hq, ?_⟩,
      u / v, fun n => A.div_mem (hu n) (hv n), tu.div tv hq, rfl⟩
    rw [← eu, ← ev, ← map_mul]
    apply Germ.coe_eq.mpr
    filter_upwards [tv.eventually_ne hq] with n hn
    exact div_mul_cancel₀ _ hn
  choose g hg gg using ex
  refine ⟨{ toFun := g
            map_one' := uniq (hg 1) ⟨1, 1, by simp, by simp, by simp⟩
            map_zero' := uniq (hg 0) ⟨0, 1, by simp, by simp, by simp⟩
            map_add' := ?_
            map_mul' := ?_ }, gg⟩
  swap
  · intro a b
    obtain ⟨p, q, hq, hp, ea⟩ := hg a
    obtain ⟨r, s, hs, hr, eb⟩ := hg b
    apply uniq (hg (a + b))
    refine ⟨p * s + r * q, q * s, by rw [map_mul]; exact mul_ne_zero hq hs, ?_, ?_⟩
    · change ((a : ℝ) + b) * _ = _
      rw [map_add, map_mul, map_mul, map_mul, ← hp, ← hr]; ring
    · rw [map_add, map_mul, map_mul, map_mul, ← ea, ← eb]; ring
  · intro a b
    obtain ⟨p, q, hq, hp, ea⟩ := hg a
    obtain ⟨r, s, hs, hr, eb⟩ := hg b
    apply uniq (hg (a * b))
    refine ⟨p * r, q * s, by rw [map_mul]; exact mul_ne_zero hq hs, ?_, ?_⟩
    · change ((a : ℝ) * b) * _ = _
      rw [map_mul, map_mul, ← hp, ← hr]; ring
    · rw [map_mul, map_mul, ← ea, ← eb]; ring

lemma finiteCan (s : Finset ℝ) : ∃ L : Subfield ℝ, Can L ∧ ∀ x ∈ s, x ∈ L := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    let c : ℝ →+* (ℕ → ℝ) :=
      { toFun := fun x _ => x
        map_zero' := rfl
        map_one' := rfl
        map_add' := fun _ _ => rfl
        map_mul' := fun _ _ => rfl }
    refine ⟨A.toSubfield, ⟨gr.comp (c.comp A.toSubfield.subtype), fun a =>
      ⟨fun _ => a, fun _ => a.property, tendsto_const_nhds, rfl⟩⟩, by simp⟩
  | insert x s _ ih =>
    obtain ⟨L, hL, hs⟩ := ih
    refine ⟨_, extend hL x, fun y hy => ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | h
    · exact IntermediateField.mem_adjoin_simple_self L _
    · exact (IntermediateField.adjoin L {x}).algebraMap_mem ⟨y, hs y h⟩

lemma sqdist (p q : ℝ²) :
    dist p q ^ 2 = (p 0 - q 0)^2 + (p 1 - q 1)^2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq]

end
end Specialization

open Specialization

theorem OMA.solution : OMA.R_Erdos104_erdos_104_R3_H3_R1.H1 := by
  classical
  intro S
  obtain ⟨K, ⟨φ, hφ⟩, mem⟩ := finiteCan
    (Finset.univ.image fun t : S × Fin 2 => t.1.val t.2)
  let c (p : S) (i : Fin 2) : K :=
    ⟨p.val i, mem _ (Finset.mem_image.mpr ⟨(p,i), Finset.mem_univ _, rfl⟩)⟩
  choose u hu tu eu using hφ
  let v (n : ℕ) (p : S) : ℝ² := WithLp.toLp 2 (fun i => u (c p i) n)
  have pairs : ∀ᶠ n in atTop, ∀ p q : S,
      (p ≠ q → v n p ≠ v n q) ∧
      (dist p.val q.val = 1 → dist (v n p) (v n q) = 1) ∧
      (dist p.val q.val < 2 → dist (v n p) (v n q) < 2) := by
    refine eventually_all.mpr fun p => eventually_all.mpr fun q => ?_
    let D : ℕ → ℝ := (u (c p 0) - u (c q 0)) ^ 2 + (u (c p 1) - u (c q 1)) ^ 2
    have eD (n : ℕ) : D n = dist (v n p) (v n q) ^ 2 := (sqdist (v n p) (v n q)).symm
    have tD : Tendsto D atTop (𝓝 (dist p.val q.val ^ 2)) := by
      rw [sqdist]
      exact (((tu (c p 0)).sub (tu (c q 0))).pow 2).add
        (((tu (c p 1)).sub (tu (c q 1))).pow 2)
    refine Eventually.and ?_ (Eventually.and ?_ ?_)
    · by_cases h : p = q
      · exact Eventually.of_forall fun _ hn => (hn h).elim
      have hn : dist p.val q.val ^ 2 ≠ 0 :=
        pow_ne_zero _ (dist_ne_zero.mpr (fun e => h (Subtype.ext e)))
      filter_upwards [tD.eventually_ne hn] with n he _ eq
      simp [eD, eq] at he
    · by_cases h : dist p.val q.val = 1
      · have e : (c p 0 - c q 0)^2 + (c p 1 - c q 1)^2 = (1 : K) := by
          apply Subtype.ext
          change (p.val 0 - q.val 0)^2 + (p.val 1 - q.val 1)^2 = (1 : ℝ)
          rw [← sqdist, h, one_pow]
        have ge : gr D = gr 1 := by
          unfold D
          simp only [map_add, map_pow, map_sub, eu]
          rw [← map_sub, ← map_sub, ← map_pow, ← map_pow, ← map_add, e, map_one, map_one]
        have ev : ∀ᶠ n in atTop, D n = 1 := Germ.coe_eq.mp ge
        filter_upwards [ev] with n hn _
        rw [eD] at hn
        nlinarith [dist_nonneg (x := v n p) (y := v n q)]
      · exact Eventually.of_forall fun _ he => (h he).elim
    · by_cases h : dist p.val q.val < 2
      · have hs : dist p.val q.val ^ 2 < 4 := by
          nlinarith [dist_nonneg (x := p.val) (y := q.val)]
        filter_upwards [tD.eventually_lt_const hs] with n hn _
        rw [eD] at hn
        nlinarith
      · exact Eventually.of_forall fun _ he => (h he).elim
  obtain ⟨n, hn⟩ := pairs.exists
  let f (p : ℝ²) := if h : p ∈ S then v n ⟨p,h⟩ else 0
  refine ⟨f, ?_, ?_, ?_⟩
  · intro p hp q hq he
    change p ∈ S at hp
    change q ∈ S at hq
    simp only [f, dif_pos hp, dif_pos hq] at he
    exact congrArg Subtype.val (not_not.mp fun h => (hn ⟨p,hp⟩ ⟨q,hq⟩).1 h he)
  · intro p hp i
    simp only [f, dif_pos hp]
    exact mem_algebraicClosure_iff.mp (hu (c ⟨p,hp⟩ i) n)
  · intro p hp q hq
    simp only [f, dif_pos hp, dif_pos hq]
    exact (hn ⟨p,hp⟩ ⟨q,hq⟩).2
