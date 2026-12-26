-- Credit: @longvvy
import OMAReductions.R_Green68_green_68_variants_bounded_intersection_R1_H1_R2

/-!
# A local inverse theorem for plane interpolation

Take the support of a relation detecting the specified point. Orthogonality
of complementary evaluation spaces forces a low degree equation. A minimal
equation splits the support into residual sets on which the relation descends.
For a single irreducible component, Bézout and orthogonality give the sharp
cardinality by induction on the complementary degree.
-/

open OMA.R_Green68_green_68_variants_bounded_intersection_R1_H1_R2
open Finset Module MvPolynomial
open scoped Classical

namespace Green68Local

private abbrev Pt (K : Type) := Fin 2 → K
private abbrev Pol (K : Type) [Field K] := MvPolynomial (Fin 2) K

variable {K : Type} [Field K]

private noncomputable def ev (S : Finset (Pt K)) (t : ℕ) :
    restrictTotalDegree (Fin 2) K t →ₗ[K] (S → K) :=
  LinearMap.pi fun x =>
    (MvPolynomial.aeval (x : Pt K)).toLinearMap.comp (restrictTotalDegree (Fin 2) K t).subtype

/-- The index N tests the relation through degree N - 3, including an empty
test when N = 2. All weights on the chosen support are nonzero. -/
private def Moments (S : Finset (Pt K)) (w : Pt K → K) (N : ℕ) : Prop :=
  (∀ x ∈ S, w x ≠ 0) ∧ ∀ P : Pol K, P.totalDegree + 3 ≤ N →
    ∑ x ∈ S, w x * eval x P = 0

private lemma get_moments (A : Finset (Pt K)) (a : Pt K) (ha : a ∈ A) (m : ℕ)
    (hm : 0 < m)
    (hard : ∀ P : Pol K, P.totalDegree < m →
      (∀ b ∈ A, b ≠ a → eval b P = 0) → eval a P = 0) :
    ∃ S ⊆ A, a ∈ S ∧ ∃ w, Moments S w (m + 2) := by
  let z : A := ⟨a, ha⟩
  let E := ev A (m - 1)
  have out : Pi.single z (1 : K) ∉ LinearMap.range E := by
    rintro ⟨P, hP⟩
    have hx (x : A) : eval x.val P.val = (Pi.single z (1 : K) : A → K) x := congrFun hP x
    have hdeg := (mem_restrictTotalDegree _ _ _).mp P.property
    have zero := hard P.val (by omega) fun b hb hba => by
      have ne : (⟨b, hb⟩ : A) ≠ z := fun e => hba (congrArg Subtype.val e)
      exact (hx ⟨b, hb⟩).trans (Pi.single_eq_of_ne ne _)
    have one : eval a P.val = 1 := (hx z).trans (Pi.single_eq_same _ _)
    exact zero_ne_one (zero.symm.trans one)
  obtain ⟨φ, hφ, hann⟩ := Submodule.exists_dual_map_eq_bot_of_notMem out inferInstance
  let w : Pt K → K := fun x => if h : x ∈ A then φ (Pi.single ⟨x, h⟩ 1) else 0
  have hw (x : A) : w x.val = φ (Pi.single x 1) := by simp [w, x.property]
  refine ⟨A.filter (fun x => w x ≠ 0), filter_subset _ _, mem_filter.mpr ⟨ha, ?_⟩, w,
    fun _ hx => (mem_filter.mp hx).2, ?_⟩
  · change w z.val ≠ 0
    rw [hw]
    exact hφ
  intro P hP
  let Q : restrictTotalDegree (Fin 2) K (m - 1) :=
    ⟨P, (mem_restrictTotalDegree _ _ _).mpr (by omega)⟩
  have zero : φ (E Q) = 0 := by
    rw [← Submodule.mem_bot K, ← hann]
    exact ⟨_, LinearMap.mem_range_self E Q, rfl⟩
  rw [← univ_sum_single (E Q), map_sum] at zero
  rw [sum_filter]
  rw [← sum_attach]
  refine Eq.trans (sum_congr rfl ?_) zero
  intro x _
  have eq : Pi.single x (E Q x) = (E Q x) • (Pi.single x (1 : K) : A → K) := by
    ext y
    by_cases h : y = x
    · simp [h]
    · simp [Pi.single_eq_of_ne h]
  rw [eq, map_smul, smul_eq_mul, ← hw, mul_comm (E Q x)]
  change (if w x.val ≠ 0 then w x.val * eval x.val P else 0) = w x.val * eval x.val P
  by_cases hn : w x.val = 0 <;> simp [hn]

private noncomputable def pairing (S : Finset (Pt K)) (w : Pt K → K) :
    (S → K) →ₗ[K] Module.Dual K (S → K) where
  toFun f :=
    { toFun := fun g => ∑ x : S, w x.val * f x * g x
      map_add' := by intros; simp [mul_add, sum_add_distrib]
      map_smul' := by
        intro c g
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
        exact sum_congr rfl fun _ _ => by ring }
  map_add' := by
    intro f g
    apply LinearMap.ext
    intro h
    simp [mul_add, add_mul, sum_add_distrib]
  map_smul' := by
    intro c f
    apply LinearMap.ext
    intro h
    change (∑ x : S, w x.val * (c * f x) * h x) = c * ∑ x : S, w x.val * f x * h x
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring

private noncomputable def hilb (S : Finset (Pt K)) (t : ℕ) : ℕ :=
  finrank K (LinearMap.range (ev S t))

private lemma orthogonal {S : Finset (Pt K)} {w : Pt K → K} {N : ℕ}
    (hw : Moments S w N) (t u : ℕ) (htu : t + u + 3 ≤ N) :
    hilb S t + hilb S u ≤ S.card := by
  let D := pairing S w
  have inj : Function.Injective D := by
    intro f g h
    funext x
    have e := DFunLike.congr_fun h (Pi.single x (1 : K))
    change (∑ y : S, w y.val * f y * (Pi.single x (1 : K) : S → K) y) =
      ∑ y : S, w y.val * g y * (Pi.single x (1 : K) : S → K) y at e
    simp [Pi.single_apply] at e
    exact e.resolve_right (hw.1 x.val x.property)
  have sub : LinearMap.range (D.comp (ev S u)) ≤ (LinearMap.range (ev S t)).dualAnnihilator := by
    rintro _ ⟨Q, rfl⟩
    apply (Submodule.mem_dualAnnihilator _).mpr
    rintro _ ⟨P, rfl⟩
    change (∑ x : S, w x.val * eval x.val Q.val * eval x.val P.val) = 0
    simp only [mul_assoc, ← eval_mul]
    rw [sum_coe_sort S (fun x => w x * eval x (Q.val * P.val))]
    apply hw.2
    have hP := (mem_restrictTotalDegree _ _ _).mp P.property
    have hQ := (mem_restrictTotalDegree _ _ _).mp Q.property
    have := totalDegree_mul Q.val P.val
    omega
  have ht := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range (ev S t))
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at ht
  have hle := Submodule.finrank_mono sub
  rw [LinearMap.range_comp, ← (Submodule.equivMapOfInjective D inj _).finrank_eq] at hle
  unfold hilb
  omega

private def FreeBelow (S : Finset (Pt K)) (d : ℕ) : Prop :=
  ∀ P : Pol K, P.totalDegree < d → (∀ x ∈ S, eval x P = 0) → P = 0

private lemma full {S : Finset (Pt K)} {d : ℕ} (hf : FreeBelow S d)
    (t : ℕ) (ht : t < d) : 2 * hilb S t = (t + 1) * (t + 2) := by
  have inj : Function.Injective (ev S t) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro P hp
    have hdeg := (mem_restrictTotalDegree _ _ _).mp P.property
    exact Subtype.ext (hf P.val (hdeg.trans_lt ht) fun x hx => congrFun hp ⟨x, hx⟩)
  rw [hilb, LinearMap.finrank_range_of_inj inj, plane_dimension]

/-- Test slightly off the middle so even the extremal cardinality forces
an equation. For the two smallest m one space alone suffices. -/
private lemma low_equation {S : Finset (Pt K)} {w : Pt K → K} {m : ℕ}
    (hw : Moments S w (m + 2)) (hm : 0 < m) (hs : 4 * S.card ≤ (m + 2)^2) :
    ∃ G : Pol K, G ≠ 0 ∧ (∀ x ∈ S, eval x G = 0) ∧ 2 * G.totalDegree ≤ m + 2 := by
  let r := (m + 2) / 2
  by_contra! h
  have hf : FreeBelow S (r + 1) := by
    intro P hP hz
    by_contra hn
    have := h P hn hz
    dsimp only [r] at hP
    omega
  have hr := full hf r (by omega)
  have hmid : 2 * r ≤ m + 2 ∧ m + 2 ≤ 2 * r + 1 := by unfold r; omega
  by_cases hsmall : m ≤ 2
  · have hle : hilb S r ≤ S.card := by
      have hle := (LinearMap.range (ev S r)).finrank_le
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hle
      exact hle
    have cases : (m = 1 ∧ r = 1) ∨ (m = 2 ∧ r = 2) := by omega
    rcases cases with ⟨e, f⟩ | ⟨e, f⟩ <;> rw [e] at hs <;> rw [f] at hr hle <;>
      norm_num at hr hs <;> omega
  let u := m - 1 - r
  have he : r + u + 1 = m := by unfold u; omega
  have hu := full hf u (by omega)
  have hb := orthogonal hw r u (by omega)
  rw [← he] at hs
  have gap : u + 2 ≤ r := by omega
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le gap
  rw [hj] at hs hr hb
  nlinarith only [hs, hr, hu, hb, Nat.zero_le j, Nat.zero_le (j*j)]

private lemma minimal_curve {S : Finset (Pt K)} {w : Pt K → K} {m : ℕ}
    (a : Pt K) (ha : a ∈ S) (hw : Moments S w (m + 2)) (hm : 0 < m)
    (hs : 4 * S.card ≤ (m + 2)^2) :
    ∃ G : Pol K, G ≠ 0 ∧ (∀ x ∈ S, eval x G = 0) ∧ 0 < G.totalDegree ∧
      2 * G.totalDegree ≤ m + 2 ∧ FreeBelow S G.totalDegree := by
  let p (d : ℕ) := ∃ G : Pol K, G ≠ 0 ∧ (∀ x ∈ S, eval x G = 0) ∧ G.totalDegree = d
  obtain ⟨P, hn, hz, hd⟩ := low_equation hw hm hs
  have ex : ∃ d, p d := ⟨_, P, hn, hz, rfl⟩
  obtain ⟨G, hG, hzero, he⟩ := Nat.find_spec ex
  have le := Nat.find_min' ex (show p P.totalDegree from ⟨P, hn, hz, rfl⟩)
  refine ⟨G, hG, hzero, ?_, by omega, ?_⟩
  · by_contra! h
    have eq := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
    have ha' := hzero a ha
    rw [eq, eval_C] at ha'
    exact hG (eq.trans (by rw [ha', map_zero]))
  · intro Q hQ hzeroQ
    by_contra hne
    have := Nat.find_min' ex (show p Q.totalDegree from ⟨Q, hne, hzeroQ, rfl⟩)
    omega

/-- When every equation up to degree t is a multiple of F, the kernel
embeds in the space of multiples with a quotient of degree at most t - deg F. -/
private lemma hilb_bound {S : Finset (Pt K)} (F : Pol K) (hF : F ≠ 0)
    (t : ℕ)
    (hdiv : ∀ P : Pol K, P.totalDegree ≤ t → (∀ x ∈ S, eval x P = 0) → F ∣ P) :
    (t + 1) * (t + 2) ≤ 2 * hilb S t + (t - F.totalDegree + 1) * (t - F.totalDegree + 2) := by
  let V (j : ℕ) := restrictTotalDegree (Fin 2) K j
  let E := ev S t
  let π := (V t).subtype.comp (LinearMap.ker E).subtype
  let J := (LinearMap.mulLeft K F).comp (V (t - F.totalDegree)).subtype
  have inj : Function.Injective π := fun _ _ he => Subtype.ext (Subtype.ext he)
  have sub : LinearMap.range π ≤ LinearMap.range J := by
    rintro _ ⟨x, rfl⟩
    have hx : E x.val = 0 := LinearMap.mem_ker.mp x.property
    have ht := (mem_restrictTotalDegree _ _ _).mp x.val.property
    obtain ⟨Q, hQ⟩ := hdiv x.val.val ht (fun y hy => congrFun hx ⟨y, hy⟩)
    have hdeg : Q.totalDegree ≤ t - F.totalDegree := by
      by_cases hn : Q = 0
      · simp [hn]
      rw [hQ, totalDegree_mul_of_isDomain hF hn] at ht
      omega
    exact ⟨⟨Q, (mem_restrictTotalDegree _ _ _).mpr hdeg⟩, hQ.symm⟩
  have bound := (Submodule.finrank_mono sub).trans (LinearMap.finrank_range_le J)
  rw [LinearMap.finrank_range_of_inj inj] at bound
  have rn := LinearMap.finrank_range_add_finrank_ker E
  have f₁ := plane_dimension K t
  have f₂ := plane_dimension K (t - F.totalDegree)
  dsimp only [V, E] at bound rn
  unfold hilb
  omega

/-- For a minimal irreducible equation of degree f, pair degrees f - 1
and t. The preceding bound already forces every equation of degree t
to contain the entire component, by plane Bézout. -/
private lemma prime_rich {S : Finset (Pt K)} {w : Pt K → K} (F : Pol K)
    (hir : Irreducible F) (hz : ∀ x ∈ S, eval x F = 0)
    (hf : FreeBelow S F.totalDegree) (hp : 0 < F.totalDegree)
    (L : ℕ) (hl : 2 ≤ L) (hle : F.totalDegree ≤ L)
    (hw : Moments S w (F.totalDegree + L)) :
    F.totalDegree * L ≤ S.card := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hl
  clear hl
  set f := F.totalDegree
  have h₁ := full hf (f - 1) (by omega)
  rw [show f - 1 + 1 = f by omega, show f - 1 + 2 = f + 1 by omega] at h₁
  induction t using Nat.strong_induction_on with
  | h t ih =>
    have ho := orthogonal hw (f - 1) t (by omega)
    by_cases htf : t < f
    · have h₂ := full hf t htf
      have he : f = t + 1 ∨ f = t + 2 := by omega
      rcases he with e | e <;> rw [e] at h₁ ho ⊢ <;> nlinarith only [h₁, ho, h₂]
    have ht : 0 < t := by omega
    have prev := ih (t - 1) (by omega) (by omega)
      ⟨hw.1, fun P hP => hw.2 P (by omega)⟩
    have hdiv (P : Pol K) (hP : P.totalDegree ≤ t) (h0 : ∀ x ∈ S, eval x P = 0) :
        F ∣ P := by
      by_contra hn
      have hb := (plane_bezout F P (UniqueFactorizationMonoid.irreducible_iff_prime.mp hir)
        hn S hz h0).trans (Nat.mul_le_mul_left f hP)
      rw [show 2 + (t - 1) = t + 1 by omega, Nat.mul_succ] at prev
      omega
    have h₂ := hilb_bound F hir.ne_zero t hdiv
    have eq : (t + 1) * (t + 2) + f * (f + 1) =
        (t - f + 1) * (t - f + 2) + 2 * (f * (2 + t)) := by
      have e : t = t - f + f := by omega
      have iden (v : ℕ) : (v + f + 1) * (v + f + 2) + f * (f + 1) =
          (v + 1) * (v + 2) + 2 * (f * (2 + (v + f))) := by ring
      have hh := iden (t - f)
      rw [← e] at hh
      exact hh
    change (t + 1) * (t + 2) ≤ 2 * hilb S t + (t - f + 1) * (t - f + 2) at h₂
    omega

private noncomputable def offCurve (S : Finset (Pt K)) (H : Pol K) : Finset (Pt K) :=
  S.filter fun x => eval x H ≠ 0

/-- Multiplication by H removes its zero set from the support and
subtracts precisely its degree from the index of the relation. -/
private lemma residual {S : Finset (Pt K)} {w : Pt K → K} {N d : ℕ}
    (H : Pol K) (hn : H ≠ 0) (hw : Moments S w (H.totalDegree + N))
    (hf : FreeBelow S (H.totalDegree + d)) :
    Moments (offCurve S H) (fun x => w x * eval x H) N ∧ FreeBelow (offCurve S H) d := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨hx, hne⟩ := mem_filter.mp hx
    exact mul_ne_zero (hw.1 x hx) hne
  · intro P hP
    have h := hw.2 (H * P) (by have := totalDegree_mul H P; omega)
    rw [offCurve, sum_filter]
    refine Eq.trans (sum_congr rfl ?_) h
    intro x _
    by_cases hx : eval x H = 0 <;> simp [hx, mul_assoc]
  · intro P hP hz
    have hzero : H * P = 0 := by
      apply hf
      · have := totalDegree_mul H P
        omega
      intro x hx
      rw [eval_mul]
      by_cases h : eval x H = 0
      · rw [h, zero_mul]
      · rw [hz x (mem_filter.mpr ⟨hx, h⟩), mul_zero]
    exact (mul_eq_zero.mp hzero).resolve_left hn

private def Minimal (S : Finset (Pt K)) (w : Pt K → K) (L : ℕ) (G : Pol K) : Prop :=
  G ≠ 0 ∧ (∀ x ∈ S, eval x G = 0) ∧
    FreeBelow S G.totalDegree ∧ Moments S w (G.totalDegree + L)

private lemma restrict_factor {S : Finset (Pt K)} {w : Pt K → K} {L : ℕ}
    {F H : Pol K} (h : Minimal S w L (F * H)) :
    Minimal (offCurve S H) (fun x => w x * eval x H) L F := by
  obtain ⟨hn, hz, hf, hw⟩ := h
  have hF := left_ne_zero_of_mul hn
  have hH := right_ne_zero_of_mul hn
  rw [totalDegree_mul_of_isDomain hF hH, add_comm F.totalDegree H.totalDegree] at hf hw
  rw [add_assoc] at hw
  obtain ⟨hm, hfree⟩ := residual H hH hw hf
  refine ⟨hF, ?_, hfree, hm⟩
  intro x hx
  obtain ⟨hx, he⟩ := mem_filter.mp hx
  have hzero := hz x hx
  rw [eval_mul] at hzero
  exact (mul_eq_zero.mp hzero).resolve_right he

private lemma positive_degree {F : Pol K} (hir : Irreducible F) : 0 < F.totalDegree := by
  by_contra! h
  have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
  have hn : coeff 0 F ≠ 0 := fun e => hir.ne_zero (he.trans (by rw [e, map_zero]))
  apply hir.not_isUnit
  rw [he]
  exact (isUnit_iff_ne_zero.mpr hn).map C

/-- The points off H already give the bound for F. Enlarge to the full
zero set of F so that a specified intersection point is included as well. -/
private lemma component {S : Finset (Pt K)} {w : Pt K → K} {L : ℕ}
    {F H : Pol K} (h : Minimal S w L (F * H)) (hir : Irreducible F)
    (hl : 2 ≤ L) (hle : (F * H).totalDegree ≤ L) :
    F.totalDegree * L ≤ (S.filter fun x => eval x F = 0).card := by
  have hle' := (totalDegree_le_of_dvd_of_isDomain (dvd_mul_right F H) h.1).trans hle
  obtain ⟨_, hz, hf, hw⟩ := restrict_factor h
  refine (prime_rich F hir hz hf (positive_degree hir) L hl hle' hw).trans (card_le_card ?_)
  intro x hx
  exact mem_filter.mpr ⟨(mem_filter.mp hx).1, hz x hx⟩

private lemma size_bound {S : Finset (Pt K)} {w : Pt K → K} {L : ℕ}
    (G : Pol K) (h : Minimal S w L G) (hl : 2 ≤ L) (hle : G.totalDegree ≤ L) :
    G.totalDegree * L ≤ S.card := by
  induction G using WfDvdMonoid.induction_on_irreducible generalizing S w with
  | zero => exact (h.1 rfl).elim
  | unit u hu =>
    have hd := totalDegree_le_of_dvd_of_isDomain (hu.dvd : u ∣ (1 : Pol K)) one_ne_zero
    have he : u.totalDegree = 0 := by simpa using hd
    simp [he]
  | mul H F hH hir ih =>
    have h₁ := component h hir hl hle
    have h' : Minimal S w L (H * F) := by rw [mul_comm]; exact h
    rw [totalDegree_mul_of_isDomain hir.ne_zero hH] at hle ⊢
    have h₂ := ih (restrict_factor h') (by omega)
    rw [add_mul]
    exact (Nat.add_le_add h₁ h₂).trans_eq (card_filter_add_card_filter_not
      (s := S) (fun x => eval x F = 0))

private lemma through_point (a : Pt K) (G : Pol K) (hG : G ≠ 0) (ha : eval a G = 0) :
    ∃ F : Pol K, Irreducible F ∧ eval a F = 0 ∧ F ∣ G := by
  induction G using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hG rfl).elim
  | unit u hu => exact ((hu.map (eval a)).ne_zero ha).elim
  | mul H F hH hir ih =>
    rw [eval_mul] at ha
    rcases mul_eq_zero.mp ha with h | h
    · exact ⟨F, hir, h, dvd_mul_right F H⟩
    obtain ⟨P, hp, hz, hd⟩ := ih hH h
    exact ⟨P, hp, hz, hd.trans (dvd_mul_left H F)⟩

end Green68Local

open Green68Local

theorem OMA.solution : OMA.R_Green68_green_68_variants_bounded_intersection_R1_H1_R2.H2 := by
  intro K _ A a ha m hm small hard
  obtain ⟨S, sub, haS, w, hw⟩ := get_moments A a ha m hm hard
  have hs := (Nat.mul_le_mul_left 4 (card_le_card sub)).trans small
  obtain ⟨G, hn, hz, hp, hd, hf⟩ := minimal_curve a haS hw hm hs
  let L := m + 2 - G.totalDegree
  have eq : m + 2 = G.totalDegree + L := by unfold L; omega
  have hl : 2 ≤ L := by omega
  have hle : G.totalDegree ≤ L := by omega
  rw [eq] at hw
  have hmin : Minimal S w L G := ⟨hn, hz, hf, hw⟩
  have bound := (size_bound G hmin hl hle).trans (card_le_card sub)
  refine ⟨G.totalDegree, L, hp, hle, eq, bound, ?_⟩
  obtain ⟨F, hir, hFa, dvd⟩ := through_point a G hn (hz a haS)
  refine ⟨F, hir, hFa, positive_degree hir, totalDegree_le_of_dvd_of_isDomain dvd hn,
    S.filter (fun x => eval x F = 0), (filter_subset _ _).trans sub,
    mem_filter.mpr ⟨haS, hFa⟩, ?_, fun _ hx => (mem_filter.mp hx).2⟩
  obtain ⟨H, he⟩ := dvd
  rw [he] at hmin hle
  exact component hmin hir hl hle
