import OMAReductions.R_topp_2_quadratic_kinetic_voronoi_R1

-- Credit: @bigdegenenergy

open OMA.S_topp_2_quadratic_kinetic_voronoi
open Set Filter Topology

noncomputable section

private def B (p q : Pt) : ℝ := q 0 ^ 2 + q 1 ^ 2 - (p 0 ^ 2 + p 1 ^ 2)
private def L (x p q : Pt) : ℝ := -2 * (x 0 * (q 0 - p 0) + x 1 * (q 1 - p 1))
private def H (x : Pt) (z : ℝ) (p q : Pt) : ℝ := z * B p q + L x p q
private def vec (a b : ℝ) : Pt := WithLp.toLp 2 ![a,b]
@[local simp] private lemma vec0 (a b : ℝ) : vec a b 0 = a := rfl
@[local simp] private lemma vec1 (a b : ℝ) : vec a b 1 = b := rfl
@[local simp] private lemma addc (p q : Pt) (i : Fin 2) : (p+q) i = p i + q i := rfl
@[local simp] private lemma subc (p q : Pt) (i : Fin 2) : (p-q) i = p i - q i := rfl
@[local simp] private lemma smulc (a : ℝ) (p : Pt) (i : Fin 2) : (a • p) i = a * p i := rfl
@[local simp] private lemma zeroc (i : Fin 2) : (0 : Pt) i = 0 := rfl

private lemma xyext {p q : Pt} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i <;> assumption

private lemma dsq (x p : Pt) : dist x p ^ 2 = (x 0 - p 0)^2 + (x 1 - p 1)^2 := by
  rw [EuclideanSpace.dist_eq]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

private lemma hdist (x p q : Pt) : H x 1 p q = dist x q ^ 2 - dist x p ^ 2 := by
  rw [dsq, dsq]
  unfold H B L
  ring

private lemma hself (x : Pt) (z : ℝ) (p : Pt) : H x z p p = 0 := by simp [H,B,L]
private lemma hscale (a z : ℝ) (x p q : Pt) : H (a • x) (a*z) p q = a * H x z p q := by
  simp [H,L]; ring
private lemma hadd (x y : Pt) (z w : ℝ) (p q : Pt) :
    H (x+y) (z+w) p q = H x z p q + H y w p q := by
  simp [H,L]; ring
private lemma hchain (x : Pt) (z : ℝ) (p q r : Pt) :
    H x z p r = H x z p q + H x z q r := by unfold H B L; ring
private lemma c_coord (i : Fin 2) : Continuous (fun x : Pt => x i) :=
  PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i
private lemma c_vec {X : Type*} [TopologicalSpace X] {a b : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) : Continuous (fun t => vec (a t) (b t)) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact ha
  · exact hb

private lemma c_H {X : Type*} [TopologicalSpace X] {x p q : X → Pt} {z : X → ℝ}
    (hx : Continuous x) (hz : Continuous z) (hp : Continuous p) (hq : Continuous q) :
    Continuous (fun t => H (x t) (z t) (p t) (q t)) := by
  have xp (i : Fin 2) : Continuous (fun t => x t i) := (c_coord i).comp hx
  have pp (i : Fin 2) : Continuous (fun t => p t i) := (c_coord i).comp hp
  have qp (i : Fin 2) : Continuous (fun t => q t i) := (c_coord i).comp hq
  unfold H B L
  fun_prop

private def ortho (p q : Pt) : Pt := vec (-(q 1-p 1)) (q 0-p 0)
private lemma ortho_L (p q r : Pt) : L (ortho p q) p r = -2 * orient p q r := by
  simp [ortho,L,orient]; ring
private lemma orient_self (p q : Pt) : orient p q q = 0 := by unfold orient; ring
private lemma ortho_ne {p q : Pt} (h : p ≠ q) : ortho p q ≠ 0 := by
  intro he
  have h0 := congrArg (fun x : Pt => x 0) he
  have h1 := congrArg (fun x : Pt => x 1) he
  simp [ortho] at h0 h1
  exact h (xyext (by linarith) (by linarith))

private lemma det_zero {p q r x : Pt} (hx : x ≠ 0)
    (hq : H x 0 p q = 0) (hr : H x 0 p r = 0) : orient p q r = 0 := by
  have h : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra! hh
    exact hx (xyext hh.1 hh.2)
  have hq' : x 0 * (q 0-p 0) + x 1 * (q 1-p 1) = 0 := by simpa [H,L] using hq
  have hr' : x 0 * (r 0-p 0) + x 1 * (r 1-p 1) = 0 := by simpa [H,L] using hr
  rcases h with h | h
  · apply (mul_eq_zero.mp (show x 0 * orient p q r = 0 by
      unfold orient
      linear_combination (r 1-p 1)*hq' - (q 1-p 1)*hr')).resolve_left h
  · apply (mul_eq_zero.mp (show x 1 * orient p q r = 0 by
      unfold orient
      linear_combination (q 0-p 0)*hr' - (r 0-p 0)*hq')).resolve_left h

private lemma circle_zero {p q r s x : Pt} (hq : H x 1 p q = 0) (hr : H x 1 p r = 0)
    (hs : H x 1 p s = 0) : incircle p q r s = 0 := by
  have eqn (a : Pt) (ha : H x 1 p a = 0) :
      (a 0-s 0)^2 + (a 1-s 1)^2 =
        2*(x 0-s 0)*(a 0-s 0) + 2*(x 1-s 1)*(a 1-s 1) := by
    unfold H B L at ha hs
    linear_combination ha - hs
  unfold incircle
  rw [eqn p (hself ..), eqn q hq, eqn r hr, Matrix.det_fin_three]
  simp
  <;> ring

variable {n : ℕ}
private def Weak (P : Fin n → Pt) (S : Finset (Fin n)) (i : Fin n) (x : Pt) (z : ℝ) : Prop :=
  (∀ j ∈ S, H x z (P i) (P j) = 0) ∧ ∀ j, 0 ≤ H x z (P i) (P j)

private def Strict (P : Fin n → Pt) (S : Finset (Fin n)) (i : Fin n) (x : Pt) (z : ℝ) : Prop :=
  (∀ j ∈ S, H x z (P i) (P j) = 0) ∧ ∀ j ∉ S, 0 < H x z (P i) (P j)

private lemma strict_weak {P : Fin n → Pt} {S i x z} (h : Strict P S i x z) : Weak P S i x z := by
  refine ⟨h.1, fun j => ?_⟩
  by_cases hj : j ∈ S
  · rw [h.1 _ hj]
  · exact (h.2 _ hj).le

private lemma equi_iff {M : Motion n} {t S i x} (hi : i ∈ S) :
    Equidistant M t S x ↔ Strict (fun j => M.pos j t) S i x 1 := by
  constructor
  · rintro ⟨r,he,hl⟩
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩ <;> rw [hdist]
    · rw [he j hj, he i hi, sub_self]
    · have hh := hl j hj
      rw [← he i hi] at hh
      nlinarith [dist_nonneg (x := x) (y := M.pos i t), sq_nonneg (dist x (M.pos j t) - dist x (M.pos i t))]
  · intro h
    refine ⟨dist x (M.pos i t), fun j hj => ?_, fun j hj => ?_⟩
    · have hh := h.1 j hj
      rw [hdist, sub_eq_zero] at hh
      exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hh
    · have hh := h.2 j hj
      rw [hdist] at hh
      by_contra! hn
      exact (not_lt_of_ge (pow_le_pow_left₀ dist_nonneg hn 2)) (sub_pos.mp hh)

private def Regular (P : Fin n → Pt) : Prop :=
  (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    ∀ x ≠ (0 : Pt), Weak P {i,j,k} i x 0 → False) ∧
  (∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    ∀ x, Weak P {i,j,k,l} i x 1 → False)

private lemma c_pos (M : Motion n) (i : Fin n) : Continuous (M.pos i) :=
  continuous_const.add (continuous_id.smul continuous_const)

private lemma c_vec_at {X : Type*} [TopologicalSpace X] {a b : X → ℝ} {t : X}
    (ha : ContinuousAt a t) (hb : ContinuousAt b t) : ContinuousAt (fun u => vec (a u) (b u)) t := by
  have hc : Continuous (fun p : ℝ × ℝ => vec p.1 p.2) := c_vec continuous_fst continuous_snd
  exact hc.continuousAt.comp (ha.prodMk hb)

private lemma fit {X : Type*} [TopologicalSpace X] {P : X → Fin n → Pt} {t : X}
    (hc : ∀ i, Continuous (fun u => P u i)) (inj : Function.Injective (P t))
    (gen : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → orient (P t i) (P t j) (P t k) ≠ 0)
    (i : Fin n) (U : Finset (Fin n)) (hi : i ∉ U) (hU : U.card ≤ 2)
    (x : Pt) {z : X → ℝ} (hz : Continuous z) {f : Fin n → X → ℝ}
    (hf : ∀ j, Continuous (f j)) (he : ∀ j ∈ U, H x (z t) (P t i) (P t j) = f j t) :
    ∃ y : X → Pt, ContinuousAt y t ∧ y t = x ∧
      ∀ᶠ u in 𝓝 t, ∀ j ∈ U, H (y u) (z u) (P u i) (P u j) = f j u := by
  classical
  let A (j : Fin n) (k : Fin 2) (u : X) := -2*(P u j k - P u i k)
  let F (j : Fin n) (u : X) := f j u - H x (z u) (P u i) (P u j)
  have cA (j : Fin n) (k : Fin 2) : Continuous (A j k) := by
    exact continuous_const.mul (((c_coord k).comp (hc j)).sub ((c_coord k).comp (hc i)))
  have cF (j : Fin n) : Continuous (F j) := (hf j).sub (c_H continuous_const hz (hc i) (hc j))
  have hF j (hj : j ∈ U) : F j t = 0 := sub_eq_zero.mpr (he j hj).symm
  have eval (u : X) (a b : ℝ) (j : Fin n) :
      H (x + vec a b) (z u) (P u i) (P u j) = f j u ↔ a*A j 0 u + b*A j 1 u = F j u := by
    simp [F,A,H,L]
    constructor <;> intro hh <;> linear_combination hh
  have hform : U = ∅ ∨ (∃ j, U = {j}) ∨ ∃ j k, j ≠ k ∧ U = {j,k} := by
    interval_cases h : U.card
    · exact Or.inl (Finset.card_eq_zero.mp h)
    · exact Or.inr (Or.inl (Finset.card_eq_one.mp h))
    · exact Or.inr (Or.inr (Finset.card_eq_two.mp h))
  rcases hform with rfl | ⟨j,rfl⟩ | ⟨j,k,hjk,rfl⟩
  · exact ⟨fun _ => x, continuousAt_const, rfl, by simp⟩
  · let d u := A j 0 u ^ 2 + A j 1 u ^ 2
    have hd : d t ≠ 0 := by
      intro hh
      have e0 : A j 0 t = 0 := by nlinarith [sq_nonneg (A j 1 t)]
      have e1 : A j 1 t = 0 := by nlinarith [sq_nonneg (A j 0 t)]
      simp only [A] at e0 e1
      exact hi (by simpa using inj (xyext (by linarith) (by linarith) : P t i = P t j))
    have cd : Continuous d := ((cA j 0).pow 2).add ((cA j 1).pow 2)
    let a u := F j u * A j 0 u / d u
    let b u := F j u * A j 1 u / d u
    refine ⟨fun u => x + vec (a u) (b u), continuousAt_const.add (c_vec_at
      (((cF j).mul (cA j 0)).continuousAt.div cd.continuousAt hd)
      (((cF j).mul (cA j 1)).continuousAt.div cd.continuousAt hd)), ?_, ?_⟩
    · apply xyext <;> simp [a,b,hF j (Finset.mem_singleton_self j)]
    · filter_upwards [cd.continuousAt.eventually_ne hd] with u hu j' hj'
      have : j' = j := Finset.mem_singleton.mp hj'
      subst j'
      rw [eval]
      dsimp [a,b]
      field_simp
      ring
  · have hij : i ≠ j := fun e => hi (by simp [e])
    have hik : i ≠ k := fun e => hi (by simp [e])
    let d u := A j 0 u * A k 1 u - A k 0 u * A j 1 u
    have hd : d t ≠ 0 := by
      have ee : d t = 4 * orient (P t i) (P t j) (P t k) := by dsimp [d,A,orient]; ring
      rw [ee]
      exact mul_ne_zero (by norm_num) (gen i j k hij hik hjk)
    have cd : Continuous d := ((cA j 0).mul (cA k 1)).sub ((cA k 0).mul (cA j 1))
    let a u := (F j u * A k 1 u - F k u * A j 1 u) / d u
    let b u := (A j 0 u * F k u - A k 0 u * F j u) / d u
    refine ⟨fun u => x + vec (a u) (b u), continuousAt_const.add (c_vec_at
      ((((cF j).mul (cA k 1)).sub ((cF k).mul (cA j 1))).continuousAt.div cd.continuousAt hd)
      ((((cA j 0).mul (cF k)).sub ((cA k 0).mul (cF j))).continuousAt.div cd.continuousAt hd)), ?_, ?_⟩
    · have hJ := hF j (by simp)
      have hK := hF k (by simp)
      apply xyext <;> simp [a,b,hJ,hK]
    · filter_upwards [cd.continuousAt.eventually_ne hd] with u hu l hl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl <;> rw [eval] <;> dsimp [a,b] <;> field_simp <;> dsimp [d] <;> ring

private lemma kinetic_small {P : Fin n → Pt} {i S x z} (hi : i ∈ S) (hn : x ≠ 0 ∨ z = 1)
    (hS : Weak P S i x z)
    (reg : Regular P) (hz : z = 0 ∨ z = 1)
    (b : ℕ) (hb : b = if z = 0 then 2 else 3) : S.card ≤ b := by
  classical
  by_contra! hc
  rcases hz with rfl | rfl
  · simp at hb
    have hsz : 2 ≤ (S.erase i).card := by rw [Finset.card_erase_of_mem hi]; omega
    obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq hsz
    obtain ⟨j,k,hjk,rfl⟩ := Finset.card_eq_two.mp hT
    have hj := hTS (show j ∈ ({j,k} : Finset (Fin n)) by simp)
    have hk := hTS (show k ∈ ({j,k} : Finset (Fin n)) by simp)
    exact reg.1 i j k (Ne.symm (Finset.ne_of_mem_erase hj)) (Ne.symm (Finset.ne_of_mem_erase hk)) hjk x
      (by simpa using hn) ⟨by simpa using ⟨hself x 0 (P i), hS.1 j (Finset.mem_of_mem_erase hj), hS.1 k (Finset.mem_of_mem_erase hk)⟩, hS.2⟩
  · norm_num at hb
    have hsz : 3 ≤ (S.erase i).card := by rw [Finset.card_erase_of_mem hi]; omega
    obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq hsz
    obtain ⟨j,k,l,hjk,hjl,hkl,rfl⟩ := Finset.card_eq_three.mp hT
    have hj := hTS (show j ∈ ({j,k,l} : Finset (Fin n)) by simp)
    have hk := hTS (show k ∈ ({j,k,l} : Finset (Fin n)) by simp)
    have hl := hTS (show l ∈ ({j,k,l} : Finset (Fin n)) by simp)
    exact reg.2 i j k l (Ne.symm (Finset.ne_of_mem_erase hj)) (Ne.symm (Finset.ne_of_mem_erase hk))
      (Ne.symm (Finset.ne_of_mem_erase hl)) hjk hjl hkl x
      ⟨by simpa using ⟨hself x 1 (P i), hS.1 j (Finset.mem_of_mem_erase hj), hS.1 k (Finset.mem_of_mem_erase hk), hS.1 l (Finset.mem_of_mem_erase hl)⟩, hS.2⟩

private lemma c_H_at {X : Type*} [TopologicalSpace X] {x p q : X → Pt} {z : X → ℝ} {t : X}
    (hx : ContinuousAt x t) (hz : ContinuousAt z t) (hp : ContinuousAt p t) (hq : ContinuousAt q t) :
    ContinuousAt (fun t => H (x t) (z t) (p t) (q t)) t := by
  have hh : Continuous (fun a : Pt × ℝ × Pt × Pt => H a.1 a.2.1 a.2.2.1 a.2.2.2) :=
    c_H continuous_fst (continuous_fst.comp continuous_snd)
      (continuous_fst.comp (continuous_snd.comp continuous_snd))
      (continuous_snd.comp (continuous_snd.comp continuous_snd))
  exact hh.continuousAt.comp (hx.prodMk (hz.prodMk (hp.prodMk hq)))

private def General (P : Fin n → Pt) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → orient (P i) (P j) (P k) ≠ 0

private lemma strictify {P : Fin n → Pt} {S i x z} (hi : i ∈ S)
    (inj : Function.Injective P) (gen : General P) (reg : Regular P)
    (hz : z = 0 ∨ z = 1) (hn : x ≠ 0 ∨ z = 1) (hw : Weak P S i x z) :
    ∃ y, Strict P S i y z ∧ (y ≠ 0 ∨ z = 1) := by
  classical
  let T := Finset.univ.filter fun j => H x z (P i) (P j) = 0
  have ht j : j ∈ T ↔ H x z (P i) (P j) = 0 := by simp [T]
  have hiT : i ∈ T := (ht _).2 (hself ..)
  have hST : S ⊆ T := fun j hj => (ht _).2 (hw.1 j hj)
  have hTc : T.card ≤ (if z = 0 then 2 else 3) :=
    kinetic_small hiT hn ⟨fun j hj => (ht j).1 hj, hw.2⟩ reg hz _ rfl
  have hUc : (T.erase i).card ≤ 2 := by
    rw [Finset.card_erase_of_mem hiT]
    split_ifs at hTc <;> omega
  let f (j : Fin n) (u : ℝ) : ℝ := if j ∈ S then 0 else u
  have cf j : Continuous (f j) := by
    by_cases h : j ∈ S
    · simpa [f,h] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
    · simp only [f, if_neg h]; exact continuous_id
  obtain ⟨y, cy, ey, hy⟩ := fit (t := (0 : ℝ)) (P := fun _ => P) (fun _ => continuous_const)
    inj gen i (T.erase i) (by simp) hUc x (z := fun _ => z) continuous_const cf (by
      intro j hj; rw [(ht _).1 (Finset.mem_of_mem_erase hj)]; simp [f])
  have pos : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ j : Fin n, j ∉ T → 0 < H (y u) z (P i) (P j) := by
    apply eventually_all.2
    intro j
    by_cases hj : j ∈ T
    · exact Eventually.of_forall fun _ h => (h hj).elim
    · have hpos : 0 < H x z (P i) (P j) := lt_of_le_of_ne (hw.2 j) (Ne.symm (mt (ht j).2 hj))
      exact ((continuousAt_const.eventually_lt (c_H_at cy continuousAt_const continuousAt_const continuousAt_const))
         (by simpa [ey] using hpos)).mono (fun _ h _ => h)
  have nz : ∀ᶠ u in 𝓝 (0 : ℝ), y u ≠ 0 ∨ z = 1 := by
    rcases hn with hn | hn
    · exact (cy.eventually_ne (by rwa [ey])).mono fun _ h => Or.inl h
    · exact Eventually.of_forall fun _ => Or.inr hn
  have hh := hy.and (pos.and nz)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hh
  let u := δ/2
  have hu : 0 < u := by dsimp [u]; linarith
  have hbu : u ∈ Metric.ball (0 : ℝ) δ := by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hu]; dsimp [u]; linarith
  obtain ⟨h1,h2,h3⟩ := hball hbu
  refine ⟨y u, ⟨fun j hj => ?_, fun j hj => ?_⟩, h3⟩
  · by_cases he : j = i
    · subst j; exact hself ..
    · simpa [f,hj] using h1 j (Finset.mem_erase.mpr ⟨he, hST hj⟩)
  · by_cases h : j ∈ T
    · have he : j ≠ i := fun e => hj (e ▸ hi)
      rw [h1 j (Finset.mem_erase.mpr ⟨he,h⟩)]
      simpa [f,hj] using hu
    · exact h2 j h

private lemma persist {X : Type*} [TopologicalSpace X] {P : X → Fin n → Pt} {t : X}
    (hc : ∀ i, Continuous (fun u => P u i)) (inj : Function.Injective (P t)) (gen : General (P t))
    {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) (hs : S.card ≤ 3) {x : Pt} {z : X → ℝ}
    (hz : Continuous z) (h : Strict (P t) S i x (z t)) :
    ∃ y : X → Pt, ContinuousAt y t ∧ y t = x ∧ ∀ᶠ u in 𝓝 t, Strict (P u) S i (y u) (z u) := by
  have hsz : (S.erase i).card ≤ 2 := by rw [Finset.card_erase_of_mem hi]; omega
  obtain ⟨y, cy, ey, hy⟩ := fit hc inj gen i (S.erase i) (by simp) hsz x hz (f := fun _ _ => 0)
    (fun _ => continuous_const) (fun j hj => h.1 j (Finset.mem_of_mem_erase hj))
  have hpos : ∀ᶠ u in 𝓝 t, ∀ j : Fin n, j ∉ S → 0 < H (y u) (z u) (P u i) (P u j) := by
    apply eventually_all.2
    intro j
    by_cases hj : j ∈ S
    · exact Eventually.of_forall fun _ h => (h hj).elim
    · refine (continuousAt_const.eventually_lt (c_H_at cy hz.continuousAt (hc i).continuousAt (hc j).continuousAt) ?_).mono (fun _ h _ => h)
      simpa [ey] using h.2 j hj
  refine ⟨y,cy,ey,?_⟩
  filter_upwards [hy,hpos] with u hu hp
  refine ⟨fun j hj => ?_, hp⟩
  by_cases he : j = i
  · subst j; exact hself ..
  · exact hu j (Finset.mem_erase.mpr ⟨he,hj⟩)

private lemma direction_far {M : Motion n} {t S i d} (hi : i ∈ S) (hd : d ≠ 0)
    (h : Strict (fun j => M.pos j t) S i d 0) (hs : S.card ≤ 3)
    (inj : Function.Injective (fun j => M.pos j t)) (gen : General (fun j => M.pos j t)) : FarFace M t S := by
  obtain ⟨y,_,_,hy⟩ := persist (t := (0 : ℝ)) (P := fun _ j => M.pos j t)
    (fun _ => continuous_const) inj gen hi hs continuous_id h
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hy
  let u := δ/2
  have hu : 0 < u := by dsimp [u]; linarith
  have hbu : u ∈ Metric.ball (0 : ℝ) δ := by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hu]; dsimp [u]; linarith
  have h0 : Strict (fun j => M.pos j t) S i (y u) u := hball hbu
  let x := u⁻¹ • y u
  have eq1 : u⁻¹ * u = 1 := inv_mul_cancel₀ hu.ne'
  have hx : Strict (fun j => M.pos j t) S i x 1 := by
    constructor
    · intro j hj
      rw [← eq1, hscale, h0.1 j hj, mul_zero]
    · intro j hj
      rw [← eq1, hscale]
      exact mul_pos (inv_pos.mpr hu) (h0.2 j hj)
  refine ⟨⟨i,hi⟩, fun R => ?_⟩
  let a := (|R| + ‖x‖ + 1) / ‖d‖
  have hd' := norm_pos_iff.mpr hd
  have ha : 0 < a := div_pos (by positivity) hd'
  refine ⟨x + a • d, ?_, (equi_iff hi).2 ?_⟩
  · have hb : ‖a • d‖ ≤ ‖x+a • d‖ + ‖x‖ := by
      have := norm_sub_le (x+a • d) x
      simpa [add_sub_cancel_left] using this
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha] at hb
    have he : a * ‖d‖ = |R| + ‖x‖ + 1 := div_mul_cancel₀ _ hd'.ne'
    linarith [le_abs_self R]
  · have eq j : H (x+a • d) 1 (M.pos i t) (M.pos j t) =
        H x 1 (M.pos i t) (M.pos j t) + a * H d 0 (M.pos i t) (M.pos j t) := by
      simpa only [mul_zero, add_zero] using (hadd x (a • d) 1 (a*0) (M.pos i t) (M.pos j t)).trans
        (congrArg (H x 1 (M.pos i t) (M.pos j t) + ·) (hscale a 0 d (M.pos i t) (M.pos j t)))
    constructor
    · intro j hj; rw [eq, hx.1 j hj, h.1 j hj]; ring
    · intro j hj; rw [eq]; exact add_pos (hx.2 j hj) (mul_pos ha (h.2 j hj))

private def W (P : Fin n → Pt) (S : Finset (Fin n)) (i : Fin n) (b : ℝ) : Prop :=
  ∃ (x : Pt) (z : ℝ), 0 ≤ z ∧ ‖x‖ + z = 1 ∧ z ≤ b ∧ Weak P S i x z

private lemma closed_W {X : Type*} [TopologicalSpace X] {P : X → Fin n → Pt}
    (hc : ∀ j, Continuous (fun u => P u j)) (S : Finset (Fin n)) (i : Fin n)
    {b : X → ℝ} (cb : Continuous b) : IsClosed {u | W (P u) S i (b u)} := by
  let K := Metric.closedBall (0 : Pt) 1 ×ˢ Icc (0 : ℝ) 1
  have hK : IsCompact K := (isCompact_closedBall ..).prod isCompact_Icc
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let x (a : X × K) : Pt := a.2.val.1
  let z (a : X × K) : ℝ := a.2.val.2
  have cx : Continuous x := continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
  have cz : Continuous z := continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
  let g (j : Fin n) (a : X × K) := H (x a) (z a) (P a.1 i) (P a.1 j)
  have cg j : Continuous (g j) := c_H cx cz ((hc i).comp continuous_fst) ((hc j).comp continuous_fst)
  let T : Set (X × K) := ({a | ‖x a‖ + z a = 1} ∩ {a | z a ≤ b a.1}) ∩
    ((⋂ j, ⋂ (_ : j ∈ S), {a | g j a = 0}) ∩ ⋂ j, {a | 0 ≤ g j a})
  have hT : IsClosed T := ( (isClosed_eq (cx.norm.add cz) continuous_const).inter
    (isClosed_le cz (cb.comp continuous_fst))).inter
      ((isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_eq (cg j) continuous_const).inter
        (isClosed_iInter fun j => isClosed_le continuous_const (cg j)))
  convert isClosedMap_fst_of_compactSpace T hT using 1
  ext u
  constructor
  · rintro ⟨x',z',hz,he,hb,hw⟩
    have hK' : (x',z') ∈ K := by
      refine ⟨?_, hz, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]; linarith
      · linarith [norm_nonneg x']
    refine ⟨(u,⟨(x',z'),hK'⟩), ?_, rfl⟩
    simpa [T,g,x,z,Weak] using And.intro (And.intro he hb) hw
  · rintro ⟨⟨u',⟨⟨x',z'⟩,hk⟩⟩,ht,rfl⟩
    have hh : (‖x'‖ + z' = 1 ∧ z' ≤ b u') ∧ Weak (P u') S i x' z' := by
      simpa [T,g,x,z,Weak] using ht
    exact ⟨x',z',hk.2.1,hh.1.1,hh.1.2,hh.2⟩

private lemma norm_W {M : Motion n} {t S i x b} (hi : i ∈ S)
    (hx : Equidistant M t S x) (hb : (‖x‖+1)⁻¹ ≤ b) : W (fun j => M.pos j t) S i b := by
  let a := (‖x‖+1)⁻¹
  have ha : 0 < a := inv_pos.mpr (by positivity)
  refine ⟨a • x,a,ha.le,?_,hb,?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    calc
      a * ‖x‖ + a = a * (‖x‖ + 1) := by ring
      _ = 1 := inv_mul_cancel₀ (by positivity)
  · have hw := strict_weak ((equi_iff hi).1 hx)
    have he j : H (a • x) a (M.pos i t) (M.pos j t) = a * H x 1 (M.pos i t) (M.pos j t) := by
      simpa only [mul_one] using hscale a 1 x (M.pos i t) (M.pos j t)
    refine ⟨fun j hj => ?_, fun j => ?_⟩ <;> simp only [he]
    · rw [hw.1 j hj, mul_zero]
    · exact mul_nonneg ha.le (hw.2 j)

private lemma face_W {M : Motion n} {t S i} (hi : i ∈ S) (h : Face M t S) :
    W (fun j => M.pos j t) S i 1 := by
  obtain ⟨x,hx⟩ := h.2
  exact norm_W hi hx (inv_le_one_of_one_le₀ (by linarith [norm_nonneg x]))

private lemma far_W {M : Motion n} {t S i} (hi : i ∈ S) (h : FarFace M t S) :
    W (fun j => M.pos j t) S i 0 := by
  apply (closed_W (P := fun (_ : ℝ) j => M.pos j t) (fun _ => continuous_const) S i continuous_id).mem_of_frequently_of_tendsto (f := id) (b := 𝓝 (0 : ℝ)) ?_ tendsto_id
  change ¬ (∀ᶠ u in 𝓝 (0 : ℝ), ¬ W (fun j => M.pos j t) S i u)
  intro hn
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hn
  obtain ⟨x,hx,hex⟩ := h.2 (δ/2)⁻¹
  have hpos : 0 < δ/2 := by linarith
  have hb : δ/2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hpos]; linarith
  apply hball hb
  exact norm_W hi hex ((inv_le_comm₀ (by positivity) hpos).2 (by linarith))

private lemma weak_to_local {M : Motion n} {t S i} (hi : i ∈ S)
    (inj : ∀ u : ℝ, Function.Injective (fun j => M.pos j u))
    (gen : General (fun j => M.pos j t)) (reg : Regular (fun j => M.pos j t))
    (near_gen : ∀ᶠ u in 𝓝 t, General (fun j => M.pos j u))
    {b : ℝ} (hb : b = 0 ∨ b = 1) (hw : W (fun j => M.pos j t) S i b) :
    ∀ᶠ u in 𝓝 t, if b = 0 then FarFace M u S else Face M u S := by
  obtain ⟨x,z,hz,hn,hle,hw⟩ := hw
  by_cases he : z = 0
  · subst z
    have hx : x ≠ 0 := by intro he; simp [he] at hn
    obtain ⟨d,hd,hd'⟩ := strictify hi (inj t) gen reg (Or.inl rfl) (Or.inl hx) hw
    have hd0 : d ≠ 0 := hd'.resolve_right (by norm_num)
    have hs : S.card ≤ 3 := (kinetic_small hi (Or.inl hx) hw reg (Or.inl rfl) 2 (by simp)).trans (by decide)
    obtain ⟨y,cy,ey,hy⟩ := persist (c_pos M) (inj t) gen hi hs continuous_const hd
    have hn' := cy.eventually_ne (show y t ≠ 0 by rwa [ey])
    filter_upwards [hy,hn',near_gen] with u hu hnu hgu
    have ff := direction_far hi hnu hu hs (inj u) hgu
    split_ifs
    · exact ff
    · exact ⟨ff.1, by obtain ⟨a,_,ha⟩ := ff.2 0; exact ⟨a,ha⟩⟩
  · have hpos := lt_of_le_of_ne hz (Ne.symm he)
    have hb' : b ≠ 0 := by intro e; rw [e] at hle; linarith
    simp only [if_neg hb']
    let a := z⁻¹ • x
    have ha : Weak (fun j => M.pos j t) S i a 1 := by
      have ez : z⁻¹ * z = 1 := inv_mul_cancel₀ he
      constructor
      · intro j hj; rw [← ez, hscale, hw.1 j hj, mul_zero]
      · intro j; rw [← ez, hscale]; exact mul_nonneg (inv_nonneg.mpr hz) (hw.2 j)
    obtain ⟨y,hy,_⟩ := strictify hi (inj t) gen reg (Or.inr rfl) (Or.inr rfl) ha
    have hs := kinetic_small hi (Or.inr rfl) ha reg (Or.inr rfl) 3 (by norm_num)
    obtain ⟨f,_,_,hf⟩ := persist (c_pos M) (inj t) gen hi hs continuous_const hy
    exact hf.mono fun u h => ⟨⟨i,hi⟩,f u,(equi_iff hi).2 h⟩

set_option maxHeartbeats 1000000 in
private lemma stable {M : Motion n} {t : ℝ} (hg : Generic M)
    (gen : General (fun j => M.pos j t)) (reg : Regular (fun j => M.pos j t)) : ¬ IsChange M t := by
  classical
  have inj u : Function.Injective (fun j => M.pos j u) := fun i j h => by
    by_contra hn; exact hg.1 u _ _ hn h
  have gn : ∀ᶠ u in 𝓝 t, General (fun j => M.pos j u) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun k => ?_
    by_cases h : i ≠ j ∧ i ≠ k ∧ j ≠ k
    · have cn : Continuous (fun u => orient (M.pos i u) (M.pos j u) (M.pos k u)) := by
        have cp (l : Fin n) (r : Fin 2) : Continuous (fun u => M.pos l u r) := (c_coord r).comp (c_pos M l)
        exact (((cp j 0).sub (cp i 0)).mul ((cp k 1).sub (cp i 1))).sub
          (((cp j 1).sub (cp i 1)).mul ((cp k 0).sub (cp i 0)))
      exact (cn.continuousAt.eventually_ne (gen _ _ _ h.1 h.2.1 h.2.2)).mono fun _ hu _ _ _ => hu
    · exact Eventually.of_forall fun _ a b c => (h ⟨a,b,c⟩).elim
  have local_const (b : ℝ) (hb : b = 0 ∨ b = 1) (S : Finset (Fin n)) :
      ∀ᶠ u in 𝓝 t, (if b = 0 then FarFace M u S else Face M u S) ↔
        (if b = 0 then FarFace M t S else Face M t S) := by
    by_cases hn : S.Nonempty
    · obtain ⟨i,hi⟩ := hn
      have to_W (u : ℝ) : (if b = 0 then FarFace M u S else Face M u S) → W (fun j => M.pos j u) S i b := by
        rcases hb with rfl | rfl
        · simpa using far_W (M := M) (t := u) hi
        · simpa using face_W (M := M) (t := u) hi
      by_cases hw : W (fun j => M.pos j t) S i b
      · have he := weak_to_local hi inj gen reg gn hb hw
        exact he.mono fun u hu => iff_of_true hu (he.self_of_nhds)
      · have he : ∀ᶠ u in 𝓝 t, ¬ W (fun j => M.pos j u) S i b :=
          (closed_W (c_pos M) S i (continuous_const : Continuous (fun _ : ℝ => b))).isOpen_compl.mem_nhds hw
        exact he.mono fun u hu => iff_of_false (mt (to_W u) hu) (mt (to_W t) hw)
    · exact Eventually.of_forall fun u => by
        split_ifs <;> exact iff_of_false (fun h => hn h.1) (fun h => hn h.1)
  have fc : ∀ᶠ u in 𝓝 t, combType M u = combType M t := by
    filter_upwards [eventually_all.2 (local_const 1 (Or.inr rfl)), eventually_all.2 (local_const 0 (Or.inl rfl))] with u hu hv
    unfold combType
    exact Prod.ext (funext fun s => propext (by simpa using hu s)) (funext fun s => propext (by simpa using hv s))
  rintro ⟨ε,hε,A,B,hab,hA,hB⟩
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp fc
  let a := min δ ε / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have haδ : a < δ := by dsimp [a]; linarith [min_le_left δ ε]
  have haε : a < ε := by dsimp [a]; linarith [min_le_right δ ε]
  have hleft : t-a ∈ Metric.ball t δ := by rw [Metric.mem_ball, Real.dist_eq, show t-a-t = -a by ring, abs_neg, abs_of_pos ha]; exact haδ
  have hright : t+a ∈ Metric.ball t δ := by rw [Metric.mem_ball, Real.dist_eq, show t+a-t = a by ring, abs_of_pos ha]; exact haδ
  have hL : t-a ∈ Ioo (t-ε) t := ⟨by linarith,by linarith⟩
  have hR : t+a ∈ Ioo t (t+ε) := ⟨by linarith,by linarith⟩
  exact hab ((hA _ hL).symm.trans ((hball hleft).trans ((hball hright).symm.trans (hB _ hR))))

private lemma crosses_nonzero {f : ℝ → ℝ} (h : Crosses f) : ¬ ∀ t, f t = 0 := by
  intro hz
  obtain ⟨d,hd,hx⟩ := h 0 (hz 0)
  have hh := hx (-d/2) ⟨by linarith, by linarith⟩ (d/2) ⟨by linarith, by linarith⟩
  simp [hz] at hh

private lemma translated_orient (a b c d : Pt) : orient (a+d) (b+d) (c+d) = orient a b c := by
  simp [orient] <;> ring
private lemma translated_H (a b x d : Pt) : H (x-d) 1 (a-d) (b-d) = H x 1 a b := by
  simp [H,B,L]; ring
private lemma orient_cycle (a b c : Pt) : orient a b c = orient b c a := by unfold orient; ring
private lemma orient_swap (a b c : Pt) : orient a b c = -orient b a c := by unfold orient; ring

private lemma root_encard (p : Polynomial ℝ) (hp : p ≠ 0) (k : ℕ) (hk : p.natDegree ≤ k) :
    {t : ℝ | p.eval t = 0}.encard ≤ (k : ℕ∞) := by
  classical
  have eq : {t : ℝ | p.eval t = 0} = (↑p.roots.toFinset : Set ℝ) := by
    ext t
    simp [Polynomial.mem_roots hp, Polynomial.IsRoot]
  rw [eq, Set.encard_coe_eq_coe_finsetCard]
  have h : p.roots.toFinset.card ≤ k := le_trans (Multiset.toFinset_card_le _) ((Polynomial.card_roots' p).trans hk)
  exact_mod_cast h

private lemma union_bound {ι : Type*} [Fintype ι] (E : ι → Set ℝ) (k : ℕ)
    (h : ∀ i, (E i).encard ≤ (k : ℕ∞)) :
    (⋃ i, E i).encard ≤ ((Fintype.card ι * k : ℕ) : ℕ∞) := by
  classical
  calc
    _ ≤ ∑ i, (E i).encard := Set.encard_iUnion_le_of_fintype E
    _ ≤ ∑ _i : ι, (k : ℕ∞) := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp [nsmul_eq_mul]

private def stat_center (A : Fin n → Pt) (e i j : Fin n) (x : Pt) : Prop :=
  H x 1 (A i) (A j) = 0 ∧ (∀ l ≠ e, 0 ≤ H x 1 (A i) (A l)) ∧
  ∃ k, k ≠ e ∧ orient (A i) (A j) (A k) > 0 ∧ H x 1 (A i) (A k) = 0

private lemma ortho_span {p q d : Pt} (hpq : p ≠ q) (hd : L d p q = 0) :
    ∃ a : ℝ, d = a • ortho p q := by
  have h : d 0 * (q 0-p 0) + d 1 * (q 1-p 1) = 0 := by simpa [L] using hd
  by_cases h0 : q 0 - p 0 = 0
  · have h1 : q 1 - p 1 ≠ 0 := fun he => hpq (xyext (by linarith) (by linarith))
    have hd1 : d 1 = 0 := by
      rw [h0, mul_zero, zero_add] at h
      exact (mul_eq_zero.mp h).resolve_right h1
    refine ⟨d 0 / (-(q 1-p 1)), xyext ?_ ?_⟩
    · rw [smulc,ortho,vec0,div_mul_cancel₀ _ (neg_ne_zero.mpr h1)]
    · simp [ortho,h0,hd1]
  · refine ⟨d 1 / (q 0-p 0), xyext ?_ ?_⟩
    · simp only [smulc,ortho,vec0]
      field_simp
      linarith
    · simp [ortho, div_mul_cancel₀ _ h0]

private lemma stat_center_unique {A : Fin n → Pt} {e i j x y} (hij : A i ≠ A j)
    (hx : stat_center A e i j x) (hy : stat_center A e i j y) : x = y := by
  have dif (r : Pt) : L (y-x) (A i) r = H y 1 (A i) r - H x 1 (A i) r := by
    simp [L,H]; ring
  obtain ⟨a,ha⟩ := ortho_span hij (by rw [dif,hy.1,hx.1,sub_zero])
  have eq (r : Pt) : H y 1 (A i) r - H x 1 (A i) r = a * (-2 * orient (A i) (A j) r) := by
    rw [← dif,ha,← ortho_L]
    simp [L]; ring
  obtain ⟨k,hke,hko,hkx⟩ := hx.2.2
  obtain ⟨l,hle,hlo,hly⟩ := hy.2.2
  have h1 := eq (A k)
  have h2 := eq (A l)
  rw [hkx,sub_zero] at h1
  rw [hly,zero_sub] at h2
  have h1' : a ≤ 0 := by
    by_contra! h
    linarith [mul_neg_of_pos_of_neg h (show -2 * orient (A i) (A j) (A k) < 0 by linarith), hy.2.1 k hke]
  have h2' : 0 ≤ a := by
    by_contra! h
    linarith [mul_pos_of_neg_of_neg h (show -2 * orient (A i) (A j) (A l) < 0 by linarith), hx.2.1 l hle]
  rw [le_antisymm h1' h2', zero_smul, sub_eq_zero] at ha
  exact ha.symm

private lemma regular_inf {P : Fin n → Pt} (g : General P) :
    ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ x ≠ (0 : Pt), Weak P {i,j,k} i x 0 → False := by
  intro i j k hij hik hjk x hx hw
  exact g i j k hij hik hjk (det_zero hx (hw.1 j (by simp)) (hw.1 k (by simp)))

private lemma weak_rebase {P : Fin n → Pt} {S i j x z} (hj : j ∈ S) (h : Weak P S i x z) : Weak P S j x z := by
  have eq (l : Fin n) : H x z (P i) (P l) = H x z (P j) (P l) := by
    rw [hchain x z (P i) (P j),h.1 j hj,zero_add]
  exact ⟨fun l hl => eq l ▸ h.1 l hl, fun l => eq l ▸ h.2 l⟩

set_option maxHeartbeats 1700000 in
private lemma outlier_bound (M : Motion n) (hg : Generic M) (w : Pt) (e : Fin n)
    (hw : ∀ i ≠ e, M.v i = w) : {t : ℝ | IsChange M t}.encard ≤ ((3 * n ^ 2 : ℕ) : ℕ∞) := by
  classical
  let P (t : ℝ) (i : Fin n) := M.pos i t - t • w
  let v := M.v e - w
  have hp (t : ℝ) (i : Fin n) (hi : i ≠ e) : P t i = M.a i := by
    simp [P, Motion.pos, hw i hi]
  have he (t : ℝ) : P t e = M.a e + t • v := by
    dsimp [P,v,Motion.pos]; module
  have back (t : ℝ) (i : Fin n) : M.pos i t = P t i + t • w := by simp [P]
  have or_tr (t : ℝ) (i j k : Fin n) : orient (M.pos i t) (M.pos j t) (M.pos k t) = orient (P t i) (P t j) (P t k) := by
    conv_lhs => rw [back t i, back t j, back t k]
    exact translated_orient ..
  have htH (t : ℝ) (i j : Fin n) (x : Pt) :
      H (x - t • w) 1 (P t i) (P t j) = H x 1 (M.pos i t) (M.pos j t) := translated_H ..
  have stat_inj (i j : Fin n) (h : i ≠ j) : M.a i ≠ M.a j := by
    simpa [Motion.pos] using hg.1 0 i j h
  have stat_gen (i j k : Fin n) (ie : i ≠ e) (je : j ≠ e) (ke : k ≠ e)
      (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : orient (M.a i) (M.a j) (M.a k) ≠ 0 := by
    intro hz
    apply crosses_nonzero (hg.2.1 i j k hij hik hjk)
    intro t; rwa [or_tr,hp t i ie,hp t j je,hp t k ke]
  have stat_no_four (i j k l : Fin n) (ie : i ≠ e) (je : j ≠ e) (ke : k ≠ e) (le : l ≠ e)
      (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
      (x : Pt) (hq : H x 1 (M.a i) (M.a j) = 0) (hr : H x 1 (M.a i) (M.a k) = 0)
      (hs : H x 1 (M.a i) (M.a l) = 0) : False := by
    apply crosses_nonzero (hg.2.2.1 i j k l hij hik hil hjk hjl hkl)
    intro t
    apply circle_zero (x := x+t • w)
    · rw [← htH,add_sub_cancel_right,hp t i ie,hp t j je]; exact hq
    · rw [← htH,add_sub_cancel_right,hp t i ie,hp t k ke]; exact hr
    · rw [← htH,add_sub_cancel_right,hp t i ie,hp t l le]; exact hs
  let col (p : Fin n × Fin n) : Set ℝ := if p.1 ≠ e ∧ p.2 ≠ e ∧ p.1 ≠ p.2 then
    {t | orient (M.a p.1) (M.a p.2) (P t e) = 0} else ∅
  have hc (p : Fin n × Fin n) : (col p).encard ≤ 1 := by
    by_cases h : p.1 ≠ e ∧ p.2 ≠ e ∧ p.1 ≠ p.2
    · let a := (M.a p.2 0-M.a p.1 0)*v 1 - (M.a p.2 1-M.a p.1 1)*v 0
      let b := orient (M.a p.1) (M.a p.2) (M.a e)
      let f : Polynomial ℝ := Polynomial.C a * Polynomial.X + Polynomial.C b
      have ev (t : ℝ) : f.eval t = orient (M.a p.1) (M.a p.2) (P t e) := by
        rw [he]; simp [f,a,b,orient]; ring
      have nz : f ≠ 0 := by
        intro hh
        apply crosses_nonzero (hg.2.1 p.1 p.2 e h.2.2 h.1 h.2.1)
        intro t
        rw [or_tr,hp t _ h.1,hp t _ h.2.1,← ev,hh,Polynomial.eval_zero]
      simpa only [col,if_pos h,ev, Nat.cast_one] using root_encard f nz 1 Polynomial.natDegree_linear_le
    · simp [col,h]
  let cir (p : Fin n × Fin n) : Set ℝ := if p.1 ≠ e ∧ p.2 ≠ e ∧ p.1 ≠ p.2 then
    {t | ∃ x, stat_center M.a e p.1 p.2 x ∧ H x 1 (M.a p.1) (P t e) = 0} else ∅
  have hcir (p : Fin n × Fin n) : (cir p).encard ≤ 2 := by
    by_cases h : p.1 ≠ e ∧ p.2 ≠ e ∧ p.1 ≠ p.2
    · by_cases h' : ∃ x, stat_center M.a e p.1 p.2 x
      · obtain ⟨x,hx⟩ := h'
        obtain ⟨k,hke,hko,hkx⟩ := hx.2.2
        have hik : p.1 ≠ k := by intro ee; rw [← ee] at hko; simp [orient] at hko
        have hjk : p.2 ≠ k := by intro ee; rw [← ee,orient_self] at hko; exact (lt_irrefl 0) hko
        let a := v 0 ^ 2 + v 1 ^ 2
        let b := 2 * ((M.a e 0 - x 0)*v 0 + (M.a e 1 - x 1)*v 1)
        let c := H x 1 (M.a p.1) (M.a e)
        let f : Polynomial ℝ := Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c
        have ev (t : ℝ) : f.eval t = H x 1 (M.a p.1) (P t e) := by
          rw [he]; simp [f,a,b,c,H,B,L]; ring
        have nz : f ≠ 0 := by
          intro hh
          apply crosses_nonzero (hg.2.2.1 p.1 p.2 k e h.2.2 hik h.1 hjk h.2.1 hke)
          intro t
          apply circle_zero (x := x+t • w)
          · rw [← htH,add_sub_cancel_right,hp t _ h.1,hp t _ h.2.1]; exact hx.1
          · rw [← htH,add_sub_cancel_right,hp t _ h.1,hp t _ hke]; exact hkx
          · rw [← htH,add_sub_cancel_right,hp t _ h.1,← ev,hh,Polynomial.eval_zero]
        have sub : cir p ⊆ {t : ℝ | f.eval t = 0} := by
          intro t ht
          obtain ⟨y,hy,hy'⟩ : ∃ y, stat_center M.a e p.1 p.2 y ∧ H y 1 (M.a p.1) (P t e) = 0 := by
            simpa only [cir,if_pos h,mem_setOf_eq] using ht
          have eq := stat_center_unique (stat_inj _ _ h.2.2) hx hy
          simpa only [mem_setOf_eq,ev,eq] using hy'
        exact (encard_mono sub).trans (by exact_mod_cast root_encard f nz 2 Polynomial.natDegree_quadratic_le)
      · have eq : cir p = ∅ := by ext t; simp only [cir,if_pos h,mem_setOf_eq,mem_empty_iff_false, iff_false]; exact fun ⟨x,hx,_⟩ => h' ⟨x,hx⟩
        simp [eq]
    · simp [cir,h]
  have covers : {t : ℝ | IsChange M t} ⊆ (⋃ p, col p) ∪ (⋃ p, cir p) := by
    intro t ht
    by_contra hn
    have hn' : t ∉ (⋃ p, col p) ∧ t ∉ (⋃ p, cir p) :=
      ⟨fun h => hn (Or.inl h), fun h => hn (Or.inr h)⟩
    have noCol (i j : Fin n) (ie : i ≠ e) (je : j ≠ e) (hij : i ≠ j) :
        orient (M.a i) (M.a j) (P t e) ≠ 0 := by
      intro hz
      exact hn'.1 (mem_iUnion.mpr ⟨(i,j), by simpa [col,ie,je,hij] using hz⟩)
    have gen : General (fun j => M.pos j t) := by
      intro i j k hij hik hjk
      rw [or_tr]
      by_cases ie : i = e
      · subst i
        rw [orient_cycle, hp t j hij.symm, hp t k hik.symm]
        exact noCol j k hij.symm hik.symm hjk
      by_cases je : j = e
      · subst j
        rw [orient_cycle, orient_cycle (P t e), hp t k hjk.symm, hp t i ie]
        exact noCol k i hjk.symm ie hik.symm
      rw [hp t i ie,hp t j je]
      by_cases ke : k = e
      · subst k; exact noCol i j ie je hij
      · rw [hp t k ke]; exact stat_gen i j k ie je ke hij hik hjk
    apply stable hg gen ⟨regular_inf gen, ?_⟩ ht
    intro i j k l hij hik hil hjk hjl hkl x hweak
    let S : Finset (Fin n) := {i,j,k,l}
    have hS : S.card = 4 := by simp [S,hij,hik,hil,hjk,hjl,hkl]
    by_cases eh : e ∈ S
    · have h3 : (S.erase e).card = 3 := by rw [Finset.card_erase_of_mem eh,hS]
      obtain ⟨a,b,c,hab,hac,hbc,habc⟩ := Finset.card_eq_three.mp h3
      have mm (r : Fin n) (hr : r ∈ ({a,b,c} : Finset (Fin n))) : r ≠ e ∧ r ∈ S := Finset.mem_erase.mp (habc ▸ hr)
      have ma := mm a (by simp)
      have mb := mm b (by simp)
      have mc := mm c (by simp)
      let y := x - t • w
      have build (p q r : Fin n) (mp : p ≠ e ∧ p ∈ S) (mq : q ≠ e ∧ q ∈ S) (mr : r ≠ e ∧ r ∈ S)
          (hpq : p ≠ q) (ho : 0 < orient (M.a p) (M.a q) (M.a r)) : False := by
        have h := weak_rebase mp.2 hweak
        have hs (u : Fin n) (hu : u ≠ e) : H y 1 (M.a p) (M.a u) = H x 1 (M.pos p t) (M.pos u t) := by
          rw [← htH,hp t p mp.1,hp t u hu]
        have hcenter : stat_center M.a e p q y := ⟨(hs q mq.1).trans (h.1 q mq.2),
          fun u hu => (hs u hu).symm ▸ h.2 u, ⟨r,mr.1,ho,(hs r mr.1).trans (h.1 r mr.2)⟩⟩
        have he' : H y 1 (M.a p) (P t e) = 0 := by rw [← hp t p mp.1,htH]; exact h.1 e eh
        apply hn'.2 (mem_iUnion.mpr ⟨(p,q),?_⟩)
        have hpair : (p,q).1 ≠ e ∧ (p,q).2 ≠ e ∧ (p,q).1 ≠ (p,q).2 := ⟨mp.1,mq.1,hpq⟩
        rw [show cir (p,q) = _ from if_pos hpair]
        exact ⟨y,hcenter,he'⟩
      rcases lt_or_gt_of_ne (stat_gen a b c ma.1 mb.1 mc.1 hab hac hbc) with h | h
      · apply build b a c mb ma mc hab.symm
        rw [orient_swap (M.a b)]; linarith
      · exact build a b c ma mb mc hab h
    · have ie : i ≠ e := by intro eq; apply eh; simp [S,← eq]
      have je : j ≠ e := by intro eq; apply eh; simp [S,← eq]
      have ke : k ≠ e := by intro eq; apply eh; simp [S,← eq]
      have le : l ≠ e := by intro eq; apply eh; simp [S,← eq]
      apply stat_no_four i j k l ie je ke le hij hik hil hjk hjl hkl (x-t • w)
      · rw [← hp t i ie,← hp t j je,htH]; exact hweak.1 j (by simp)
      · rw [← hp t i ie,← hp t k ke,htH]; exact hweak.1 k (by simp)
      · rw [← hp t i ie,← hp t l le,htH]; exact hweak.1 l (by simp)
  refine (encard_mono covers).trans ((encard_union_le ..).trans ?_)
  have b1 := union_bound col 1 (by simpa using hc)
  have b2 := union_bound cir 2 (by exact_mod_cast hcir)
  refine (add_le_add b1 b2).trans ?_
  push_cast [Fintype.card_prod, Fintype.card_fin]
  ring_nf
  exact le_rfl

theorem OMA.solution : OMA.R_topp_2_quadratic_kinetic_voronoi_R1.H1 := by
  intro n M hg h
  obtain ⟨w,E,hE,hw⟩ := h
  classical
  by_cases hn : n = 0
  · subst n
    have h' : {t : ℝ | IsChange M t} = ∅ := by
      ext t
      simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
      exact stable hg (fun i => Fin.elim0 i) ⟨(fun i => Fin.elim0 i), (fun i => Fin.elim0 i)⟩
    simp [h']
  have he : ∃ e : Fin n, ∀ i ≠ e, M.v i = w := by
    by_cases h : E.Nonempty
    · obtain ⟨e,he⟩ := h
      exact ⟨e,fun i hi => hw i (fun hm => hi ((Finset.card_le_one.mp hE) i hm e he))⟩
    · exact ⟨⟨0,Nat.pos_of_ne_zero hn⟩,fun i _ => hw i (fun hm => h ⟨i,hm⟩)⟩
  obtain ⟨e,he⟩ := he
  exact outlier_bound M hg w e he
