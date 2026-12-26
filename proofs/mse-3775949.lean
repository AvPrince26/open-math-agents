import OMAStatements.S_mse_3775949
import Mathlib

namespace OMA_mse3775949_O
open OMA.S_mse_3775949 Equiv Equiv.Perm Finset

variable {n : ℕ}

lemma turn1 {a b c : Fin n} (h1 : a ≠ b) (h2 : b ≠ c) (h3 : c ≠ a) : turn a b c a = b := by
  simp [turn, swap_apply_of_ne_of_ne h1 h3.symm]
lemma turn2 {a b c : Fin n} (h2 : b ≠ c) (h3 : c ≠ a) : turn a b c b = c := by
  simp [turn, swap_apply_of_ne_of_ne h3 h2.symm]
lemma turn3 {a b c : Fin n} : turn a b c c = a := by
  simp [turn]
lemma turn0 {a b c x : Fin n} (h1 : x ≠ a) (h2 : x ≠ b) (h3 : x ≠ c) : turn a b c x = x := by
  simp [turn, swap_apply_of_ne_of_ne h2 h3, swap_apply_of_ne_of_ne h1 h2]

/-- words inside `U`. -/
def W (T : System3 n) (U : Finset (Fin n)) (g : Perm (Fin n)) (k : ℕ) : Prop :=
  Word T g k ∧ sign g = 1 ∧ ∀ x, x ∉ U → g x = x

lemma W.one {T : System3 n} {U : Finset (Fin n)} : W T U 1 0 := ⟨Word.one, by simp, by simp⟩

lemma W.mul {T : System3 n} {U : Finset (Fin n)} {g h : Perm (Fin n)} {i j : ℕ}
    (hg : W T U g i) (hh : W T U h j) : W T U (g * h) (i + j) := by
  refine ⟨Word.mul hg.1 hh.1, by simp [hg.2.1, hh.2.1], fun x hx => ?_⟩
  rw [Perm.mul_apply, hh.2.2 x hx, hg.2.2 x hx]

lemma W.mono {T : System3 n} {U V : Finset (Fin n)} {g : Perm (Fin n)} {i : ℕ}
    (hg : W T U g i) (h : U ⊆ V) : W T V g i :=
  ⟨hg.1, hg.2.1, fun x hx => hg.2.2 x (fun h' => hx (h h'))⟩

lemma W.turn {T : System3 n} (hT : Triangles T) {U : Finset (Fin n)} {a b c : Fin n}
    (h : T a b c) (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) : W T U (turn a b c) 1 := by
  obtain ⟨h1, h2, h3, -, -⟩ := hT a b c h
  refine ⟨Word.step h, by simp [OMA.S_mse_3775949.turn, sign_swap h1, sign_swap h2],
    fun x hx => turn0 ?_ ?_ ?_⟩ <;> (rintro rfl; contradiction)

lemma word_inv {T : System3 n} (hT : Triangles T) {g : Perm (Fin n)} {k : ℕ}
    (h : Word T g k) : Word T g⁻¹ k := by
  induction h with
  | one => simpa using Word.one
  | step h =>
    rename_i a b c
    have : (turn a b c)⁻¹ = turn c b a := by
      simp [turn, mul_inv_rev, swap_comm]
    rw [this]; exact Word.step (hT _ _ _ h).2.2.2.2
  | mul _ _ h1 h2 => rw [mul_inv_rev, add_comm]; exact Word.mul h2 h1
  | more _ h1 h2 => exact Word.more h2 h1

lemma rot {T : System3 n} (hT : Triangles T) {a b c : Fin n} (h : T a b c) : T b c a :=
  (hT _ _ _ h).2.2.2.1
lemma flp {T : System3 n} (hT : Triangles T) {a b c : Fin n} (h : T a b c) : T c b a :=
  (hT _ _ _ h).2.2.2.2

open Classical in
noncomputable def ball (T : System3 n) (U : Finset (Fin n)) (x : Fin n) : ℕ → Finset (Fin n)
  | 0 => {x}
  | i+1 => ball T U x i ∪ U.filter (fun y => ∃ a ∈ ball T U x i, ∃ c ∈ U, T a y c)

lemma ball_succ {T : System3 n} {U : Finset (Fin n)} {x y : Fin n} {i : ℕ} :
    y ∈ ball T U x (i+1) ↔ y ∈ ball T U x i ∨ (y ∈ U ∧ ∃ a ∈ ball T U x i, ∃ c ∈ U, T a y c) := by
  simp [ball]

lemma ball_sub {T : System3 n} {U : Finset (Fin n)} {x : Fin n} (hx : x ∈ U) (i : ℕ) :
    ball T U x i ⊆ U := by
  induction i with
  | zero => simpa [ball] using hx
  | succ i ih =>
    intro y hy
    rcases ball_succ.1 hy with h | h
    · exact ih h
    · exact h.1

lemma ball_x {T : System3 n} {U : Finset (Fin n)} {x : Fin n} (i : ℕ) : x ∈ ball T U x i := by
  induction i with
  | zero => simp [ball]
  | succ i ih => exact ball_succ.2 (Or.inl ih)

lemma ball_new {T : System3 n} {U : Finset (Fin n)} (hJ : Joined T U) {x : Fin n}
    (hx : x ∈ U) (i : ℕ) (h : ball T U x i ≠ U) :
    ∃ a ∈ ball T U x i, ∃ z ∈ U, z ∉ ball T U x i ∧ ∃ c ∈ U, T a z c := by
  by_contra hc
  push Not at hc
  apply h
  refine Subset.antisymm (ball_sub hx i) (fun y hy => ?_)
  refine hJ (fun z => z ∈ ball T U x i) ?_ x y hx hy (ball_x i)
  intro a b c hT ha hb hcc hP
  by_contra hb'
  exact hc a hP b hb hb' c hcc hT

lemma ball_card {T : System3 n} (hT : Triangles T) {U : Finset (Fin n)} (hJ : Joined T U)
    {x : Fin n} (hx : x ∈ U) : ∀ i : ℕ,
    ball T U x i = U ∨ 3 * i + 2 ≤ 2 * (ball T U x i).card
  | 0 => by right; simp [ball]
  | 1 => by
    by_cases h : ball T U x 0 = U
    · left
      refine Subset.antisymm (ball_sub hx 1) (fun y hy => ball_succ.2 (Or.inl (by rw [h]; exact hy)))
    right
    obtain ⟨a, ha, z, hz, hz', c, hc, ht⟩ := ball_new hJ hx 0 h
    have hd := hT _ _ _ ht
    have : ({a, z, c} : Finset (Fin n)) ⊆ ball T U x 1 := by
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact ball_succ.2 (Or.inl ha)
      · exact ball_succ.2 (Or.inr ⟨hz, a, ha, c, hc, ht⟩)
      · exact ball_succ.2 (Or.inr ⟨hc, a, ha, z, hz, rot hT (flp hT (rot hT (rot hT (rot hT ht)))) |> fun h => by
          first | exact h | exact rot hT h | exact rot hT (rot hT h)⟩)
    have h3 := card_le_card this
    rw [card_eq_three.2 ⟨a, z, c, hd.1, hd.2.2.1.symm, hd.2.1, rfl⟩] at h3
    omega
  | i+2 => by
    by_cases h : ball T U x (i+1) = U
    · left
      refine Subset.antisymm (ball_sub hx _) (fun y hy => ball_succ.2 (Or.inl (by rw [h]; exact hy)))
    right
    have h0 : 3 * i + 2 ≤ 2 * (ball T U x i).card := by
      rcases ball_card hT hJ hx i with h' | h'
      · exact absurd (Subset.antisymm (ball_sub hx _)
          (fun y hy => ball_succ.2 (Or.inl (by rw [h']; exact hy)))) h
      · exact h'
    obtain ⟨a, ha, z, hz, hz', c, hc, ht⟩ := ball_new hJ hx _ h
    have hd := hT _ _ _ ht
    have haU := ball_sub hx _ ha
    have hacz : T a c z := rot hT (flp hT ht) |> fun h => by
          first | exact h | exact rot hT h | exact rot hT (rot hT h)
    have ha0 : a ∉ ball T U x i := fun h' => hz' (ball_succ.2 (Or.inr ⟨hz, a, h', c, hc, ht⟩))
    have hc0 : c ∉ ball T U x i := fun h' =>
      hz' (ball_succ.2 (Or.inr ⟨hz, c, h', a, haU, flp hT ht⟩))
    have hz0 : z ∉ ball T U x i := fun h' => hz' (ball_succ.2 (Or.inl h'))
    have hsub : ball T U x i ∪ {a, z, c} ⊆ ball T U x (i+2) := by
      intro y hy
      simp only [mem_union, mem_insert, mem_singleton] at hy
      rcases hy with hy | rfl | rfl | rfl
      · exact ball_succ.2 (Or.inl (ball_succ.2 (Or.inl hy)))
      · exact ball_succ.2 (Or.inl ha)
      · exact ball_succ.2 (Or.inr ⟨hz, a, ha, c, hc, ht⟩)
      · exact ball_succ.2 (Or.inr ⟨hc, a, ha, z, hz, hacz⟩)
    have h3 := card_le_card hsub
    rw [card_union_of_disjoint (by simp [ha0, hc0, hz0]),
      card_eq_three.2 ⟨a, z, c, hd.1, hd.2.2.1.symm, hd.2.1, rfl⟩] at h3
    omega

lemma ball_move {T : System3 n} (hT : Triangles T) {U : Finset (Fin n)}
    {x : Fin n} (hx : x ∈ U) (i : ℕ) : ∀ y ∈ ball T U x i, ∃ g k, W T U g k ∧ k ≤ i ∧ g x = y := by
  induction i with
  | zero => intro y hy; simp [ball] at hy; subst hy; exact ⟨1, 0, W.one, le_rfl, rfl⟩
  | succ i ih =>
    intro y hy
    rcases ball_succ.1 hy with h | ⟨hyU, a, ha, c, hc, ht⟩
    · obtain ⟨g, k, h1, h2, h3⟩ := ih y h
      exact ⟨g, k, h1, by omega, h3⟩
    · obtain ⟨g, k, h1, h2, h3⟩ := ih a ha
      have hd := hT _ _ _ ht
      exact ⟨turn a y c * g, 1 + k, (W.turn hT ht (ball_sub hx _ ha) hyU hc).mul h1, by omega,
        by rw [Perm.mul_apply, h3, turn1 hd.1 hd.2.1 hd.2.2.1]⟩

lemma transport {T : System3 n} (hT : Triangles T) {U : Finset (Fin n)} (hJ : Joined T U)
    {x y : Fin n} (hx : x ∈ U) (hy : y ∈ U) :
    ∃ g k, W T U g k ∧ 3 * k + 2 ≤ 2 * U.card ∧ g x = y := by
  classical
  have hex : ∃ i, ball T U x i = U := by
    refine ⟨U.card, ?_⟩
    rcases ball_card hT hJ hx U.card with h | h
    · exact h
    · have := card_le_card (ball_sub (T := T) hx U.card); omega
  have hs := Nat.find_spec hex
  have hb : 3 * Nat.find hex + 2 ≤ 2 * U.card := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
    · have : 0 < U.card := card_pos.2 ⟨x, hx⟩
      omega
    · obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := ⟨Nat.find hex - 1, by omega⟩
      have hne : ball T U x j ≠ U := Nat.find_min hex (by omega)
      rw [hj]
      -- sharpen using ball (j+1) = U
      rcases j with _ | j
      · obtain ⟨a, ha, z, hz, hz', c, hc, ht⟩ := ball_new hJ hx 0 hne
        have hd := hT _ _ _ ht
        have : ({a, z, c} : Finset (Fin n)) ⊆ U := by
          intro y hy
          simp only [mem_insert, mem_singleton] at hy
          rcases hy with rfl | rfl | rfl
          · exact ball_sub hx _ ha
          · exact hz
          · exact hc
        have h3 := card_le_card this
        rw [card_eq_three.2 ⟨a, z, c, hd.1, hd.2.2.1.symm, hd.2.1, rfl⟩] at h3
        omega
      · obtain ⟨a, ha, z, hz, hz', c, hc, ht⟩ := ball_new hJ hx _ hne
        have hd := hT _ _ _ ht
        have haU := ball_sub hx _ ha
        have ha0 : a ∉ ball T U x j := fun h' => hz' (ball_succ.2 (Or.inr ⟨hz, a, h', c, hc, ht⟩))
        have hc0 : c ∉ ball T U x j := fun h' =>
          hz' (ball_succ.2 (Or.inr ⟨hz, c, h', a, haU, flp hT ht⟩))
        have hz0 : z ∉ ball T U x j := fun h' => hz' (ball_succ.2 (Or.inl h'))
        have hsub : ball T U x j ∪ {a, z, c} ⊆ U := by
          intro y hy
          simp only [mem_union, mem_insert, mem_singleton] at hy
          rcases hy with hy | rfl | rfl | rfl
          · exact ball_sub hx _ hy
          · exact haU
          · exact hz
          · exact hc
        have h3 := card_le_card hsub
        rw [card_union_of_disjoint (by simp [ha0, hc0, hz0]),
          card_eq_three.2 ⟨a, z, c, hd.1, hd.2.2.1.symm, hd.2.1, rfl⟩] at h3
        rcases ball_card hT hJ hx j with h' | h'
        · rw [h'] at ha0; exact absurd haU ha0
        · omega
  obtain ⟨g, k, h1, h2, h3⟩ := ball_move hT hx _ y (hs.symm ▸ hy)
  exact ⟨g, k, h1, by omega, h3⟩

inductive Good (T : System3 n) : Finset (Fin n) → Prop
  | base {a b c} : T a b c → Good T {a, b, c}
  | one {U a b v} : Good T U → a ∈ U → b ∈ U → v ∉ U → T a b v → Good T (insert v U)
  | two {U a v w} : Good T U → a ∈ U → v ∉ U → w ∉ U → T a v w → Good T (insert v (insert w U))

lemma Good.joined {T : System3 n} (hT : Triangles T) {U : Finset (Fin n)} (h : Good T U) :
    Joined T U := by
  induction h with
  | base h =>
    intro P hP x y hx hy
    have k1 := hP _ _ _ h (by simp) (by simp) (by simp)
    have k2 := hP _ _ _ (rot hT h) (by simp) (by simp) (by simp)
    have k3 := hP _ _ _ (rot hT (rot hT h)) (by simp) (by simp) (by simp)
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> tauto
  | @one U a b v h ha hb hv ht ih =>
    intro P hP x y hx hy
    have hU := ih P (fun a b c h1 h2 h3 h4 => hP a b c h1 (by simp [h2]) (by simp [h3]) (by simp [h4]))
    have k1 := hP _ _ _ (rot hT ht) (by simp [hb]) (by simp) (by simp [ha])
    have k2 := hP _ _ _ (rot hT (rot hT ht)) (by simp) (by simp [ha]) (by simp [hb])
    have k0 := hU a b ha hb
    simp only [mem_insert] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · tauto
    · have := hU a y ha hy; tauto
    · have := hU x b hx hb; tauto
    · exact hU x y hx hy
  | @two U a v w h ha hv hw ht ih =>
    intro P hP x y hx hy
    have hU := ih P (fun a b c h1 h2 h3 h4 => hP a b c h1 (by simp [h2]) (by simp [h3]) (by simp [h4]))
    have k1 := hP _ _ _ ht (by simp [ha]) (by simp) (by simp)
    have k2 := hP _ _ _ (rot hT ht) (by simp) (by simp) (by simp [ha])
    have k3 := hP _ _ _ (rot hT (rot hT ht)) (by simp) (by simp [ha]) (by simp)
    simp only [mem_insert] at hx hy
    have hx' : P x → P a := by
      rcases hx with rfl | rfl | hx
      · tauto
      · tauto
      · exact hU x a hx ha
    have hy' : P a → P y := by
      rcases hy with rfl | rfl | hy
      · tauto
      · tauto
      · exact hU a y ha hy
    exact hy' ∘ hx'

lemma Good.card {T : System3 n} (hT : Triangles T) {U : Finset (Fin n)} (h : Good T U) :
    3 ≤ U.card := by
  induction h with
  | base h =>
    have hd := hT _ _ _ h
    rw [card_eq_three.2 ⟨_, _, _, hd.1, hd.2.2.1.symm, hd.2.1, rfl⟩]
  | one _ _ _ _ _ ih => exact ih.trans (card_le_card (subset_insert _ _))
  | two _ _ _ _ _ ih =>
    exact ih.trans (card_le_card ((subset_insert _ _).trans (subset_insert _ _)))

lemma Good.nbr {T : System3 n} (hT : Triangles T) {U : Finset (Fin n)} (h : Good T U)
    {a : Fin n} (ha : a ∈ U) : ∃ b ∈ U, ∃ c ∈ U, T a b c := by
  have h3 := h.card hT
  have hne : ball T U a 0 ≠ U := by
    intro h'; rw [← h'] at h3; simp [ball] at h3
  obtain ⟨a', ha', z, hz, -, c, hc, ht⟩ := ball_new (h.joined hT) ha 0 hne
  simp [ball] at ha'
  subst ha'
  exact ⟨z, hz, c, hc, ht⟩

lemma two_step {T : System3 n} (hT : Triangles T) {U : Finset (Fin n)} (h : Good T U)
    {a v w x y : Fin n} (ha : a ∈ U) (hv : v ∉ U) (hw : w ∉ U) (ht : T a v w)
    (hx : x ∈ insert v (insert w U)) (hy : y ∈ insert v (insert w U)) (hxy : x ≠ y) :
    ∃ g k, W T (insert v (insert w U)) g k ∧ 3 * k ≤ 4 * U.card + 12 ∧ g x = v ∧ g y = w := by
  have hJ := h.joined hT
  have h3 := h.card hT
  obtain ⟨d1, d2, d3, -, -⟩ := hT _ _ _ ht
  have hU : U ⊆ insert v (insert w U) := (subset_insert _ _).trans (subset_insert _ _)
  have ma := hU ha
  have mv : v ∈ insert v (insert w U) := by simp
  have mw : w ∈ insert v (insert w U) := by simp
  have t2 := rot hT ht
  have t3 := rot hT t2
  have r1 := flp hT ht
  have r2 := rot hT r1
  have r3 := rot hT r2
  -- first bring x to w
  obtain ⟨g1, k1, hg1, hk1, hgx⟩ : ∃ g k, W T (insert v (insert w U)) g k ∧
      3 * k ≤ 2 * U.card + 1 ∧ g x = w := by
    by_cases hxU : x ∈ U
    · obtain ⟨g, k, e1, e2, e3⟩ := transport hT hJ hxU ha
      exact ⟨turn a w v * g, 1 + k, (W.turn hT r3 ma mw mv).mul (e1.mono hU), by omega,
        by rw [Perm.mul_apply, e3, turn1 d3.symm d2.symm d1.symm]⟩
    · simp only [mem_insert, hxU, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨turn x w a, 1, W.turn hT t2 mv mw ma, by omega, turn1 d2 d3 d1⟩
      · exact ⟨1, 0, W.one, by omega, rfl⟩
  have hy1 : g1 y ≠ w := fun h' => hxy (g1.injective (hgx.trans h'.symm))
  have hy2 : g1 y ∈ insert v (insert w U) := by
    by_contra h'
    have := hg1.2.2 _ h'
    exact h' (by rw [g1.injective this]; exact hy)
  by_cases hyU : g1 y ∈ U
  · obtain ⟨g, k, e1, e2, e3⟩ := transport hT hJ hyU ha
    refine ⟨turn a w v * (g * g1), 1 + (k + k1),
      (W.turn hT r3 ma mw mv).mul ((e1.mono hU).mul hg1), by omega, ?_, ?_⟩
    · rw [Perm.mul_apply, Perm.mul_apply, hgx, e1.2.2 w hw, turn2 d2.symm d1.symm]
    · rw [Perm.mul_apply, Perm.mul_apply, e3, turn1 d3.symm d2.symm d1.symm]
  · have hyv : g1 y = v := by simpa [hyU, hy1] using hy2
    obtain ⟨b, hb, c, hc, hbc⟩ := h.nbr hT ha
    obtain ⟨f1, f2, f3, -, -⟩ := hT _ _ _ hbc
    have va : v ≠ a := d1.symm
    have nb : ∀ z ∈ U, v ≠ z ∧ w ≠ z := fun z hz =>
      ⟨fun h => hv (h ▸ hz), fun h => hw (h ▸ hz)⟩
    refine ⟨turn a w v * (turn b a c * (turn v w a * (turn a b c * (turn v a w * g1)))),
      1 + (1 + (1 + (1 + (1 + k1)))),
      (W.turn hT r3 ma mw mv).mul ((W.turn hT (rot hT (flp hT hbc)) (hU hb) ma (hU hc)).mul
        ((W.turn hT t2 mv mw ma).mul ((W.turn hT hbc ma (hU hb) (hU hc)).mul
        ((W.turn hT r2 mv ma mw).mul hg1)))), by omega, ?_, ?_⟩
    · simp only [Perm.mul_apply]
      rw [hgx, turn3, turn0 (nb a ha).1 (nb b hb).1 (nb c hc).1, turn1 d2 d3 d1,
        turn0 (nb b hb).2 (nb a ha).2 (nb c hc).2, turn2 d2.symm d1.symm]
    · simp only [Perm.mul_apply]
      rw [hyv, turn1 d1.symm d3.symm d2.symm, turn1 f1 f2 f3,
        turn0 (nb b hb).1.symm (nb b hb).2.symm f1.symm, turn1 f1.symm f3.symm f2.symm,
        turn1 d3.symm d2.symm d1.symm]

lemma base_case {T : System3 n} (hT : Triangles T) {a b c : Fin n} (h : T a b c)
    {p : Perm (Fin n)} (hs : sign p = 1) (hp : ∀ x, x ∉ ({a, b, c} : Finset (Fin n)) → p x = x) :
    ∃ k, Word T p k ∧ k ≤ 1 := by
  obtain ⟨d1, d2, d3, -, -⟩ := hT _ _ _ h
  have key : ∀ g : Perm (Fin n), (∀ x, x ∉ ({a, b, c} : Finset (Fin n)) → g x = x) →
      p a = g a → p b = g b → p c = g c → p = g := by
    intro g hg h1 h2 h3
    refine Equiv.ext fun x => ?_
    by_cases hx : x ∈ ({a, b, c} : Finset (Fin n))
    · simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · rw [hp x hx, hg x hx]
  have sw : ∀ x y z : Fin n, x ≠ y → z ≠ x → z ≠ y →
      swap x y x = y ∧ swap x y y = x ∧ swap x y z = z := fun x y z _ h1 h2 =>
    ⟨swap_apply_left _ _, swap_apply_right _ _, swap_apply_of_ne_of_ne h1 h2⟩
  have bad : ∀ x y : Fin n, x ≠ y → p = swap x y → False := by
    intro x y hxy h'
    rw [h', sign_swap hxy] at hs
    exact absurd hs (by decide)
  have hin : ∀ z ∈ ({a, b, c} : Finset (Fin n)), p z = a ∨ p z = b ∨ p z = c := by
    intro z hz
    by_contra h'
    have h2 : p z ∉ ({a, b, c} : Finset (Fin n)) := by simpa using h'
    have := hp _ h2
    exact h2 (by rw [p.injective this]; exact hz)
  have ab : p a ≠ p b := fun h => d1 (p.injective h)
  have bc : p b ≠ p c := fun h => d2 (p.injective h)
  have ca : p c ≠ p a := fun h => d3 (p.injective h)
  have T1 := W.turn hT (U := {a, b, c}) h (by simp) (by simp) (by simp)
  have T2 := W.turn hT (U := {a, b, c}) (flp hT h) (by simp) (by simp) (by simp)
  have out : ∀ x y : Fin n, x ∈ ({a, b, c} : Finset (Fin n)) → y ∈ ({a, b, c} : Finset (Fin n)) →
      ∀ z, z ∉ ({a, b, c} : Finset (Fin n)) → swap x y z = z := by
    intro x y hx hy z hz
    exact swap_apply_of_ne_of_ne (fun h => hz (h ▸ hx)) (fun h => hz (by rw [h]; exact hy))
  rcases hin a (by simp) with ha | ha | ha <;> rcases hin b (by simp) with hb | hb | hb <;>
    rcases hin c (by simp) with hc | hc | hc <;>
    first
    | exact absurd (ha.trans hb.symm) ab
    | exact absurd (hb.trans hc.symm) bc
    | exact absurd (hc.trans ha.symm) ca
    | exact ⟨0, by rw [key 1 (by simp) ha hb hc]; exact Word.one, by omega⟩
    | exact ⟨1, by
        rw [key _ T1.2.2 (ha.trans (turn1 d1 d2 d3).symm) (hb.trans (turn2 d2 d3).symm)
          (hc.trans turn3.symm)]
        exact T1.1, le_rfl⟩
    | exact ⟨1, by
        rw [key _ T2.2.2 (ha.trans turn3.symm) (hb.trans (turn2 d1.symm d3.symm).symm)
          (hc.trans (turn1 d2.symm d1.symm d3.symm).symm)]
        exact T2.1, le_rfl⟩
    | exact (bad b c d2 (key _ (out _ _ (by simp) (by simp))
        (ha.trans (sw b c a d2 d1 d3.symm).2.2.symm) (hb.trans (sw b c a d2 d1 d3.symm).1.symm)
        (hc.trans (sw b c a d2 d1 d3.symm).2.1.symm))).elim
    | exact (bad a b d1 (key _ (out _ _ (by simp) (by simp))
        (ha.trans (sw a b c d1 d3 d2.symm).1.symm) (hb.trans (sw a b c d1 d3 d2.symm).2.1.symm)
        (hc.trans (sw a b c d1 d3 d2.symm).2.2.symm))).elim
    | exact (bad c a d3 (key _ (out _ _ (by simp) (by simp))
        (ha.trans (sw c a b d3 d2 d1.symm).2.1.symm) (hb.trans (sw c a b d3 d2 d1.symm).2.2.symm)
        (hc.trans (sw c a b d3 d2 d1.symm).1.symm))).elim

theorem upper {T : System3 n} (hT : Triangles T) {U : Finset (Fin n)} (h : Good T U) :
    ∀ p : Perm (Fin n), sign p = 1 → (∀ x, x ∉ U → p x = x) →
      ∃ k, Word T p k ∧ 3 * k ≤ U.card ^ 2 + 4 * U.card := by
  induction h with
  | base h =>
    intro p hs hp
    obtain ⟨k, h1, h2⟩ := base_case hT h hs hp
    have := (Good.base h).card hT
    exact ⟨k, h1, by nlinarith⟩
  | @one U a b v h ha hb hv ht ih =>
    intro p hs hp
    have hG := Good.one h ha hb hv ht
    have hpv : p v ∈ insert v U := by
      by_contra h'
      have := hp _ h'
      exact h' (by rw [p.injective this]; simp)
    obtain ⟨g, k, e1, e2, e3⟩ := transport hT (hG.joined hT) hpv (mem_insert_self v U)
    obtain ⟨k', w1, w2⟩ := ih (g * p) (by simp [hs, e1.2.1]) (by
      intro x hx
      by_cases hxv : x = v
      · subst hxv; rw [Perm.mul_apply, e3]
      · have : x ∉ insert v U := by simp [hx, hxv]
        rw [Perm.mul_apply, hp x this, e1.2.2 x this])
    refine ⟨k + k', by simpa using Word.mul (word_inv hT e1.1) w1, ?_⟩
    rw [card_insert_of_notMem hv] at e2 ⊢
    nlinarith
  | @two U a v w h ha hv hw ht ih =>
    intro p hs hp
    have hin : ∀ z ∈ insert v (insert w U), p z ∈ insert v (insert w U) := by
      intro z hz
      by_contra h'
      have := hp _ h'
      exact h' (by rw [p.injective this]; exact hz)
    have hvw := (hT _ _ _ ht).2.1
    obtain ⟨g, k, e1, e2, e3, e4⟩ := two_step hT h ha hv hw ht (hin v (by simp)) (hin w (by simp))
      (fun h' => hvw (p.injective h'))
    obtain ⟨k', w1, w2⟩ := ih (g * p) (by simp [hs, e1.2.1]) (by
      intro x hx
      by_cases hxv : x = v
      · subst hxv; rw [Perm.mul_apply, e3]
      by_cases hxw : x = w
      · subst hxw; rw [Perm.mul_apply, e4]
      · have : x ∉ insert v (insert w U) := by simp [hx, hxv, hxw]
        rw [Perm.mul_apply, hp x this, e1.2.2 x this])
    refine ⟨k + k', by simpa using Word.mul (word_inv hT e1.1) w1, ?_⟩
    rw [card_insert_of_notMem (by simp [hv, hvw]), card_insert_of_notMem hw]
    nlinarith

lemma good_univ {T : System3 n} (hn : 3 ≤ n) (hT : Triangles T) (hJ : Joined T univ) :
    Good T univ := by
  classical
  have cut : ∀ S : Finset (Fin n), S.Nonempty → S ≠ univ → ∃ a ∈ S, ∃ z, z ∉ S ∧ ∃ c, T a z c := by
    intro S ⟨x, hx⟩ hS
    by_contra hc
    push Not at hc
    apply hS
    refine eq_univ_of_forall fun y => hJ (fun z => z ∈ S) ?_ x y (mem_univ _) (mem_univ _) hx
    intro a b c hT _ _ _ hP
    by_contra hb'
    exact hc a hP b hb' c hT
  have h0 : ∃ U, Good T U := by
    obtain ⟨a, -, z, -, c, h⟩ := cut {⟨0, by omega⟩} (by simp) (by
      intro h
      have := congrArg Finset.card h
      simp at this; omega)
    exact ⟨_, Good.base h⟩
  obtain ⟨U, hU, hmax⟩ := Finset.exists_max_image (univ.filter (fun U => Good T U)) Finset.card
    (by obtain ⟨U, h⟩ := h0; exact ⟨U, by simp [h]⟩)
  simp only [mem_filter, mem_univ, true_and] at hU hmax
  by_cases hne : U = univ
  · exact hne ▸ hU
  exfalso
  obtain ⟨a, ha, z, hz, c, ht⟩ := cut U (card_pos.1 (by have := hU.card hT; omega)) hne
  by_cases hc : c ∈ U
  · have := hmax _ (Good.one hU hc ha hz (rot hT (rot hT ht)))
    rw [card_insert_of_notMem hz] at this; omega
  · have := hmax _ (Good.two hU ha hz hc ht)
    rw [card_insert_of_notMem (by simp [hz, (hT _ _ _ ht).2.1]), card_insert_of_notMem hc] at this
    omega

/-! lower bound -/

def N (p : Perm (Fin n)) : Finset (Fin n × Fin n) :=
  univ.filter (fun x => x.1 < x.2 ∧ p x.2 < p x.1)

lemma mem_N {p : Perm (Fin n)} {i j : Fin n} : (i, j) ∈ N p ↔ i < j ∧ p j < p i := by
  unfold N
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

lemma N_mul (p q : Perm (Fin n)) : (N (p * q)).card ≤ (N p).card + (N q).card := by
  have : N (p * q) ⊆ (N p).image (fun x => (q⁻¹ x.1, q⁻¹ x.2)) ∪ N q := by
    rintro ⟨i, j⟩ h
    rw [mem_N, Perm.mul_apply, Perm.mul_apply] at h
    rw [Finset.mem_union, Finset.mem_image, mem_N]
    rcases lt_trichotomy (q i) (q j) with h' | h' | h'
    · exact Or.inl ⟨(q i, q j), mem_N.2 ⟨h', h.2⟩, by simp⟩
    · exact absurd (q.injective h') h.1.ne
    · exact Or.inr ⟨h.1, h'⟩
  exact (card_le_card this).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right card_image_le _))

lemma N_swap_lt {i j : Fin n} (h : (j : ℕ) = i + 1) : (N (swap i j)).card ≤ 1 := by
  have : N (swap i j) ⊆ {(i, j)} := by
    rintro ⟨x, y⟩ hx
    rw [mem_N, swap_apply_def, swap_apply_def] at hx
    simp only [mem_singleton, Prod.mk.injEq]
    obtain ⟨h1, h2⟩ := hx
    simp only [Fin.ext_iff, Fin.lt_def] at *
    split_ifs at h2 <;> omega
  simpa using card_le_card this

lemma N_swap {i j : Fin n} (h : (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1) : (N (swap i j)).card ≤ 1 := by
  rcases h with h | h
  · exact N_swap_lt h
  · rw [swap_comm]; exact N_swap_lt h

def CT (n : ℕ) : System3 n := fun a b c => a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
  (a : ℕ) < b + 3 ∧ (b : ℕ) < a + 3 ∧ (b : ℕ) < c + 3 ∧ (c : ℕ) < b + 3 ∧
  (a : ℕ) < c + 3 ∧ (c : ℕ) < a + 3

lemma CT_tri : Triangles (CT n) := by
  rintro a b c ⟨h1, h2, h3, h⟩
  refine ⟨h1, h2, h3, ⟨h2, h3, h1, ?_⟩, ⟨h2.symm, h1.symm, h3.symm, ?_⟩⟩ <;> omega

lemma turn_rot {a b c : Fin n} (h1 : a ≠ b) (h2 : b ≠ c) (h3 : c ≠ a) :
    turn a b c = turn b c a := by
  ext x
  by_cases ha : x = a
  · subst ha; rw [turn1 h1 h2 h3, turn3]
  by_cases hb : x = b
  · subst hb; rw [turn2 h2 h3, turn1 h2 h3 h1]
  by_cases hc : x = c
  · subst hc; rw [turn3, turn2 h3 h1]
  rw [turn0 ha hb hc, turn0 hb hc ha]

lemma N_mid {a b c : Fin n} (h : (b : ℕ) = a + 1 ∨ (a : ℕ) = b + 1)
    (h' : (c : ℕ) = b + 1 ∨ (b : ℕ) = c + 1) : (N (turn a b c)).card ≤ 2 := by
  have := N_mul (swap a b) (swap b c)
  have := N_swap h
  have := N_swap h'
  unfold turn; omega

lemma N_turn {a b c : Fin n} (h : CT n a b c) : (N (turn a b c)).card ≤ 2 := by
  obtain ⟨h1, h2, h3, h⟩ := h
  have e1 := turn_rot h1 h2 h3
  have e2 := turn_rot h2 h3 h1
  have h1' := Fin.val_ne_of_ne h1
  have h2' := Fin.val_ne_of_ne h2
  have h3' := Fin.val_ne_of_ne h3
  by_cases hb : ((b : ℕ) = a + 1 ∨ (a : ℕ) = b + 1) ∧ ((c : ℕ) = b + 1 ∨ (b : ℕ) = c + 1)
  · exact N_mid hb.1 hb.2
  by_cases hc : ((c : ℕ) = b + 1 ∨ (b : ℕ) = c + 1) ∧ ((a : ℕ) = c + 1 ∨ (c : ℕ) = a + 1)
  · rw [e1]; exact N_mid hc.1 hc.2
  · rw [e1, e2]; exact N_mid (by omega) (by omega)

lemma N_word {p : Perm (Fin n)} {k : ℕ} (h : Word (CT n) p k) : (N p).card ≤ 2 * k := by
  induction h with
  | one =>
    have : N (1 : Perm (Fin n)) = ∅ := by
      ext ⟨x, y⟩
      simp only [mem_N, Perm.one_apply, Finset.notMem_empty, iff_false]
      exact fun h => lt_asymm h.1 h.2
    simp [this]
  | step h => exact N_turn h
  | mul _ _ h1 h2 => have := N_mul _ _ |>.trans (Nat.add_le_add h1 h2); omega
  | more _ h1 h2 => omega

lemma N_rev : n * (n - 1) ≤ 2 * (N (Fin.revPerm : Perm (Fin n))).card := by
  have : (univ : Finset (Fin n)).offDiag ⊆ N Fin.revPerm ∪ (N Fin.revPerm).image Prod.swap := by
    rintro ⟨x, y⟩ h
    simp only [mem_offDiag, mem_univ, true_and] at h
    rw [Finset.mem_union, Finset.mem_image, mem_N, Fin.revPerm_apply, Fin.revPerm_apply, Fin.rev_lt_rev]
    rcases lt_or_gt_of_ne h with h | h
    · exact Or.inl ⟨h, h⟩
    · exact Or.inr ⟨(y, x), mem_N.2 ⟨h, by simpa using h⟩, rfl⟩
  have h1 := (card_le_card this).trans (card_union_le _ _)
  have h2 : ((N (Fin.revPerm : Perm (Fin n))).image Prod.swap).card ≤ _ := card_image_le
  rw [offDiag_card, card_univ, Fintype.card_fin, ← Nat.mul_sub_one] at h1
  omega

lemma CT_joined (hn : 3 ≤ n) : Joined (CT n) univ := by
  intro P hP x y _ _ hx
  have adj : ∀ i j : Fin n, ((j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1) → P i → P j := by
    intro i j hij hi
    have : ∃ c : Fin n, CT n i j c := by
      have hi := i.2
      have hj := j.2
      by_cases h : min (i : ℕ) j = 0
      · refine ⟨⟨2, by omega⟩, ?_⟩
        simp only [CT, ne_eq, Fin.ext_iff]; omega
      · refine ⟨⟨min (i : ℕ) j - 1, by omega⟩, ?_⟩
        simp only [CT, ne_eq, Fin.ext_iff]; omega
    obtain ⟨c, hc⟩ := this
    exact hP i j c hc (mem_univ _) (mem_univ _) (mem_univ _) hi
  have h0 : ∀ i (hi : i < n), P ⟨i, hi⟩ ↔ P ⟨0, by omega⟩ := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      rw [← ih (by omega)]
      exact ⟨adj _ _ (Or.inr rfl), adj _ _ (Or.inl rfl)⟩
  exact (h0 y y.2).2 ((h0 x x.2).1 hx)

end OMA_mse3775949_O

open OMA.S_mse_3775949 OMA_mse3775949_O Equiv Equiv.Perm in
theorem OMA.solution : type_of% @OMA.S_mse_3775949.main := by
  intro n hn
  refine ⟨fun T hT hJ p hs => ?_, CT n, CT_tri, CT_joined hn, ?_⟩
  · obtain ⟨k, h1, h2⟩ := upper hT (good_univ hn hT hJ) p hs (by simp)
    exact ⟨k, h1, by simpa using h2⟩
  · have hr := N_rev (n := n)
    rcases Int.units_eq_one_or (sign (Fin.revPerm : Perm (Fin n))) with h | h
    · refine ⟨_, h, fun k hk => ?_⟩
      have := N_word hk
      omega
    · have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
      refine ⟨Fin.revPerm * swap ⟨0, by omega⟩ ⟨1, by omega⟩, by simp [h, sign_swap hne], ?_⟩
      intro k hk
      have h1 := N_word hk
      have h2 := N_mul (Fin.revPerm * swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩)
        (swap ⟨0, by omega⟩ ⟨1, by omega⟩)
      have h3 := N_swap (n := n) (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (Or.inl rfl)
      rw [mul_assoc, swap_mul_self, mul_one] at h2
      omega
