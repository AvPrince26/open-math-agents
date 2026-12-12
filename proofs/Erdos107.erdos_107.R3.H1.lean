import OMAReductions.R_Erdos107_erdos_107_R3
/-! The Erdős–Szekeres lower bound by recursively joining cups-and-caps constructions. -/
open Finset Filter
open scoped Classical
namespace ES107
abbrev P := ℝ × ℝ
noncomputable def D (a b c : P) := (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)
lemma cyc (a b c : P) : D a b c = D b c a := by unfold D; ring
lemma rev (a b c : P) : D a b c = -D b a c := by unfold D; ring

variable {I J : Type}
def Cup (p : I → P) (s : Finset I) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, (p a).1 < (p b).1 → (p b).1 < (p c).1 →
    0 < D (p a) (p b) (p c)
def Cap (p : I → P) (s : Finset I) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, (p a).1 < (p b).1 → (p b).1 < (p c).1 →
    D (p a) (p b) (p c) < 0
def Free (p : I → P) (s : Finset I) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, ∀ d ∈ s, ∀ t : ℝ,
    0 < t * D (p a) (p b) (p d) → 0 < t * D (p b) (p c) (p d) →
    0 < t * D (p c) (p a) (p d) → False

structure Good (p : I → P) (u v w : ℕ) : Prop where
  inj : Function.Injective (fun i => (p i).1)
  gp : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → D (p a) (p b) (p c) ≠ 0
  cup : ∀ s, Cup p s → s.card ≤ u
  cap : ∀ s, Cap p s → s.card ≤ v
  free : ∀ s, Free p s → s.card ≤ w

def Build (m u v w : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (p : I → P), Fintype.card I = m ∧ Good p u v w

variable {u v w : ℕ} {p : I → P} {q : J → P}
lemma shift (h : Good p u v w) (x y : ℝ) :
    Good (fun i => ((p i).1+x, (p i).2+y)) u v w := by
  have e (a b c : P) : D (a.1+x,a.2+y) (b.1+x,b.2+y) (c.1+x,c.2+y) = D a b c := by
    unfold D; ring
  constructor
  · exact fun _ _ he => h.inj (add_right_cancel he)
  · simpa only [e] using (show ∀ a b c, a ≠ b → b ≠ c → a ≠ c →
      D (p a) (p b) (p c) ≠ 0 from h.gp)
  · intro s hs; apply h.cup; simpa only [Cup, add_lt_add_iff_right, e] using hs
  · intro s hs; apply h.cap; simpa only [Cap, add_lt_add_iff_right, e] using hs
  · intro s hs; apply h.free; simpa only [Free, e] using hs

structure Split (p : I → P) (q : J → P) : Prop where
  sep : ∀ a b, (p a).1 < (q b).1
  left : ∀ a b c, (p a).1 < (p b).1 → 0 < D (p a) (p b) (q c)
  right : ∀ a b c, (q b).1 < (q c).1 → D (p a) (q b) (q c) < 0

lemma place [Fintype I] [Fintype J] (p : I → P) (h : Good q u v w) :
    ∃ r : J → P, Good r u v w ∧ Split p r := by
  have ex : ∀ᶠ x : ℝ in atTop, ∀ a b, (p a).1 < (q b).1 + x := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    filter_upwards [eventually_gt_atTop ((p a).1 - (q b).1)] with x hx
    linarith
  obtain ⟨x,hx⟩ := ex.exists
  let r (y : ℝ) (b : J) : P := ((q b).1+x,(q b).2+y)
  have el : ∀ᶠ y : ℝ in atTop, ∀ a b c, (p a).1 < (p b).1 → 0 < D (p a) (p b) (r y c) := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => eventually_all.mpr fun c => ?_
    by_cases hab : (p a).1 < (p b).1
    · filter_upwards [eventually_gt_atTop (-D (p a) (p b) (r 0 c) / ((p b).1-(p a).1))] with y hy
      have ht := (div_lt_iff₀ (sub_pos.mpr hab)).mp hy
      dsimp [D,r] at ht ⊢
      intro; linarith
    · exact Eventually.of_forall fun _ h' => (hab h').elim
  have er : ∀ᶠ y : ℝ in atTop, ∀ a b c, (q b).1 < (q c).1 → D (p a) (r y b) (r y c) < 0 := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => eventually_all.mpr fun c => ?_
    by_cases hbc : (q b).1 < (q c).1
    · filter_upwards [eventually_gt_atTop (D (p a) (r 0 b) (r 0 c) / ((q c).1-(q b).1))] with y hy
      have ht := (div_lt_iff₀ (sub_pos.mpr hbc)).mp hy
      dsimp [D,r] at ht ⊢
      intro; linarith
    · exact Eventually.of_forall fun _ h' => (hbc h').elim
  obtain ⟨y,hl,hr⟩ := (el.and er).exists
  exact ⟨r y, shift h x y, hx, hl, fun a b c h' => hr a b c (lt_of_add_lt_add_right h')⟩

lemma small (hi : Function.Injective (fun i => (p i).1)) (s : Finset I)
    (h : ∀ a ∈ s, ∀ b ∈ s, (p a).1 < (p b).1 → False) : s.card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  apply hi
  exact le_antisymm (le_of_not_gt (h b hb a ha)) (le_of_not_gt (h a ha b hb))

variable {u' v' w' U V W : ℕ}
open Sum
lemma joinGood (l : Good p u v w) (r : Good q u' v' w') (z : Split p q)
    (hu : u+1 ≤ U) (hu' : u' ≤ U) (hv : v ≤ V) (hv' : v'+1 ≤ V)
    (hw : w ≤ W) (hw' : w' ≤ W) (hm : u+v' ≤ W) :
    Good (Sum.elim p q) U V W := by
  have ll (a b : I) (c : J) (h : a ≠ b) : D (p a) (p b) (q c) ≠ 0 := by
    rcases lt_or_gt_of_ne (mt (@l.inj a b) h) with hab|hab
    · exact (z.left a b c hab).ne'
    · rw [rev]; exact neg_ne_zero.mpr (z.left b a c hab).ne'
  have rr (a : I) (b c : J) (h : b ≠ c) : D (p a) (q b) (q c) ≠ 0 := by
    rcases lt_or_gt_of_ne (mt (@r.inj b c) h) with hbc|hbc
    · exact (z.right a b c hbc).ne
    · rw [cyc, rev, ← cyc (p a)]; exact neg_ne_zero.mpr (z.right a c b hbc).ne
  constructor
  · rintro (a|a) (b|b) he
    · exact congrArg inl (l.inj he)
    · exact ((z.sep a b).ne he).elim
    · exact ((z.sep b a).ne' he).elim
    · exact congrArg inr (r.inj he)
  · rintro (a|a) (b|b) (c|c) ab bc ac
    all_goals simp only [Sum.elim_inl, Sum.elim_inr, ne_eq, inl.injEq, inr.injEq] at *
    · exact l.gp a b c ab bc ac
    · exact ll a b c ab
    · rw [← cyc (p c)]; exact ll c a b (Ne.symm ac)
    · exact rr a b c bc
    · rw [cyc]; exact ll b c a bc
    · rw [cyc]; exact rr b c a (Ne.symm ac)
    · rw [← cyc (p c)]; exact rr c a b ab
    · exact r.gp a b c ab bc ac
  · intro s h
    rw [← card_toLeft_add_card_toRight]
    have hr := r.cup s.toRight fun a ha b hb c hc =>
      h _ (mem_toRight.mp ha) _ (mem_toRight.mp hb) _ (mem_toRight.mp hc)
    by_cases he : s.toLeft.Nonempty
    · obtain ⟨a,ha⟩ := he
      have hl := l.cup s.toLeft fun i hi j hj k hk =>
        h _ (mem_toLeft.mp hi) _ (mem_toLeft.mp hj) _ (mem_toLeft.mp hk)
      have hs := small r.inj s.toRight fun b hb c hc hbc =>
        (z.right a b c hbc).not_gt (h _ (mem_toLeft.mp ha) _ (mem_toRight.mp hb)
          _ (mem_toRight.mp hc) (z.sep a b) hbc)
      omega
    · rw [not_nonempty_iff_eq_empty.mp he, card_empty]; omega
  · intro s h
    rw [← card_toLeft_add_card_toRight]
    have hl := l.cap s.toLeft fun a ha b hb c hc =>
      h _ (mem_toLeft.mp ha) _ (mem_toLeft.mp hb) _ (mem_toLeft.mp hc)
    by_cases he : s.toRight.Nonempty
    · obtain ⟨c,hc⟩ := he
      have hr := r.cap s.toRight fun i hi j hj k hk =>
        h _ (mem_toRight.mp hi) _ (mem_toRight.mp hj) _ (mem_toRight.mp hk)
      have hs := small l.inj s.toLeft fun a ha b hb hab =>
        (z.left a b c hab).not_gt (h _ (mem_toLeft.mp ha) _ (mem_toLeft.mp hb)
          _ (mem_toRight.mp hc) hab (z.sep b c))
      omega
    · rw [not_nonempty_iff_eq_empty.mp he, card_empty]; omega
  · intro s h
    rw [← card_toLeft_add_card_toRight]
    have hl := l.free s.toLeft fun a ha b hb c hc d hd =>
      h _ (mem_toLeft.mp ha) _ (mem_toLeft.mp hb) _ (mem_toLeft.mp hc) _ (mem_toLeft.mp hd)
    have hr := r.free s.toRight fun a ha b hb c hc d hd =>
      h _ (mem_toRight.mp ha) _ (mem_toRight.mp hb) _ (mem_toRight.mp hc) _ (mem_toRight.mp hd)
    by_cases he : s.toLeft.Nonempty
    case neg => rw [not_nonempty_iff_eq_empty.mp he, card_empty]; omega
    by_cases hf : s.toRight.Nonempty
    case neg => rw [not_nonempty_iff_eq_empty.mp hf, card_empty]; omega
    obtain ⟨i,hi⟩ := he
    obtain ⟨j,hj⟩ := hf
    have lc : Cup p s.toLeft := by
      intro a ha b hb c hc ab bc
      have hn := l.gp a b c (fun e => ab.ne (by rw [e])) (fun e => bc.ne (by rw [e]))
        (fun e => (ab.trans bc).ne (by rw [e]))
      by_contra! hn'
      apply h _ (mem_toLeft.mp ha) _ (mem_toLeft.mp hc) _ (mem_toRight.mp hj)
        _ (mem_toLeft.mp hb) 1
      all_goals simp only [one_mul, Sum.elim_inl, Sum.elim_inr]
      · rw [cyc, rev, ← cyc (p a)]; exact neg_pos.mpr (lt_of_le_of_ne hn' hn)
      · rw [← cyc (p b)]; exact z.left b c j bc
      · rw [cyc]; exact z.left a b j ab
    have rc : Cap q s.toRight := by
      intro a ha b hb c hc ab bc
      have hn := r.gp a b c (fun e => ab.ne (by rw [e])) (fun e => bc.ne (by rw [e]))
        (fun e => (ab.trans bc).ne (by rw [e]))
      by_contra! hn'
      apply h _ (mem_toLeft.mp hi) _ (mem_toRight.mp ha) _ (mem_toRight.mp hc)
        _ (mem_toRight.mp hb) (-1)
      all_goals simp only [neg_one_mul, neg_pos, Sum.elim_inl, Sum.elim_inr]
      · exact z.right i a b ab
      · rw [cyc, rev, ← cyc (q a)]; exact neg_neg_of_pos (lt_of_le_of_ne hn' hn.symm)
      · rw [cyc]; exact z.right i b c bc
    exact (Nat.add_le_add (l.cup _ lc) (r.cap _ rc)).trans hm

lemma join {m n : ℕ} (a : Build m u v w) (b : Build n u' v' w')
    (hu : u+1 ≤ U) (hu' : u' ≤ U) (hv : v ≤ V) (hv' : v'+1 ≤ V)
    (hw : w ≤ W) (hw' : w' ≤ W) (hm : u+v' ≤ W) :
    Build (m+n) U V W := by
  obtain ⟨A,ia,f,hf,ha⟩ := a
  obtain ⟨B,ib,g,hg,hb⟩ := b
  obtain ⟨r,hr,hz⟩ := place f hb
  exact ⟨A ⊕ B, inferInstance, Sum.elim f r, by rw [Fintype.card_sum,hf,hg],
    joinGood ha hr hz hu hu' hv hv' hw hw' hm⟩

lemma single (hu : 1 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) : Build 1 u v w := by
  refine ⟨Unit, inferInstance, fun _ => (0,0), by simp, ?_⟩
  have hs (s : Finset Unit) : s.card ≤ 1 := card_le_one.mpr fun _ _ _ _ => Subsingleton.elim _ _
  exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun a b _ ab => (ab (Subsingleton.elim a b)).elim,
    fun s _ => (hs s).trans hu, fun s _ => (hs s).trans hv, fun s _ => (hs s).trans hw⟩

lemma block (k j : ℕ) (hj : j ≤ k) :
    Build (k.choose j) (k-j+1) (j+1) (k+1) := by
  induction k generalizing j with
  | zero =>
    obtain rfl : j = 0 := by omega
    exact single (by decide) (by decide) (by decide)
  | succ k ih =>
    by_cases eq : j = k+1
    · subst j; rw [Nat.choose_self]; apply single <;> omega
    cases j with
    | zero => rw [Nat.choose_zero_right]; apply single <;> omega
    | succ j =>
      rw [Nat.choose_succ_succ, Nat.add_comm (k.choose j)]
      apply join (ih (j+1) (by omega)) (ih j (by omega)) <;> omega

lemma blocks (k j : ℕ) (hj : j ≤ k) :
    Build (∑ i ∈ range (j+1), k.choose i) (k+1) (j+1) (k+1) := by
  induction j with
  | zero => rw [sum_range_succ, sum_range_zero, zero_add, Nat.choose_zero_right]; apply single <;> omega
  | succ j ih =>
    rw [sum_range_succ, Nat.add_comm]
    apply join (block k (j+1) hj) (ih (by omega)) <;> omega

lemma weights (a b c d : P) (t : ℝ)
    (hc : 0 < t * D a b d) (ha : 0 < t * D b c d) (hb : 0 < t * D c a d) :
    d ≠ a ∧ d ≠ b ∧ d ≠ c ∧
    ∃ x y z : ℝ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x+y+z = 1 ∧
      d.1 = x*a.1+y*b.1+z*c.1 ∧ d.2 = x*a.2+y*b.2+z*c.2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl; simp [D] at hc
  · rintro rfl; simp [D] at ha
  · rintro rfl; simp [D] at hb
  let s := t * D b c d + t * D c a d + t * D a b d
  have hs : 0 < s := add_pos (add_pos ha hb) hc
  refine ⟨_, _, _, div_pos ha hs, div_pos hb hs, div_pos hc hs, ?_, ?_, ?_⟩
  · rw [← add_div, ← add_div]; exact div_self hs.ne'
  all_goals
    field_simp
    unfold s D
    ring

end ES107

open ES107 in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R3.H1 := by
  intro n hn
  have h := blocks (n-2) (n-2) le_rfl
  rw [Nat.sum_range_choose] at h
  obtain ⟨I,inst,p,hm,hp⟩ := h
  have hi : Function.Injective p := fun _ _ e => hp.inj (congrArg Prod.fst e)
  refine ⟨univ.image p, by rw [card_image_of_injective _ hi, card_univ, hm], ?_, ?_⟩
  · intro a ha b hb c hc
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    obtain ⟨k,_,rfl⟩ := mem_image.mp hc
    intro ab bc ac
    exact hp.gp i j k (mt (congrArg p) ab) (mt (congrArg p) bc) (mt (congrArg p) ac)
  · intro Y hY hcard
    obtain ⟨s,_,rfl⟩ := subset_image_iff.mp hY
    rw [card_image_of_injective _ hi] at hcard
    by_contra hno
    have hf : Free p s := by
      intro a ha b hb c hc d hd t h₁ h₂ h₃
      exact hno ⟨_, mem_image_of_mem p ha, _, mem_image_of_mem p hb,
        _, mem_image_of_mem p hc, _, mem_image_of_mem p hd, weights _ _ _ _ t h₁ h₂ h₃⟩
    have := hp.free s hf
    omega
