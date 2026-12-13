import OMAReductions.R_Erdos917_erdos_917_parts_ii_R1_H2_R1
/-! Join two odd cycles. For odd orders, replace one edge with a split clique. -/
open Finset
open scoped Classical
namespace E917

abbrev C := Fin 5

structure Critical {V : Type} (R : V → V → Prop) : Prop where
  ne : ∀ x y, R x y → x ≠ y
  inc : ∀ x, ∃ y, R x y ∨ R y x
  bad : ∀ f : V → C, ∃ x y, R x y ∧ f x = f y
  drop : ∀ u v, R u v → ∃ f : V → C, ∀ x y, R x y → f x = f y → x = u ∧ y = v

abbrev D (k : ℕ) := Fin (2*k+3)
variable {k l : ℕ}

def nxt (x : D k) : D k := ⟨if x.val = 2*k+2 then 0 else x.val+1, by split <;> omega⟩

theorem diff (x : D k) : x ≠ nxt x := by
  unfold nxt
  simp only [ne_eq, Fin.ext_iff]; split <;> omega

def bit (i x : D k) : ℕ := if x ≤ i then x.val % 2 else 1 - x.val % 2

theorem flip (i x : D k) (h : x ≠ i) : bit i x ≠ bit i (nxt x) := by
  simp only [ne_eq, Fin.ext_iff] at h
  simp only [bit, nxt, Fin.le_def]
  split_ifs <;> omega

def paint (i : D k) (a : ℕ) (ha : a ≤ 3) (x : D k) : C :=
  ⟨a + bit i x, by unfold bit; split <;> omega⟩

theorem bounds (i : D k) (a : ℕ) (ha : a ≤ 3) (x : D k) :
    a ≤ (paint i a ha x).val ∧ (paint i a ha x).val ≤ a+1 := by
  simp only [paint, bit]
  split <;> omega

theorem same (i : D k) (a : ℕ) (ha : a ≤ 3) (x : D k)
    (h : paint i a ha x = paint i a ha (nxt x)) : x = i := by
  by_contra hn
  exact flip i x hn (Nat.add_left_cancel (congrArg Fin.val h))

theorem many (f : D k → C) (h : ∀ x, f x ≠ f (nxt x)) :
    3 ≤ (univ.image f).card := by
  let z : D k := ⟨0, by omega⟩
  let b := nxt z
  have hz : f z ≠ f b := h z
  by_contra! small
  have alt (x : D k) : f x = f z ∨ f x = f b := by
    by_contra! hn
    have t := (two_lt_card (s := univ.image f)).mpr
      ⟨_, mem_image_of_mem f (mem_univ x), _, mem_image_of_mem f (mem_univ z),
       _, mem_image_of_mem f (mem_univ b), hn.1, hn.2, hz⟩
    omega
  have par (n : ℕ) (hn : n < 2*k+3) : f ⟨n,hn⟩ = f z ↔ n % 2 = 0 := by
    induction n with
    | zero => simp [z]
    | succ n ih =>
      let x : D k := ⟨n, by omega⟩
      have step := h x
      have e : nxt x = ⟨n+1,hn⟩ := by ext; simp [nxt, x, show n ≠ 2*k+2 by omega]
      rw [e] at step
      have prev : f x = f z ↔ n % 2 = 0 := ih (by omega)
      have p : (n+1)%2 = 0 ↔ ¬ n%2 = 0 := by omega
      rw [p, ← prev]
      rcases alt x with hx | hx <;> rcases alt ⟨n+1,hn⟩ with hy | hy <;> grind
  let t : D k := ⟨2*k+2, by omega⟩
  have e : nxt t = z := by ext; simp [nxt,t,z]
  exact h t (e.symm ▸ (show f t = f z from (par _ _).mpr (by omega)))

open Sum
def spot (i : D k) (a : ℕ) (ha : a ≤ 2) (x : D k) : C :=
  if x = i then 4 else paint i a (by omega) x

theorem good (i : D k) (a : ℕ) (ha : a ≤ 2) (x : D k) :
    spot i a ha x ≠ spot i a ha (nxt x) := by
  have u := bounds i a (by omega) x
  have v := bounds i a (by omega) (nxt x)
  have d := diff x
  unfold spot
  split_ifs <;> intro e
  · grind
  · have q : 4 = (paint i a (by omega) (nxt x)).val := congrArg Fin.val e
    omega
  · have q : (paint i a (by omega) x).val = 4 := congrArg Fin.val e
    omega
  · exact ‹x ≠ i› (same _ _ _ _ e)

def joinR : D k ⊕ D l → D k ⊕ D l → Prop
  | inl x, inl y => y = nxt x
  | inr x, inr y => y = nxt x
  | inl _, inr _ => True
  | _, _ => False

theorem joined : Critical (joinR (k := k) (l := l)) := by
  constructor
  · rintro (x|x) (y|y) <;> simp [joinR] <;> rintro rfl <;> exact diff _
  · rintro (x|x)
    · exact ⟨inl (nxt x), Or.inl rfl⟩
    · exact ⟨inr (nxt x), Or.inl rfl⟩
  · intro f
    by_contra! hn
    have a := many (fun x : D k => f (inl x)) (fun x => hn _ _ (show joinR (inl x) (inl (nxt x)) from rfl))
    have b := many (fun x : D l => f (inr x)) (fun x => hn _ _ (show joinR (inr x) (inr (nxt x)) from rfl))
    let A := univ.image (fun x : D k => f (inl x))
    let B := univ.image (fun x : D l => f (inr x))
    have dis : Disjoint A B := by
      apply disjoint_left.mpr
      intro c hc hd
      obtain ⟨x,_,rfl⟩ := mem_image.mp hc
      obtain ⟨y,_,e⟩ := mem_image.mp hd
      exact hn (inl x) (inr y) trivial e.symm
    have t := card_le_univ (A ∪ B)
    rw [card_union_of_disjoint dis, Fintype.card_fin] at t
    change 3 ≤ A.card at a
    change 3 ≤ B.card at b
    omega
  · rintro (i|i) (j|j) h
    · change j = nxt i at h
      subst j
      let z : D l := ⟨0, by omega⟩
      refine ⟨Sum.elim (paint i 0 (by decide)) (spot z 2 (by decide)), ?_⟩
      rintro (x|x) (y|y) he eq <;> simp only [joinR, Sum.elim_inl, Sum.elim_inr] at he eq
      · subst y
        simp [same _ _ _ _ eq]
      · have := bounds i 0 (by decide) x
        have := bounds z 2 (by decide) y
        unfold spot at eq
        replace eq := congrArg Fin.val eq
        have four : (4 : C).val = 4 := rfl
        split at eq <;> omega
      · subst y
        exact (good _ _ _ _ eq).elim
    · refine ⟨Sum.elim (spot i 0 (by decide)) (spot j 2 (by decide)), ?_⟩
      rintro (x|x) (y|y) he eq <;> simp only [joinR, Sum.elim_inl, Sum.elim_inr] at he eq
      · subst y
        exact (good _ _ _ _ eq).elim
      · have := bounds i 0 (by decide) x
        have := bounds j 2 (by decide) y
        unfold spot at eq
        replace eq := congrArg Fin.val eq
        have four : (4 : C).val = 4 := rfl
        simp only [Sum.inl.injEq, Sum.inr.injEq]
        split_ifs at eq <;> first | exact ⟨by assumption, by assumption⟩ | omega
      · subst y
        exact (good _ _ _ _ eq).elim
    · contradiction
    · change j = nxt i at h
      subst j
      let z : D k := ⟨0, by omega⟩
      refine ⟨Sum.elim (spot z 2 (by decide)) (paint i 0 (by decide)), ?_⟩
      rintro (x|x) (y|y) he eq <;> simp only [joinR, Sum.elim_inl, Sum.elim_inr] at he eq
      · subst y
        exact (good _ _ _ _ eq).elim
      · have := bounds i 0 (by decide) y
        have := bounds z 2 (by decide) x
        unfold spot at eq
        replace eq := congrArg Fin.val eq
        have four : (4 : C).val = 4 := rfl
        split at eq <;> omega
      · subst y
        simp [same _ _ _ _ eq]

variable {V : Type} {R : V → V → Prop} {u v : V}

def endpt (u v : V) (i : C) := if i = 0 then u else v

def expand (R : V → V → Prop) (u v : V) : V ⊕ C → V ⊕ C → Prop
  | inl x, inl y => R x y ∧ ¬ (x = u ∧ y = v)
  | inl x, inr i => x = endpt u v i
  | inr i, inr j => i < j
  | _, _ => False

theorem expanded (p : Critical R) (e : R u v) : Critical (expand R u v) := by
  constructor
  · rintro (x|x) (y|y) <;> simp [expand]
    · exact fun h _ => p.ne _ _ h
    · exact ne_of_lt
  · rintro (x|i)
    · by_cases a : x = u
      · exact ⟨inr 0, Or.inl (by simp [expand,endpt,a])⟩
      by_cases b : x = v
      · exact ⟨inr 1, Or.inl (by simp [expand,endpt,b])⟩
      obtain ⟨y,h⟩ := p.inc x
      exact ⟨inl y, by simpa [expand,a,b] using h⟩
    · exact ⟨inl (endpt u v i), Or.inr rfl⟩
  · intro f
    by_contra! hn
    obtain ⟨x,y,h,eq⟩ := p.bad (fun x => f (inl x))
    obtain ⟨rfl,rfl⟩ : x = u ∧ y = v := by
      by_contra a
      exact hn (inl x) (inl y) ⟨h,a⟩ eq
    have inj : Function.Injective (fun i : C => f (inr i)) := by
      intro i j hij
      rcases lt_trichotomy i j with h|h|h
      · exact (hn (inr i) (inr j) h hij).elim
      · exact h
      · exact (hn (inr j) (inr i) h hij.symm).elim
    obtain ⟨i,hi⟩ := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,rfl⟩).2 (f (inl x))
    apply hn (inl (endpt x y i)) (inr i) rfl
    unfold endpt
    split <;> exact (by grind)
  · have aux (f : V → C) (hf : ∀ x y, R x y → f x = f y → x = u ∧ y = v) :
        ∀ i, f (endpt u v i) = f v := by
      obtain ⟨x,y,h,t⟩ := p.bad f
      obtain ⟨rfl,rfl⟩ := hf x y h t
      intro i
      unfold endpt
      split <;> simp [t]
    rintro (a|a) (b|b) hab
    · change R a b ∧ ¬ (a = u ∧ b = v) at hab
      obtain ⟨f,hf⟩ := p.drop a b hab.1
      let g := Equiv.swap (0 : C) (f v)
      have g0 : g 0 = f v := Equiv.swap_apply_left _ _
      refine ⟨Sum.elim f g, ?_⟩
      rintro (x|x) (y|y) h t <;> simp only [expand, Sum.elim_inl, Sum.elim_inr] at h t
      · simp [hf _ _ h.1 t]
      · subst x
        by_cases hy : y = 0
        · simp [hy,endpt,g0] at t
          obtain ⟨rfl,rfl⟩ := hf _ _ e t
          exact (hab.2 ⟨rfl,rfl⟩).elim
        · simp [endpt,hy] at t
          exact (hy (g.injective (t.symm.trans g0.symm))).elim
      · exact (h.ne (g.injective t)).elim
    · change a = endpt u v b at hab
      subst a
      obtain ⟨f,hf⟩ := p.drop _ _ e
      let g := Equiv.swap b (f v)
      have gb : g b = f v := Equiv.swap_apply_left _ _
      refine ⟨Sum.elim f g, ?_⟩
      rintro (x|x) (y|y) h t <;> simp only [expand, Sum.elim_inl, Sum.elim_inr] at h t
      · exact (h.2 (hf _ _ h.1 t)).elim
      · subst x
        rw [aux f hf] at t
        simp [g.injective (t.symm.trans gb.symm)]
      · exact (h.ne (g.injective t)).elim
    · contradiction
    · change a < b at hab
      obtain ⟨f,hf⟩ := p.drop _ _ e
      let g := Equiv.swap a (f v)
      have ga : g a = f v := Equiv.swap_apply_left _ _
      refine ⟨Sum.elim f (fun i => g (if i = a then b else i)), ?_⟩
      rintro (x|x) (y|y) h t <;> simp only [expand, Sum.elim_inl, Sum.elim_inr] at h t
      · exact (h.2 (hf _ _ h.1 t)).elim
      · subst x
        rw [aux f hf, ← ga] at t
        have := g.injective t
        split at this <;> grind
      · have := g.injective t
        simp only [Sum.inr.injEq]
        split_ifs at this <;> grind

def Goal (n : ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin n),
    (∀ v : Fin n, ∃ w : Fin n, G.Adj v w) ∧
    (¬ ∃ f : Fin n → Fin 5, ∀ u v : Fin n, G.Adj u v → f u ≠ f v) ∧
    (∃ f : Fin n → Fin 6, ∀ u v : Fin n, G.Adj u v → f u ≠ f v) ∧
    (∀ u v : Fin n, G.Adj u v →
      ∃ f : Fin n → Fin 5, ∀ x y : Fin n, G.Adj x y → s(x, y) ≠ s(u, v) → f x ≠ f y) ∧
    ∃ A B : Finset (Fin n), A.card = B.card ∧ n ≤ 2 * A.card + 8 ∧
      ∀ x ∈ A, ∀ y ∈ B, G.Adj x y

theorem finish [Fintype V] {n m : ℕ} (p : Critical R) (hn : Fintype.card V = n)
    (size : n ≤ 2*m+8) (a b : Fin m → V) (ha : Function.Injective a)
    (hb : Function.Injective b) (ab : ∀ i j, R (a i) (b j)) : Goal n := by
  let e := Fintype.equivFinOfCardEq hn
  let G : SimpleGraph (Fin n) := {
    Adj := fun x y => R (e.symm x) (e.symm y) ∨ R (e.symm y) (e.symm x)
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun _ h => p.ne _ _ (h.elim id id) rfl⟩ }
  refine ⟨G, ?_, ?_, ?_, ?_, univ.image (e ∘ a), univ.image (e ∘ b), ?_, ?_, ?_⟩
  · intro x
    obtain ⟨y,h⟩ := p.inc (e.symm x)
    exact ⟨e y, by simpa [G] using h⟩
  · rintro ⟨f,h⟩
    obtain ⟨x,y,r,t⟩ := p.bad (f ∘ e)
    exact h (e x) (e y) (Or.inl (by simpa using r)) t
  · obtain ⟨u,v,r,_⟩ := p.bad (fun _ => 0)
    obtain ⟨f,h⟩ := p.drop _ _ r
    let g (x : V) : Fin 6 := if x = u then 5 else (f x).castSucc
    have ok (x y : V) (hr : R x y) : g x ≠ g y := by
      have d := p.ne _ _ hr
      unfold g
      split_ifs <;> intro t
      · grind
      · have q : 5 = (f y).val := congrArg Fin.val t
        omega
      · have q : (f x).val = 5 := congrArg Fin.val t
        omega
      · have := h x y hr (Fin.ext (congrArg (@Fin.val 6) t))
        grind
    refine ⟨g ∘ e.symm, fun x y hxy => ?_⟩
    exact hxy.elim (ok _ _) (fun w => (ok _ _ w).symm)
  · have get (u v : Fin n) (r : R (e.symm u) (e.symm v)) :
        ∃ f : Fin n → C, ∀ x y, G.Adj x y → s(x,y) ≠ s(u,v) → f x ≠ f y := by
      obtain ⟨f,h⟩ := p.drop _ _ r
      refine ⟨f ∘ e.symm, ?_⟩
      intro x y hxy d t
      apply d
      rw [Sym2.eq_iff]
      rcases hxy with w|w
      · obtain ⟨i,j⟩ := h _ _ w t
        exact Or.inl ⟨e.symm.injective i, e.symm.injective j⟩
      · obtain ⟨i,j⟩ := h _ _ w t.symm
        exact Or.inr ⟨e.symm.injective j, e.symm.injective i⟩
    intro u v h
    rcases h with w|w
    · exact get _ _ w
    · rw [Sym2.eq_swap]
      exact get _ _ w
  · rw [card_image_of_injective _ (e.injective.comp ha), card_image_of_injective _ (e.injective.comp hb)]
  · simpa [card_image_of_injective _ (e.injective.comp ha)] using size
  · intro x hx y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact Or.inl (by simpa using ab i j)

theorem build (k l : ℕ) (kl : k ≤ l) (lk : l ≤ k+1) :
    Goal (2*k+3+(2*l+3)) ∧ Goal (2*k+3+(2*l+3)+5) := by
  let b : D k → D l := fun x => ⟨x.val, by omega⟩
  have ib : Function.Injective b := fun _ _ h => Fin.ext (congrArg (@Fin.val (2*l+3)) h)
  have p := joined (k := k) (l := l)
  let z : D k := ⟨0,by omega⟩
  constructor
  · exact finish p (by simp [D]) (m := 2*k+3) (by omega) inl (inr ∘ b)
      Sum.inl_injective (Sum.inr_injective.comp ib) (fun _ _ => trivial)
  · have q := expanded p (u := inl z) (v := inl (nxt z)) rfl
    exact finish q (by simp [D,C]) (m := 2*k+3) (by omega) (inl ∘ inl) (inl ∘ inr ∘ b)
      (Sum.inl_injective.comp Sum.inl_injective)
      (Sum.inl_injective.comp (Sum.inr_injective.comp ib))
      (fun _ _ => ⟨trivial, by simp⟩)

end E917

theorem OMA.solution : OMA.R_Erdos917_erdos_917_parts_ii_R1_H2_R1.H2 := by
  refine ⟨11, ?_⟩
  intro n hn
  change E917.Goal n
  by_cases ev : n % 2 = 0
  · convert (E917.build ((n-6)/4) ((n-4)/4) (by omega) (by omega)).1 using 1
    omega
  · convert (E917.build ((n-11)/4) ((n-9)/4) (by omega) (by omega)).2 using 1
    omega
