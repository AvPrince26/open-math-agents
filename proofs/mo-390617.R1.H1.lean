import OMAReductions.R_mo_390617_R1

open OMA.S_mo_390617

private def renameTerm {n m : ℕ} (f : Fin n → Fin m) : Term n → Term m
  | .var i => .var (f i)
  | .zero => .zero
  | .one => .one
  | .add s t => .add (renameTerm f s) (renameTerm f t)
  | .mul s t => .mul (renameTerm f s) (renameTerm f t)

private lemma eval_renameTerm {M : Type*} [CommSemiring M] {n m : ℕ} (f : Fin n → Fin m)
    (a : Fin m → M) (t : Term n) : (renameTerm f t).eval a = t.eval (a ∘ f) := by
  induction t with
  | var i => rfl
  | zero => rfl
  | one => rfl
  | add s t ihs iht => simp [renameTerm, Term.eval, ihs, iht]
  | mul s t ihs iht => simp [renameTerm, Term.eval, ihs, iht]

private def liftFin {n m : ℕ} (f : Fin n → Fin m) : Fin (n + 1) → Fin (m + 1) :=
  Fin.snoc (Fin.castSucc ∘ f) (Fin.last m)

private lemma snoc_comp_liftFin {α : Type*} {n m : ℕ} (f : Fin n → Fin m) (a : Fin m → α)
    (x : α) : Fin.snoc a x ∘ liftFin f = Fin.snoc (a ∘ f) x := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp [liftFin]
  · intro j; simp [liftFin]

private def renameFormula {n m : ℕ} (f : Fin n → Fin m) : Formula n → Formula m
  | .falsum => .falsum
  | .equal s t => .equal (renameTerm f s) (renameTerm f t)
  | .less s t => .less (renameTerm f s) (renameTerm f t)
  | .imp φ ψ => .imp (renameFormula f φ) (renameFormula f ψ)
  | .allLt b φ => .allLt (renameTerm f b) (renameFormula (liftFin f) φ)
  | .all φ => .all (renameFormula (liftFin f) φ)

private lemma realize_renameFormula {M : Type*} [CommSemiring M] [LinearOrder M] {n m : ℕ}
    (f : Fin n → Fin m) (a : Fin m → M) (φ : Formula n) :
    (renameFormula f φ).Realize a ↔ φ.Realize (a ∘ f) := by
  induction φ generalizing m with
  | falsum => exact Iff.rfl
  | equal s t => simp [renameFormula, Formula.Realize, eval_renameTerm]
  | less s t => simp [renameFormula, Formula.Realize, eval_renameTerm]
  | imp φ ψ ihφ ihψ => simp [renameFormula, Formula.Realize, ihφ, ihψ]
  | allLt b φ ih =>
    simp [renameFormula, Formula.Realize, eval_renameTerm, ih, snoc_comp_liftFin]
  | all φ ih =>
    simp [renameFormula, Formula.Realize, ih, snoc_comp_liftFin]

private lemma realize_snoc_init {M N : Type*} [CommSemiring M] [LinearOrder M]
    [CommSemiring N] [LinearOrder N] {n : ℕ} (a : Fin n → M) (x : M) (b : Fin (n + 1) → N)
    (h : ∀ φ : Formula (n + 1), φ.Realize (Fin.snoc a x) ↔ φ.Realize b) :
    ∀ φ : Formula n, φ.Realize a ↔ φ.Realize (b ∘ Fin.castSucc) := by
  intro φ
  have h1 := h (renameFormula Fin.castSucc φ)
  rw [realize_renameFormula, realize_renameFormula] at h1
  have hcomp : Fin.snoc a x ∘ Fin.castSucc = a := by funext i; simp
  rwa [hcomp] at h1

theorem OMA.solution : OMA.R_mo_390617_R1.H1 := by
  classical
  intro M N _ _ _ _ ⟨s, hs⟩ ⟨t, ht⟩ homM homN htypMN htypNM
  -- Forth step: extend a matching pair by any x : M
  have forth : ∀ (n : ℕ) (a : Fin n → M) (b : Fin n → N),
      (∀ φ : Formula n, φ.Realize a ↔ φ.Realize b) →
      ∀ x : M, ∃ y : N, ∀ φ : Formula (n + 1),
        φ.Realize (Fin.snoc a x) ↔ φ.Realize (Fin.snoc b y) := by
    intro n a b hab x
    obtain ⟨c, hc⟩ := htypMN (n + 1) (Fin.snoc a x)
    have hinit : ∀ φ : Formula n, φ.Realize (c ∘ Fin.castSucc) ↔ φ.Realize b :=
      fun φ => ((realize_snoc_init a x c hc φ).symm).trans (hab φ)
    obtain ⟨y, hy⟩ := homN n (c ∘ Fin.castSucc) b hinit (c (Fin.last n))
    have hcsnoc : Fin.snoc (c ∘ Fin.castSucc) (c (Fin.last n)) = c := Fin.snoc_init_self c
    rw [hcsnoc] at hy
    exact ⟨y, fun φ => (hc φ).trans (hy φ)⟩
  -- Back step: extend a matching pair by any y : N
  have back : ∀ (n : ℕ) (a : Fin n → M) (b : Fin n → N),
      (∀ φ : Formula n, φ.Realize a ↔ φ.Realize b) →
      ∀ y : N, ∃ x : M, ∀ φ : Formula (n + 1),
        φ.Realize (Fin.snoc a x) ↔ φ.Realize (Fin.snoc b y) := by
    intro n a b hab y
    obtain ⟨c, hc⟩ := htypNM (n + 1) (Fin.snoc b y)
    have hinit : ∀ φ : Formula n, φ.Realize (c ∘ Fin.castSucc) ↔ φ.Realize a :=
      fun φ => ((realize_snoc_init b y c (fun ψ => (hc ψ).symm) φ).symm).trans (hab φ).symm
    obtain ⟨x, hx⟩ := homM n (c ∘ Fin.castSucc) a hinit (c (Fin.last n))
    have hcsnoc : Fin.snoc (c ∘ Fin.castSucc) (c (Fin.last n)) = c := Fin.snoc_init_self c
    rw [hcsnoc] at hx
    exact ⟨x, fun φ => ((hx φ).symm).trans (hc φ)⟩
  -- Build the chain of matching finite tuples
  let State := fun k : ℕ =>
    { p : (Fin k → M) × (Fin k → N) // ∀ φ : Formula k, φ.Realize p.1 ↔ φ.Realize p.2 }
  let step : ∀ k : ℕ, State k → State (k + 1) := fun k st =>
    if h : k % 2 = 0 then
      let x := s (k / 2)
      let hy := forth k st.1.1 st.1.2 st.2 x
      ⟨(Fin.snoc st.1.1 x, Fin.snoc st.1.2 hy.choose), hy.choose_spec⟩
    else
      let y := t (k / 2)
      let hx := back k st.1.1 st.1.2 st.2 y
      ⟨(Fin.snoc st.1.1 hx.choose, Fin.snoc st.1.2 y), hx.choose_spec⟩
  let st : ∀ k : ℕ, State k := fun k =>
    Nat.rec
      ⟨(Fin.elim0, Fin.elim0), by
        obtain ⟨b0, hb0⟩ := htypMN 0 Fin.elim0
        have hb : b0 = Fin.elim0 := Subsingleton.elim _ _
        rwa [hb] at hb0⟩
      step k
  let a : ∀ k : ℕ, Fin k → M := fun k => (st k).1.1
  let b : ∀ k : ℕ, Fin k → N := fun k => (st k).1.2
  have hmatch : ∀ (k : ℕ) (φ : Formula k), φ.Realize (a k) ↔ φ.Realize (b k) :=
    fun k => (st k).2
  have ha_step : ∀ (k : ℕ) (i : Fin k), a (k + 1) (Fin.castSucc i) = a k i := by
    intro k i
    change (step k (st k)).1.1 (Fin.castSucc i) = (st k).1.1 i
    unfold step
    split_ifs <;> simp
  have hb_step : ∀ (k : ℕ) (i : Fin k), b (k + 1) (Fin.castSucc i) = b k i := by
    intro k i
    change (step k (st k)).1.2 (Fin.castSucc i) = (st k).1.2 i
    unfold step
    split_ifs <;> simp
  have ha_le : ∀ {k l : ℕ} (h : k ≤ l) (i : Fin k), a l (Fin.castLE h i) = a k i := by
    intro k l h
    induction h with
    | refl => intro i; rfl
    | @step m hm ih =>
      intro i
      change a (m + 1) (Fin.castSucc (Fin.castLE hm i)) = a k i
      rw [ha_step, ih]
  have hb_le : ∀ {k l : ℕ} (h : k ≤ l) (i : Fin k), b l (Fin.castLE h i) = b k i := by
    intro k l h
    induction h with
    | refl => intro i; rfl
    | @step m hm ih =>
      intro i
      change b (m + 1) (Fin.castSucc (Fin.castLE hm i)) = b k i
      rw [hb_step, ih]
  have ha_even : ∀ m : ℕ, a (2 * m + 1) (Fin.last (2 * m)) = s m := by
    intro m
    change (step (2 * m) (st (2 * m))).1.1 (Fin.last (2 * m)) = s m
    have he : (2 * m) % 2 = 0 := by omega
    have hd : (2 * m) / 2 = m := by omega
    simp [step, he, hd]
  have hb_odd : ∀ m : ℕ, b (2 * m + 2) (Fin.last (2 * m + 1)) = t m := by
    intro m
    change (step (2 * m + 1) (st (2 * m + 1))).1.2 (Fin.last (2 * m + 1)) = t m
    have hd : (2 * m + 1) / 2 = m := by omega
    simp [step, hd]
  have hcovM : ∀ x : M, ∃ (k : ℕ) (i : Fin k), a k i = x := by
    intro x
    obtain ⟨m, rfl⟩ := hs x
    exact ⟨2 * m + 1, Fin.last (2 * m), ha_even m⟩
  have hcovN : ∀ y : N, ∃ (k : ℕ) (i : Fin k), b k i = y := by
    intro y
    obtain ⟨m, rfl⟩ := ht y
    exact ⟨2 * m + 2, Fin.last (2 * m + 1), hb_odd m⟩
  -- Define g : M → N from the chain
  let gFun : M → N := fun x =>
    let h := hcovM x
    b h.choose h.choose_spec.choose
  have hwell : ∀ {k₁ k₂ : ℕ} (i₁ : Fin k₁) (i₂ : Fin k₂),
      a k₁ i₁ = a k₂ i₂ → b k₁ i₁ = b k₂ i₂ := by
    intro k₁ k₂ i₁ i₂ heq
    let l := max k₁ k₂
    have h1 : k₁ ≤ l := le_max_left _ _
    have h2 : k₂ ≤ l := le_max_right _ _
    have heq' : a l (Fin.castLE h1 i₁) = a l (Fin.castLE h2 i₂) := by
      rw [ha_le, ha_le, heq]
    have hbe := (hmatch l (.equal (.var (Fin.castLE h1 i₁)) (.var (Fin.castLE h2 i₂)))).1 heq'
    simpa [Formula.Realize, Term.eval, hb_le] using hbe
  have hwell_inv : ∀ {k₁ k₂ : ℕ} (i₁ : Fin k₁) (i₂ : Fin k₂),
      b k₁ i₁ = b k₂ i₂ → a k₁ i₁ = a k₂ i₂ := by
    intro k₁ k₂ i₁ i₂ heq
    let l := max k₁ k₂
    have h1 : k₁ ≤ l := le_max_left _ _
    have h2 : k₂ ≤ l := le_max_right _ _
    have heq' : b l (Fin.castLE h1 i₁) = b l (Fin.castLE h2 i₂) := by
      rw [hb_le, hb_le, heq]
    have hae := (hmatch l (.equal (.var (Fin.castLE h1 i₁)) (.var (Fin.castLE h2 i₂)))).2 heq'
    simpa [Formula.Realize, Term.eval, ha_le] using hae
  have hg_eq : ∀ {k : ℕ} (i : Fin k), gFun (a k i) = b k i := by
    intro k i
    exact hwell _ i (hcovM (a k i)).choose_spec.choose_spec
  have hbij : Function.Bijective gFun := by
    constructor
    · intro x₁ x₂ hx
      obtain ⟨k₁, i₁, rfl⟩ := hcovM x₁
      obtain ⟨k₂, i₂, rfl⟩ := hcovM x₂
      rw [hg_eq, hg_eq] at hx
      exact hwell_inv i₁ i₂ hx
    · intro y
      obtain ⟨k, i, rfl⟩ := hcovN y
      exact ⟨a k i, hg_eq i⟩
  refine ⟨Equiv.ofBijective gFun hbij, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨k, i, hi⟩ := hcovM 0
    show gFun 0 = 0
    rw [← hi, hg_eq]
    have := (hmatch k (.equal (.var i) .zero)).1 hi
    simpa [Formula.Realize, Term.eval] using this
  · obtain ⟨k, i, hi⟩ := hcovM 1
    show gFun 1 = 1
    rw [← hi, hg_eq]
    have := (hmatch k (.equal (.var i) .one)).1 hi
    simpa [Formula.Realize, Term.eval] using this
  · intro x y
    obtain ⟨k₁, i₁, rfl⟩ := hcovM x
    obtain ⟨k₂, i₂, rfl⟩ := hcovM y
    obtain ⟨k₃, i₃, hi₃⟩ := hcovM (a k₁ i₁ + a k₂ i₂)
    let l := max k₁ (max k₂ k₃)
    have h1 : k₁ ≤ l := le_max_left _ _
    have h2 : k₂ ≤ l := (le_max_left _ _).trans (le_max_right _ _)
    have h3 : k₃ ≤ l := (le_max_right _ _).trans (le_max_right _ _)
    show gFun (a k₁ i₁ + a k₂ i₂) = gFun (a k₁ i₁) + gFun (a k₂ i₂)
    rw [← hi₃, hg_eq, hg_eq, hg_eq]
    have heq : a l (Fin.castLE h3 i₃) = a l (Fin.castLE h1 i₁) + a l (Fin.castLE h2 i₂) := by
      rw [ha_le, ha_le, ha_le, hi₃]
    have := (hmatch l (.equal (.var (Fin.castLE h3 i₃))
      (.add (.var (Fin.castLE h1 i₁)) (.var (Fin.castLE h2 i₂))))).1 heq
    simpa [Formula.Realize, Term.eval, hb_le] using this
  · intro x y
    obtain ⟨k₁, i₁, rfl⟩ := hcovM x
    obtain ⟨k₂, i₂, rfl⟩ := hcovM y
    obtain ⟨k₃, i₃, hi₃⟩ := hcovM (a k₁ i₁ * a k₂ i₂)
    let l := max k₁ (max k₂ k₃)
    have h1 : k₁ ≤ l := le_max_left _ _
    have h2 : k₂ ≤ l := (le_max_left _ _).trans (le_max_right _ _)
    have h3 : k₃ ≤ l := (le_max_right _ _).trans (le_max_right _ _)
    show gFun (a k₁ i₁ * a k₂ i₂) = gFun (a k₁ i₁) * gFun (a k₂ i₂)
    rw [← hi₃, hg_eq, hg_eq, hg_eq]
    have heq : a l (Fin.castLE h3 i₃) = a l (Fin.castLE h1 i₁) * a l (Fin.castLE h2 i₂) := by
      rw [ha_le, ha_le, ha_le, hi₃]
    have := (hmatch l (.equal (.var (Fin.castLE h3 i₃))
      (.mul (.var (Fin.castLE h1 i₁)) (.var (Fin.castLE h2 i₂))))).1 heq
    simpa [Formula.Realize, Term.eval, hb_le] using this
  · intro x y
    obtain ⟨k₁, i₁, rfl⟩ := hcovM x
    obtain ⟨k₂, i₂, rfl⟩ := hcovM y
    let l := max k₁ k₂
    have h1 : k₁ ≤ l := le_max_left _ _
    have h2 : k₂ ≤ l := le_max_right _ _
    show a k₁ i₁ < a k₂ i₂ ↔ gFun (a k₁ i₁) < gFun (a k₂ i₂)
    rw [hg_eq, hg_eq]
    have := hmatch l (.less (.var (Fin.castLE h1 i₁)) (.var (Fin.castLE h2 i₂)))
    simpa [Formula.Realize, Term.eval, ha_le, hb_le] using this
