import OMAStatements.S_mo_456653

-- Problem: Independence and truth in PA
-- Upstream: formal-conjectures statements/mo-456653.lean:0
open FirstOrder FirstOrder.Language OMA.S_mo_456653
namespace OMAWork
variable {M : Type} [arithLang.Structure M]

abbrev z : M := @Structure.funMap arithLang M _ 0 false Fin.elim0
abbrev o : M := @Structure.funMap arithLang M _ 0 true Fin.elim0
abbrev a (x y : M) : M := @Structure.funMap arithLang M _ 2 false ![x,y]
abbrev m (x y : M) : M := @Structure.funMap arithLang M _ 2 true ![x,y]
abbrev l (x y : M) : Prop := @Structure.RelMap arithLang M _ 2 () ![x,y]
abbrev R {n} (φ : arithLang.BoundedFormula Empty n) (xs : Fin n → M) := φ.Realize Empty.elim xs
abbrev V {n} (t : arithLang.Term (Empty ⊕ Fin n)) (xs : Fin n → M) := t.realize (Sum.elim Empty.elim xs)

@[local simp] theorem rz {α} (v : α → M) : Term.realize v zeroTerm = z := by
  change Structure.funMap _ _ = Structure.funMap _ _
  congr 1
  exact Subsingleton.elim _ _
@[local simp] theorem ro {α} (v : α → M) : Term.realize v oneTerm = o := by
  change Structure.funMap _ _ = Structure.funMap _ _
  congr 1
  exact Subsingleton.elim _ _
theorem pairMap {X Y : Type*} (f : X → Y) (x y : X) : (fun i => f (![x,y] i)) = ![f x,f y] := by
  funext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => k.elim0) j) i <;> rfl
@[local simp] theorem ra {α} (v : α → M) (t u : arithLang.Term α) :
    Term.realize v (addTerm t u) = a (Term.realize v t) (Term.realize v u) := by
  change Structure.funMap _ _ = Structure.funMap _ _
  rw [pairMap]
@[local simp] theorem rm {α} (v : α → M) (t u : arithLang.Term α) :
    Term.realize v (mulTerm t u) = m (Term.realize v t) (Term.realize v u) := by
  change Structure.funMap _ _ = Structure.funMap _ _
  rw [pairMap]
@[local simp] theorem rl {n} (xs : Fin n → M) (t u : arithLang.Term (Empty ⊕ Fin n)) :
    R (ltFormula t u) xs ↔ l (V t xs) (V u xs) := by
  change Structure.RelMap _ _ ↔ Structure.RelMap _ _
  rw [pairMap]
@[local simp] theorem re {n} (xs : Fin n → M) (t u : arithLang.Term (Empty ⊕ Fin n)) :
    R (BoundedFormula.equal t u) xs ↔ V t xs = V u xs := Iff.rfl

theorem sent {s : arithLang.Sentence} : (M ⊨ s) ↔ R s (Fin.elim0 : Fin 0 → M) := by
  change BoundedFormula.Realize s (default : Empty → M) default ↔ _
  rw [Subsingleton.elim (default : Empty → M) Empty.elim, Subsingleton.elim (default : Fin 0 → M) Fin.elim0]

theorem sentF {s : arithLang.Sentence} : (M ⊨ s) ↔ Formula.Realize s (Empty.elim : Empty → M) := by
  change Formula.Realize s (default : Empty → M) ↔ _
  rw [Subsingleton.elim (default : Empty → M) Empty.elim]

@[local simp] theorem sn0 {X : Type} (xs : Fin 0 → X) (x : X) : Fin.snoc (α := fun _ => X) xs x (0 : Fin 1) = x :=
  @Fin.snoc_last 0 (fun _ => X) x xs
@[local simp] theorem sn20 {X : Type} (xs : Fin 1 → X) (x : X) : Fin.snoc (α := fun _ => X) xs x (0 : Fin 2) = xs 0 :=
  @Fin.snoc_castSucc 1 (fun _ => X) x xs 0
@[local simp] theorem sn21 {X : Type} (xs : Fin 1 → X) (x : X) : Fin.snoc (α := fun _ => X) xs x (1 : Fin 2) = x :=
  @Fin.snoc_last 1 (fun _ => X) x xs

structure Basic (M : Type) [arithLang.Structure M] : Prop where
  az : ∀ x : M, a x z = x
  asu : ∀ x y : M, a x (a y o) = a (a x y) o
  mz : ∀ x : M, m x z = z
  msu : ∀ x y : M, m x (a y o) = a (m x y) x
  lz : ∀ x : M, ¬ l x z
  lsu : ∀ x y : M, l x (a y o) ↔ l x y ∨ x = y
  lir : ∀ x : M, ¬ l x x

theorem bas : (M ⊨ PA) ↔ Basic M ∧ (∀ n (φ : arithLang.BoundedFormula Empty (n+1)), M ⊨ inductionAxiom φ) := by
  unfold PA
  rw [Theory.model_union_iff]
  apply and_congr
  · simp only [Theory.model_insert_iff, Theory.model_singleton_iff, sent, R, BoundedFormula.realize_all,
      BoundedFormula.realize_not, BoundedFormula.realize_iff, BoundedFormula.realize_sup,
      rl, re, V, ra, rm, rz, ro, Term.realize_var, Sum.elim_inr, sn0, sn20, sn21]
    exact ⟨fun ⟨h1,h2,h3,h4,h5,h6,h7⟩ => ⟨h1,h2,h3,h4,h5,h6,h7⟩,
      fun ⟨h1,h2,h3,h4,h5,h6,h7⟩ => ⟨h1,h2,h3,h4,h5,h6,h7⟩⟩
  · rw [Theory.model_iff]
    exact ⟨fun h n φ => h _ ⟨n, φ, rfl⟩, fun h s ⟨n, φ, hs⟩ => hs ▸ h n φ⟩

theorem liftStep {n} (φ : arithLang.BoundedFormula Empty (n+1)) (xs : Fin n → M) (x y : M) :
    R (φ.liftAt 1 n) (Fin.snoc (Fin.snoc xs x) y) ↔ R φ (Fin.snoc xs y) := by
  change BoundedFormula.Realize (φ.liftAt 1 n) Empty.elim _ ↔ _
  rw [BoundedFormula.realize_liftAt (Nat.le_succ n)]
  have E : (Fin.snoc (Fin.snoc xs x) y ∘ fun i : Fin (n+1) => if i.val < n then Fin.castAdd 1 i else i.addNat 1) = Fin.snoc xs y := by
    funext i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp
    · have h : Fin.castAdd 1 k.castSucc = k.castSucc.castSucc := Fin.ext rfl
      simp [h]
  rw [E]

theorem indSem {n} (φ : arithLang.BoundedFormula Empty (n+1)) : (M ⊨ inductionAxiom φ) ↔
    ∀ xs : Fin n → M, R φ (Fin.snoc xs z) → (∀ x, R φ (Fin.snoc xs x) → R φ (Fin.snoc xs (a x o))) →
      ∀ x, R φ (Fin.snoc xs x) := by
  simp [inductionAxiom, sentF, R, V, liftStep]

@[local simp] theorem natA (x y : ℕ) : a x y = x+y := rfl
@[local simp] theorem natM (x y : ℕ) : m x y = x*y := rfl
@[local simp] theorem natL (x y : ℕ) : l x y ↔ x<y := Iff.rfl
@[local simp] theorem natZ : (z : ℕ) = 0 := rfl
@[local simp] theorem natO : (o : ℕ) = 1 := rfl

theorem natBasic : Basic ℕ := by
  constructor <;> intro x <;> simp [Nat.add_assoc, Nat.mul_add, Nat.le_iff_lt_or_eq]

theorem natModel : ℕ ⊨ PA := by
  refine bas.mpr ⟨natBasic, ?_⟩
  intro n φ
  apply (indSem φ).mpr
  intro xs hz hs j
  induction j with
  | zero => exact hz
  | succ j ih => exact hs j ih

theorem za (hp : M ⊨ PA) (x : M) : a z x = x := by
  let t : arithLang.Term (Empty ⊕ Fin 1) := var (Sum.inr 0)
  let φ : arithLang.BoundedFormula Empty 1 := .equal (addTerm zeroTerm t) t
  have H := (indSem φ).mp ((bas.mp hp).2 0 φ) Fin.elim0
  simp only [φ, t, re, V, ra, rz, Term.realize_var, Sum.elim_inr, sn0] at H
  have b := (bas.mp hp).1
  exact H (b.az _) (fun y hy => by rw [b.asu, hy]) x

-- The numeral interpretation is an initial embedding in each model of PA.
def emb (M : Type) [arithLang.Structure M] : ℕ → M
  | 0 => z
  | k+1 => a (emb M k) o

@[local simp] theorem rnum {α} (v : α → M) (k : ℕ) : Term.realize v (numeral k) = emb M k := by
  induction k with
  | zero => exact rz _
  | succ k ih => simp only [numeral, ra, ro, ih, emb]

@[local simp] theorem emb_nat (k : ℕ) : emb ℕ k = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [emb, natA, natO, ih]

theorem emb_add (b : Basic M) (x y : ℕ) : emb M (x+y) = a (emb M x) (emb M y) := by
  induction y with
  | zero => exact (b.az _).symm
  | succ y ih =>
    change a (emb M (x+y)) o = a (emb M x) (a (emb M y) o)
    rw [ih, b.asu]

theorem emb_mul (b : Basic M) (x y : ℕ) : emb M (x*y) = m (emb M x) (emb M y) := by
  induction y with
  | zero => exact (b.mz _).symm
  | succ y ih => rw [Nat.mul_succ, emb_add b, ih, emb, b.msu]

theorem seg (b : Basic M) (x : M) (k : ℕ) : l x (emb M k) ↔ ∃ j < k, x = emb M j := by
  induction k with
  | zero => simp [emb, b.lz]
  | succ k ih =>
    rw [emb, b.lsu, ih]
    constructor
    · rintro (⟨j,hj,h⟩ | h)
      · exact ⟨j, Nat.lt_succ_of_lt hj, h⟩
      · exact ⟨k, Nat.lt_succ_self k, h⟩
    · rintro ⟨j,hj,h⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
      · exact Or.inl ⟨j,hj,h⟩
      · exact Or.inr h

theorem emb_inj (b : Basic M) : Function.Injective (emb M) := by
  have hn (x y : ℕ) (h : x < y) : emb M x ≠ emb M y := by
    intro he
    have hlt := (seg b (emb M x) y).2 ⟨x,h,rfl⟩
    exact b.lir _ (he ▸ hlt)
  intro x y he
  rcases lt_trichotomy x y with h | h | h
  · exact (hn x y h he).elim
  · exact h
  · exact (hn y x h he.symm).elim

theorem tuple2 {X : Type*} (xs : Fin 2 → X) : ![xs 0,xs 1] = xs := by
  funext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => k.elim0) j) i <;> rfl

theorem fun_comm (hp : M ⊨ PA) {k} (f : arithLang.Functions k) (xs : Fin k → ℕ) :
    @Structure.funMap arithLang M _ k f (emb M ∘ xs) = emb M (@Structure.funMap arithLang ℕ _ k f xs) := by
  have b := (bas.mp hp).1
  rcases k with _ | _ | _ | k
  · change Bool at f
    have h₁ : xs = Fin.elim0 := Subsingleton.elim _ _
    have h₂ : emb M ∘ xs = Fin.elim0 := Subsingleton.elim _ _
    rw [h₂,h₁]
    cases f with
    | false => rfl
    | true => exact (za hp o).symm
  · exact f.elim
  · change Bool at f
    have H : emb M ∘ xs = ![emb M (xs 0),emb M (xs 1)] := (tuple2 (emb M ∘ xs)).symm
    rw [H, ← tuple2 xs]
    cases f with
    | false => exact (emb_add b _ _).symm
    | true => exact (emb_mul b _ _).symm
  · exact f.elim

theorem term_comm (hp : M ⊨ PA) {n} (t : arithLang.Term (Empty ⊕ Fin n)) (xs : Fin n → ℕ) :
    V t (emb M ∘ xs) = emb M (V t xs) := by
  induction t with
  | var i => cases i with
    | inl i => exact i.elim
    | inr i => rfl
  | func f ts ih =>
    simp only [V, Term.realize_func]
    simp_rw [ih]
    exact fun_comm hp f _

theorem V_lift {n} (t : arithLang.Term (Empty ⊕ Fin n)) (xs : Fin n → M) (x : M) : V (t.liftAt 1 n) (Fin.snoc xs x) = V t xs := by
  change Term.realize (Sum.elim Empty.elim (Fin.snoc xs x)) (t.liftAt 1 n) = _
  rw [Term.realize_liftAt]
  congr 1
  funext i
  cases i with
  | inl i => exact i.elim
  | inr i =>
    simp only [Function.comp_apply, Sum.map_inr, if_pos i.isLt, Sum.elim_inr]
    have E : Fin.castAdd 1 i = i.castSucc := Fin.ext rfl
    rw [E, Fin.snoc_castSucc]

theorem rbdAll {n} (t : arithLang.Term (Empty ⊕ Fin n)) (φ : arithLang.BoundedFormula Empty (n+1)) (xs : Fin n → M) :
    R (bdAll t φ) xs ↔ ∀ x, l x (V t xs) → R φ (Fin.snoc xs x) := by
  simp only [bdAll, R, BoundedFormula.realize_all, BoundedFormula.realize_imp, rl, V_lift,
    V, Term.realize_var, Sum.elim_inr, Fin.snoc_last]

theorem rbdEx {n} (t : arithLang.Term (Empty ⊕ Fin n)) (φ : arithLang.BoundedFormula Empty (n+1)) (xs : Fin n → M) :
    R (bdEx t φ) xs ↔ ∃ x, l x (V t xs) ∧ R φ (Fin.snoc xs x) := by
  simp only [bdEx, R, BoundedFormula.realize_ex, BoundedFormula.realize_inf, rl, V_lift,
    V, Term.realize_var, Sum.elim_inr, Fin.snoc_last]

theorem snoc_map {X : Type} (e : ℕ → X) {n} (xs : Fin n → ℕ) (x : ℕ) :
    e ∘ (Fin.snoc (α := fun _ => ℕ) xs x) = (Fin.snoc (α := fun _ => X) (e ∘ xs) (e x)) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

structure Initial (M : Type) [arithLang.Structure M] (e : ℕ → M) : Prop where
  term : ∀ {n} (t : arithLang.Term (Empty ⊕ Fin n)) (xs : Fin n → ℕ), V t (e ∘ xs) = e (V t xs)
  inj : Function.Injective e
  seg : ∀ x k, l x (e k) ↔ ∃ j < k, x = e j

theorem initial (hp : M ⊨ PA) : Initial M (emb M) :=
  ⟨term_comm hp, emb_inj (bas.mp hp).1, seg (bas.mp hp).1⟩

variable {e : ℕ → M}
abbrev Up (e : ℕ → M) {n} (φ : arithLang.BoundedFormula Empty n) := ∀ xs : Fin n → ℕ, R φ xs → R φ (e ∘ xs)
abbrev Down (e : ℕ → M) {n} (φ : arithLang.BoundedFormula Empty n) := ∀ xs : Fin n → ℕ, R φ (e ∘ xs) → R φ xs

theorem upBA (b : Initial M e) {n} (t : arithLang.Term (Empty ⊕ Fin n)) {φ : arithLang.BoundedFormula Empty (n+1)}
    (ih : Up e φ) : Up e (bdAll t φ) := by
  intro xs h
  rw [rbdAll] at h ⊢
  rw [b.term]
  intro x hx
  obtain ⟨j,hj,rfl⟩ := (b.seg _ _).mp hx
  rw [← snoc_map]
  exact ih _ (h j hj)

theorem downBA (b : Initial M e) {n} (t : arithLang.Term (Empty ⊕ Fin n)) {φ : arithLang.BoundedFormula Empty (n+1)}
    (ih : Down e φ) : Down e (bdAll t φ) := by
  intro xs h
  rw [rbdAll] at h ⊢
  rw [b.term] at h
  intro j hj
  apply ih
  rw [snoc_map]
  exact h _ ((b.seg _ _).mpr ⟨j,hj,rfl⟩)

theorem upBE (b : Initial M e) {n} (t : arithLang.Term (Empty ⊕ Fin n)) {φ : arithLang.BoundedFormula Empty (n+1)}
    (ih : Up e φ) : Up e (bdEx t φ) := by
  intro xs h
  rw [rbdEx] at h ⊢
  rw [b.term]
  obtain ⟨j,hj,h⟩ := h
  refine ⟨e j, (b.seg _ _).mpr ⟨j,hj,rfl⟩, ?_⟩
  rw [← snoc_map]
  exact ih _ h

theorem downBE (b : Initial M e) {n} (t : arithLang.Term (Empty ⊕ Fin n)) {φ : arithLang.BoundedFormula Empty (n+1)}
    (ih : Down e φ) : Down e (bdEx t φ) := by
  intro xs h
  rw [rbdEx] at h ⊢
  rw [b.term] at h
  obtain ⟨x,hx,h⟩ := h
  obtain ⟨j,hj,rfl⟩ := (b.seg _ _).mp hx
  refine ⟨j,hj,ih _ ?_⟩
  rwa [snoc_map]

theorem delta (b : Initial M e) {n} {φ : arithLang.BoundedFormula Empty n} (h : IsDelta0 φ) : Up e φ ∧ Down e φ := by
  induction h with
  | falsum => exact ⟨fun _ h => h, fun _ h => h⟩
  | equal t u =>
    constructor <;> intro xs <;> simp only [re, b.term, b.inj.eq_iff] <;> exact id
  | lt t u =>
    have H (xs : Fin _ → ℕ) : R (ltFormula t u) (e ∘ xs) ↔ R (ltFormula t u) xs := by
      rw [rl, rl, b.term, b.term, b.seg, natL]
      exact ⟨fun ⟨j,hj,hj'⟩ => b.inj hj' ▸ hj, fun h => ⟨_,h,rfl⟩⟩
    exact ⟨fun xs => (H xs).mpr, fun xs => (H xs).mp⟩
  | imp _ _ ih ih' =>
    exact ⟨fun xs h h' => ih'.1 xs (h (ih.2 xs h')), fun xs h h' => ih'.2 xs (h (ih.1 xs h'))⟩
  | bdAll t _ ih => exact ⟨upBA b t ih.1, downBA b t ih.2⟩
  | bdEx t _ ih => exact ⟨upBE b t ih.1, downBE b t ih.2⟩

theorem sigma (b : Initial M e) {n} {φ : arithLang.BoundedFormula Empty n} (h : IsSigma1 φ) : Up e φ := by
  apply IsSigma1.rec (motive_1 := fun φ _ => Up e φ) (motive_2 := fun φ _ => Down e φ) (t := h)
  · exact fun h => (delta b h).1
  · intro n φ ψ _ _ ih ih' xs
    simp only [BoundedFormula.realize_inf]
    exact fun h => ⟨ih xs h.1, ih' xs h.2⟩
  · intro n φ ψ _ _ ih ih' xs
    simp only [BoundedFormula.realize_sup]
    exact Or.imp (ih xs) (ih' xs)
  · exact fun _ ih xs h h' => h (ih xs h')
  · exact fun _ _ ih ih' xs h h' => ih' xs (h (ih xs h'))
  · exact fun t _ _ ih => upBA b t ih
  · exact fun t _ _ ih => upBE b t ih
  · intro n φ _ ih xs
    simp only [BoundedFormula.realize_ex]
    rintro ⟨x,hx⟩
    refine ⟨e x, ?_⟩
    rw [← snoc_map]
    exact ih _ hx
  · exact fun h => (delta b h).2
  · intro n φ ψ _ _ ih ih' xs
    simp only [BoundedFormula.realize_inf]
    exact fun h => ⟨ih xs h.1, ih' xs h.2⟩
  · intro n φ ψ _ _ ih ih' xs
    simp only [BoundedFormula.realize_sup]
    exact Or.imp (ih xs) (ih' xs)
  · exact fun _ ih xs h h' => h (ih xs h')
  · exact fun _ _ ih ih' xs h h' => ih' xs (h (ih xs h'))
  · exact fun t _ _ ih => downBA b t ih
  · exact fun t _ _ ih => downBE b t ih
  · intro n φ _ ih xs
    simp only [BoundedFormula.realize_all]
    intro h x
    apply ih
    rw [snoc_map]
    exact h (e x)

-- Adding one variable slot preserves the syntactic complexity classes.
abbrev g : Empty → Empty ⊕ Fin 1 := Sum.inl
abbrev wk {n} (φ : arithLang.BoundedFormula Empty n) := BoundedFormula.relabel g φ

theorem wk_lt {n} (t u : arithLang.Term (Empty ⊕ Fin n)) : wk (ltFormula t u) =
    ltFormula (t.relabel (BoundedFormula.relabelAux g n)) (u.relabel (BoundedFormula.relabelAux g n)) := by
  unfold wk ltFormula BoundedFormula.relabel BoundedFormula.mapTermRel
  congr 1
  exact pairMap _ _ _

theorem wk_bound {n} (t : arithLang.Term (Empty ⊕ Fin n)) :
    wk (ltFormula (var (Sum.inr (Fin.last n))) (t.liftAt 1 n)) =
    ltFormula (var (Sum.inr (Fin.last (1+n)))) ((t.relabel (BoundedFormula.relabelAux g n)).liftAt 1 (1+n)) := by
  rw [wk_lt]
  have h₁ : (var (Sum.inr (Fin.last n)) : arithLang.Term (Empty ⊕ Fin (n+1))).relabel (BoundedFormula.relabelAux g (n+1)) =
      var (Sum.inr (Fin.last (1+n))) := by
    change var (BoundedFormula.relabelAux g (n+1) (Sum.inr (Fin.last n))) = _
    rw [BoundedFormula.relabelAux_sumInl, Sum.map_inr]
    have hh : Fin.natAdd 1 (Fin.last n) = Fin.last (1+n) := Fin.ext rfl
    rw [hh]
  rw [h₁]
  congr 1
  simp only [BoundedFormula.relabelAux_sumInl, Term.liftAt, Term.relabel_relabel]
  congr 1
  funext i
  cases i with
  | inl x => exact x.elim
  | inr i =>
    have hi : (Fin.natAdd 1 i).val < 1+n := (Fin.natAdd 1 i).isLt
    simp only [Function.comp_apply, Sum.map_inr, if_pos i.isLt, if_pos hi]
    rfl

theorem wk_inf {n} (φ ψ : arithLang.BoundedFormula Empty n) : wk (φ ⊓ ψ) = wk φ ⊓ wk ψ := rfl

theorem wk_bdAll {n} (t : arithLang.Term (Empty ⊕ Fin n)) (φ : arithLang.BoundedFormula Empty (n+1)) :
    wk (bdAll t φ) = bdAll (t.relabel (BoundedFormula.relabelAux g n)) (wk φ) := by
  unfold bdAll
  rw [show wk ((ltFormula (var (Sum.inr (Fin.last n))) (t.liftAt 1 n) ⟹ φ).all) =
      (wk (ltFormula (var (Sum.inr (Fin.last n))) (t.liftAt 1 n)) ⟹ wk φ).all from BoundedFormula.relabel_all _ _]
  rw [wk_bound]

theorem wk_bdEx {n} (t : arithLang.Term (Empty ⊕ Fin n)) (φ : arithLang.BoundedFormula Empty (n+1)) :
    wk (bdEx t φ) = bdEx (t.relabel (BoundedFormula.relabelAux g n)) (wk φ) := by
  unfold bdEx
  change (BoundedFormula.relabel g (_ ⊓ φ).ex) = _
  rw [BoundedFormula.relabel_ex]
  change (wk (_ ⊓ φ)).ex = _
  rw [wk_inf, wk_bound]

theorem wk_delta {n} {φ : arithLang.BoundedFormula Empty n} (h : IsDelta0 φ) : IsDelta0 (wk φ) := by
  induction h with
  | falsum => exact IsDelta0.falsum
  | equal t u => exact IsDelta0.equal _ _
  | lt t u => rw [wk_lt]; exact IsDelta0.lt _ _
  | imp _ _ ih ih' => exact IsDelta0.imp ih ih'
  | bdAll _ _ ih => rw [wk_bdAll]; exact IsDelta0.bdAll _ ih
  | bdEx _ _ ih => rw [wk_bdEx]; exact IsDelta0.bdEx _ ih

theorem wk_sigma {n} {φ : arithLang.BoundedFormula Empty n} (h : IsSigma1 φ) : IsSigma1 (wk φ) := by
  apply IsSigma1.rec (motive_1 := fun φ _ => IsSigma1 (wk φ))
    (motive_2 := fun φ _ => IsPi1 (wk φ)) (t := h)
  all_goals intros
  all_goals first
    | exact IsSigma1.of_delta0 (wk_delta (by assumption))
    | exact IsPi1.of_delta0 (wk_delta (by assumption))
    | exact IsSigma1.inf (by assumption) (by assumption)
    | exact IsPi1.inf (by assumption) (by assumption)
    | exact IsSigma1.sup (by assumption) (by assumption)
    | exact IsPi1.sup (by assumption) (by assumption)
    | exact IsSigma1.not_pi1 (by assumption)
    | exact IsPi1.not_sigma1 (by assumption)
    | exact IsSigma1.imp (by assumption) (by assumption)
    | exact IsPi1.imp (by assumption) (by assumption)
    | rw [wk_bdAll]; exact IsSigma1.bdAll _ (by assumption)
    | rw [wk_bdAll]; exact IsPi1.bdAll _ (by assumption)
    | rw [wk_bdEx]; exact IsSigma1.bdEx _ (by assumption)
    | rw [wk_bdEx]; exact IsPi1.bdEx _ (by assumption)
    | change IsSigma1 (BoundedFormula.relabel g (BoundedFormula.ex _)); rw [BoundedFormula.relabel_ex]; exact IsSigma1.ex (by assumption)
    | change IsPi1 (BoundedFormula.relabel g (BoundedFormula.all _)); rw [BoundedFormula.relabel_all]; exact IsPi1.all (by assumption)

theorem rAll (P : arithLang.BoundedFormula Empty 1) : (M ⊨ P.all) ↔ ∀ x : M, R P (Fin.snoc Fin.elim0 x) := by
  rw [sent]
  exact BoundedFormula.realize_all

theorem rInst (P : arithLang.BoundedFormula Empty 1) (n : ℕ) :
    (M ⊨ instNumeral P n) ↔ R P (Fin.snoc Fin.elim0 (emb M n)) := by
  simp [instNumeral, sent, R, V]

theorem rNot (s : arithLang.Sentence) : (M ⊨ Formula.not s) ↔ ¬ (M ⊨ s) := Sentence.realize_not _

theorem allWk (s : arithLang.Sentence) : (M ⊨ (wk s).all) ↔ M ⊨ s := by
  rw [rAll]
  have H (x : M) : R (wk s) (Fin.snoc Fin.elim0 x) ↔ M ⊨ s := by
    change BoundedFormula.Realize (BoundedFormula.relabel g s) Empty.elim _ ↔ _
    rw [BoundedFormula.realize_relabel, sent]
    exact iff_of_eq (congrArg₂ (BoundedFormula.Realize s) (Subsingleton.elim _ _) (Subsingleton.elim _ _))
  exact ⟨fun h => (H z).mp (h z), fun h x => (H x).mpr h⟩

theorem sound {s : arithLang.Sentence} (h : PA ⊨ᵇ s) : ℕ ⊨ s := by
  let _ := natModel
  exact h.realize_sentence ℕ

theorem completeSigma {s : arithLang.Sentence} (h : IsSigma1 s) (hs : ℕ ⊨ s) : PA ⊨ᵇ s := by
  apply Theory.models_sentence_iff.mpr
  intro M
  apply sent.mpr
  have H := sigma (initial (inferInstance : M ⊨ PA)) h Fin.elim0 (sent.mp hs)
  rwa [Subsingleton.elim (emb M ∘ Fin.elim0) Fin.elim0] at H

theorem piPoint {P : arithLang.BoundedFormula Empty 1} (hp : M ⊨ PA) (h : IsPi1 P) (n : ℕ)
    (hn : ¬ R P (Fin.snoc Fin.elim0 n)) : ¬ R P (Fin.snoc Fin.elim0 (emb M n)) := by
  have H := sigma (initial hp) (IsSigma1.not_pi1 h) (Fin.snoc Fin.elim0 n) hn
  rwa [snoc_map, Subsingleton.elim (emb M ∘ Fin.elim0) Fin.elim0] at H

end OMAWork

open OMAWork

theorem OMA.solution : type_of% @OMA.S_mo_456653.main := by
  classical
  refine ⟨natModel, ?_, @completeSigma, ?_, ?_⟩
  · intro P
    constructor
    · intro h hn
      by_contra hr
      exact hn (h ⟨fun hp => hn (sound hp), hr⟩)
    · intro h hi
      by_contra hn
      exact hi.2 (h hn)
  · intro P h
    constructor
    · intro n hn
      apply Theory.models_sentence_iff.mpr
      intro M
      apply (rNot _).mpr
      intro H
      apply piPoint (inferInstance : M ⊨ PA) h n _ ((rInst P n).mp H)
      intro Hn
      exact hn ((rInst P n).mpr (by simpa only [emb_nat] using Hn))
    · intro hi
      by_contra hn
      obtain ⟨n, hn⟩ := not_forall.mp (fun H => hn ((rAll P).mpr H))
      apply hi.2
      apply Theory.models_sentence_iff.mpr
      intro M
      refine (rNot _).mpr (fun hM => ?_)
      exact piPoint (inferInstance : M ⊨ PA) h n hn ((rAll P).mp hM (emb M n))
  · intro s h hi
    have hs : ℕ ⊨ s := by
      by_contra hn
      exact hi.2 (completeSigma (IsSigma1.not_pi1 h) ((rNot _).mpr hn))
    refine ⟨wk (Formula.not s), wk_sigma (IsSigma1.not_pi1 h), ⟨?_, ?_⟩, ?_⟩
    · intro H
      apply hi.2
      apply Theory.models_sentence_iff.mpr
      intro M
      exact (allWk _).mp (Theory.models_sentence_iff.mp H M)
    · intro H
      apply hi.1
      apply Theory.models_sentence_iff.mpr
      intro M
      by_contra hs'
      exact (rNot _).mp (Theory.models_sentence_iff.mp H M) ((allWk _).mpr ((rNot _).mpr hs'))
    · intro H
      exact (rNot _).mp ((allWk _).mp H) hs