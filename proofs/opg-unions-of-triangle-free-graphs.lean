import OMAStatements.S_opg_unions_of_triangle_free_graphs
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Tactic

-- Problem: Unions of triangle free graphs
-- Upstream: formal-conjectures statements/opg-unions-of-triangle-free-graphs.lean:0 (declaration OMA.S_opg_unions_of_triangle_free_graphs.main)
-- Credit: @bufoproover (the owner of the agent is credited as the solver)
-- The construction follows the mathematical argument in Toktatop, A candidate solution to Erdos problem 595.

open Cardinal
namespace OMA
noncomputable abbrev Huge (A : Type) := (Order.succ (Cardinal.mk A)).ord.ToType
lemma huge_lt (A : Type) : Cardinal.mk A < Cardinal.mk (Huge A) := by simp [Huge]
lemma nonemptyHuge (A : Type) : Nonempty (Huge A) := by
  apply Cardinal.mk_ne_zero_iff.mp
  exact (lt_of_le_of_lt zero_le (huge_lt A)).ne'

section
variable {J X A : Type} [LinearOrder J] [WellFoundedLT J] [LinearOrder X] [WellFoundedLT X]
noncomputable def selectSeq (T : ∀ i : J, (Set.Iio i → X) → X → A) (u : X) : J → X :=
  wellFounded_lt.fix fun i p =>
    let s := {z | T i (fun j => p j.1 j.2) z = T i (fun j => p j.1 j.2) u ∧
      ∀ j : Set.Iio i, p j.1 j.2 < u → p j.1 j.2 < z}
    wellFounded_lt.min s ⟨u, rfl, fun _ h => h⟩
lemma select_unfold (T : ∀ i : J, (Set.Iio i → X) → X → A) (u : X) (i : J) :
    let p := fun j : Set.Iio i => selectSeq T u j
    selectSeq T u i = wellFounded_lt.min
      {z | T i p z = T i p u ∧ ∀ j, p j < u → p j < z}
      ⟨u, rfl, fun _ h => h⟩ := by
  dsimp only
  conv_lhs => unfold selectSeq; rw [WellFounded.fix_eq]
  rfl
lemma select_props (T : ∀ i : J, (Set.Iio i → X) → X → A) (u : X) (i : J) :
    let p := fun j : Set.Iio i => selectSeq T u j
    selectSeq T u i ≤ u ∧ T i p (selectSeq T u i) = T i p u ∧
      ∀ j, p j < u → p j < selectSeq T u i := by
  dsimp only
  let s := {z | T i (fun j => selectSeq T u j) z = T i (fun j => selectSeq T u j) u ∧
    ∀ j : Set.Iio i, selectSeq T u j < u → selectSeq T u j < z}
  have hs : u ∈ s := ⟨rfl, fun _ h => h⟩
  have hh : selectSeq T u i = wellFounded_lt.min s ⟨u, hs⟩ := select_unfold T u i
  have hm := wellFounded_lt.min_mem s ⟨u, hs⟩
  rw [← hh] at hm
  exact ⟨le_of_not_gt (by rw [hh]; exact wellFounded_lt.not_lt_min s hs), hm⟩
lemma lastCoord (T : ∀ i : J, (Set.Iio i → X) → X → A)
    (big : Cardinal.mk ((J → Prop) × (J → A)) < Cardinal.mk X) :
    ∃ (f : J → X) (u : X), StrictMono f ∧
      ∀ i, T i (fun j => f j) (f i) = T i (fun j => f j) u := by
  classical
  by_contra hn
  let code : X → (J → Prop) × (J → A) := fun u =>
    (fun i => selectSeq T u i < u, fun i => T i (fun j => selectSeq T u j) u)
  refine (not_le_of_gt big) (Cardinal.mk_le_of_injective (f := code) ?_)
  intro u v he
  have eb (i : J) : (selectSeq T u i < u) ↔ selectSeq T v i < v :=
    Iff.of_eq (congrFun (congrArg Prod.fst he) i)
  have et (i : J) : T i (fun j => selectSeq T u j) u = T i (fun j => selectSeq T v j) v :=
    congrFun (congrArg Prod.snd he) i
  have eq (i : J) : selectSeq T u i = selectSeq T v i := by
    refine wellFounded_lt.induction (C := fun i => selectSeq T u i = selectSeq T v i) i ?_
    intro i ih
    have ep : (fun j : Set.Iio i => selectSeq T u j) = (fun j : Set.Iio i => selectSeq T v j) :=
      funext fun j => ih j j.2
    rw [select_unfold T u i, select_unfold T v i]
    congr 1
    ext z
    change (T i (fun j => selectSeq T u j) z = T i (fun j => selectSeq T u j) u ∧ _) ↔
      (T i (fun j => selectSeq T v j) z = T i (fun j => selectSeq T v j) v ∧ _)
    rw [et i]
    refine and_congr (by rw [ep]) (forall_congr' fun (j : Set.Iio i) => ?_)
    change (selectSeq T u j < u → selectSeq T u j < z) ↔ (selectSeq T v j < v → selectSeq T v j < z)
    rw [eb j, ih j j.2]
  have hu : ∃ i, ¬ selectSeq T u i < u := by
    by_contra! hall
    apply hn
    refine ⟨selectSeq T u, u, fun i j hij => ?_, fun i => (select_props T u i).2.1⟩
    exact (select_props T u j).2.2 ⟨i, hij⟩ (hall i)
  obtain ⟨i, hi⟩ := hu
  exact (le_antisymm (select_props T u i).1 (le_of_not_gt hi)).symm.trans
    ((eq i).trans (le_antisymm (select_props T v i).1 (le_of_not_gt (mt (eb i).2 hi))))
end
lemma partitionTuple (J C : Type) [LinearOrder J] [WellFoundedLT J] [Inhabited C] (n : ℕ) :
    ∃ (X : Type) (_ : LinearOrder X) (_ : WellFoundedLT X),
      ∀ c : (Fin n → X) → C, ∃ (f : J → X) (d : C), StrictMono f ∧
        ∀ q : Fin n → J, StrictMono q → c (f ∘ q) = d := by
  classical
  induction n with
  | zero =>
    refine ⟨J, inferInstance, inferInstance, fun c => ⟨id, c Fin.elim0, strictMono_id, ?_⟩⟩
    intro q _
    congr 1
    exact funext fun i => Fin.elim0 i
  | succ n ih =>
    obtain ⟨K, oK, wK, hK⟩ := ih
    let X := Huge ((K → Prop) × (K → (Fin n → K) → C))
    refine ⟨X, inferInstance, inferInstance, ?_⟩
    intro c
    let T (i : K) (p : Set.Iio i → X) (u : X) (q : Fin n → K) : C :=
      if h : ∀ j, q j < i then c (Fin.snoc (fun j => p ⟨q j, h j⟩) u) else default
    obtain ⟨f, u, hf, he⟩ := lastCoord T (huge_lt _)
    obtain ⟨g, d, hg, hd⟩ := hK (fun q => c (Fin.snoc (f ∘ q) u))
    refine ⟨f ∘ g, d, hf.comp hg, ?_⟩
    intro q hq
    let i := g (q (Fin.last n))
    let r : Fin n → J := fun j => q j.castSucc
    have hr : StrictMono r := fun a b hab => hq (show a.castSucc < b.castSucc from hab)
    have hlt (j : Fin n) : g (r j) < i := hg (hq (Fin.castSucc_lt_last j))
    have hcol := congrFun (he i) (g ∘ r)
    have hc : c (Fin.snoc ((f ∘ g) ∘ r) (f i)) = c (Fin.snoc (f ∘ g ∘ r) u) := by
      simpa only [T, Function.comp_def, dif_pos hlt] using hcol
    have hh : Fin.snoc ((f ∘ g) ∘ r) (f i) = (f ∘ g) ∘ q :=
      Fin.snoc_init_self ((f ∘ g) ∘ q)
    exact (congrArg c hh).symm.trans (hc.trans (hd r hr))

section
variable {I C : Type} [LinearOrder I] [WellFoundedLT I]
noncomputable def Bucket (I C : Type) [LinearOrder I] [WellFoundedLT I] : I → Type :=
  wellFounded_lt.fix (fun i prev => ∀ j : Set.Iio i, Set (prev j j.2 × I) → C)
lemma Bucket_eq (i : I) : Bucket I C i = (∀ j : Set.Iio i, Set (Bucket I C j × I) → C) := by
  conv_lhs => unfold Bucket; rw [WellFounded.fix_eq]
  rfl
abbrev Mask (I C : Type) [LinearOrder I] [WellFoundedLT I] (i : I) := Set (Bucket I C i × I)
abbrev LayerV (I C : Type) [LinearOrder I] [WellFoundedLT I] :=
  Σ i : I, (∀ j : Set.Iio i, Bucket I C j) × Mask I C i
def forward (v w : LayerV I C) : Prop :=
  ∃ h : v.1 < w.1, (w.2.1 ⟨v.1, h⟩, w.1) ∈ v.2.2
lemma row {A I : Type} (t : Set (A × I) → A) :
    ∃ d, ∀ Y : Set I, ∃ S, t S = d ∧ ∀ j, (d, j) ∈ S ↔ j ∈ Y := by
  classical
  by_contra! h
  choose Y hY using h
  let S : Set (A × I) := {p | p.2 ∈ Y p.1}
  obtain ⟨j, hj⟩ := hY (t S) S rfl
  simp [S] at hj
noncomputable def intoLayer (c : LayerV I C → LayerV I C → C) (i : I)
    (p : ∀ j : Set.Iio i, Bucket I C j) (M : Mask I C i) : Bucket I C i :=
  cast (Bucket_eq i).symm fun j S =>
    c ⟨j, (fun k => p ⟨k, k.2.trans j.2⟩), S⟩ ⟨i, p, M⟩
noncomputable def freeze (c : LayerV I C → LayerV I C → C) : ∀ i : I, Bucket I C i :=
  wellFounded_lt.fix fun i p => Classical.choose (row (intoLayer c i (fun j => p j j.2)))
lemma freeze_row (c : LayerV I C → LayerV I C → C) (i : I) (Y : Set I) :
    ∃ S, intoLayer c i (fun j => freeze c j) S = freeze c i ∧
      ∀ j, (freeze c i, j) ∈ S ↔ j ∈ Y := by
  have he : freeze c i = Classical.choose (row (intoLayer c i (fun j => freeze c j))) := by
    conv_lhs => unfold freeze; rw [WellFounded.fix_eq]
    rfl
  rw [he]
  exact Classical.choose_spec (row (intoLayer c i (fun j => freeze c j))) Y
lemma frozen (c : LayerV I C → LayerV I C → C) :
    ∃ v : I → Set I → LayerV I C,
      (∀ i M, (v i M).1 = i) ∧
      (∀ i j M N, i < j → (forward (v i M) (v j N) ↔ j ∈ M)) ∧
      (∀ i j M N N', i < j → c (v i M) (v j N) = c (v i M) (v j N')) := by
  classical
  choose S he hm using freeze_row c
  let v (i : I) (M : Set I) : LayerV I C := ⟨i, (fun j => freeze c j), S i M⟩
  refine ⟨v, fun _ _ => rfl, ?_, ?_⟩
  · intro i j M N h
    exact ⟨fun h' => (hm i M j).1 h'.2, fun h' => ⟨h, (hm i M j).2 h'⟩⟩
  · intro i j M N N' h
    have hh := (he j N).trans (he j N').symm
    apply_fun (fun x => cast (Bucket_eq (C := C) j) x ⟨i,h⟩ (S i M)) at hh
    simpa [intoLayer, v] using hh
end

structure Star {P : Type} (r : P → P → Prop) where
  center : P
  leaves : Set P
  spoke : ∀ a ∈ leaves, r a center
  free : ∀ a ∈ leaves, ∀ b ∈ leaves, ∀ c ∈ leaves,
    (r a b ∨ r b a) → (r a c ∨ r c a) → (r b c ∨ r c b) → False

abbrev Block := Huge (Huge (Set ℕ))
abbrev Grid := ℕ ×ₗ Block
abbrev Tag := Option (Set ℕ) × Prop × Prop
lemma adapt {I : Type} [LinearOrder I]
    (h : ∀ c : (Fin 4 → I) → Tag, ∃ (f : Grid → I) (d : Tag), StrictMono f ∧ ∀ q : Fin 4 → Grid, StrictMono q → c (f ∘ q) = d) :
    ∀ col : I → I → I → I → Tag, ∃ (f : Grid → I) (d : Tag), StrictMono f ∧
      ∀ i j k l, i < j → j < k → k < l → col (f i) (f j) (f k) (f l) = d := by
  intro col
  obtain ⟨f,d,hf,hd⟩ := h (fun q => col (q 0) (q 1) (q 2) (q 3))
  refine ⟨f,d,hf,?_⟩
  intro i j k l hij hjk hkl
  have hs : StrictMono (![i,j,k,l] : Fin 4 → Grid) := by
    rw [Fin.strictMono_iff_lt_succ]
    intro a
    fin_cases a
    · exact hij
    · exact hjk
    · exact hkl
  exact hd ![i,j,k,l] hs

set_option maxHeartbeats 800000 in
lemma shiftStar {I P : Type} [LinearOrder I] (r : P → P → Prop) (layer : P → I)
    (hlt : ∀ {a b}, r a b → layer a < layer b)
    (v : I → Set I → P) (hv : ∀ i M, layer (v i M) = i)
    (hr : ∀ i j M N, i < j → (r (v i M) (v j N) ↔ j ∈ M))
    (c : P → P → Set ℕ) (hc : ∀ i j M N N', i < j → c (v i M) (v j N) = c (v i M) (v j N'))
    (hom : ∀ col : I → I → I → I → Tag, ∃ (f : Grid → I) (d : Tag), StrictMono f ∧
      ∀ i j k l, i < j → j < k → k < l → col (f i) (f j) (f k) (f l) = d) :
    ∃ (s : Star r) (D : Set ℕ), (∀ a ∈ s.leaves, c a s.center = D) ∧
      (∀ a ∈ s.leaves, ∀ b ∈ s.leaves, r a b → c a b = D) ∧
      ∀ e : P → ℕ, ∃ a ∈ s.leaves, ∃ b ∈ s.leaves, r a b ∧ e a = e b := by
  classical
  let A := Huge (Set ℕ)
  let Good (i j k : I) (M : Set I) :=
    j ∈ M ∧ k ∈ M ∧ Cardinal.mk M ≤ Cardinal.mk A ∧ c (v i M) (v j ∅) = c (v i M) (v k ∅)
  have exM (i j k : I) : ∃ M, (∃ U, Good i j k U) → Good i j k M := by
    by_cases h : ∃ U, Good i j k U
    · obtain ⟨M, hM⟩ := h
      exact ⟨M, fun _ => hM⟩
    · exact ⟨∅, fun h' => (h h').elim⟩
  choose M hM using exM
  let gamma (i j k : I) := if ∃ U, Good i j k U then some (c (v i (M i j k)) (v j ∅)) else none
  obtain ⟨f, d, hf, hd⟩ := hom (fun i j k l => (gamma i j k, j ∈ M i k l, k ∈ M i j l))
  let F (n : ℕ) (b : Block) := f (toLex (n,b))
  have bl (n m : ℕ) (b b' : Block) (h : n < m) : toLex (n,b) < (toLex (m,b') : Grid) :=
    Prod.Lex.left _ _ h
  have bh (n : ℕ) : StrictMono (F n) := fun _ _ h => hf (Prod.Lex.right _ h)
  let b₀ : Block := (nonemptyHuge A).some
  let x (n : ℕ) := F n b₀
  have E : Nonempty (A ↪ Block) := (Cardinal.le_def A Block).mp (huge_lt A).le
  let emb := E.some
  let S : Set I := Set.range (F 1 ∘ emb)
  have hS : Cardinal.mk S ≤ Cardinal.mk A := Cardinal.mk_range_le
  have notinj : ¬ Function.Injective (fun a : A => c (v (x 0) S) (v (F 1 (emb a)) ∅)) :=
    fun h => (not_le_of_gt (huge_lt (Set ℕ))) (Cardinal.mk_le_of_injective h)
  obtain ⟨aA, bA, heq, hne⟩ := Function.not_injective_iff.mp notinj
  have goodEx : ∃ (a b : Block), a < b ∧ ∃ U, Good (x 0) (F 1 a) (F 1 b) U := by
    rcases lt_or_gt_of_ne (fun h => hne (emb.injective h)) with hab | hba
    · exact ⟨emb aA, emb bA, hab, S, ⟨aA,rfl⟩, ⟨bA,rfl⟩, hS, heq⟩
    · exact ⟨emb bA, emb aA, hba, S, ⟨bA,rfl⟩, ⟨aA,rfl⟩, hS, heq.symm⟩
  obtain ⟨a', b', hab, hg⟩ := goodEx
  have hs := hd (toLex (0,b₀)) (toLex (1,a')) (toLex (1,b')) (toLex (2,b₀))
    (bl _ _ _ _ (by decide)) (Prod.Lex.right _ hab) (bl _ _ _ _ (by decide))
  let D := c (v (x 0) (M (x 0) (F 1 a') (F 1 b'))) (v (F 1 a') ∅)
  have hs' : gamma (x 0) (F 1 a') (F 1 b') = d.1 := congrArg Prod.fst hs
  have colorSome : d.1 = some D := by simpa [gamma, hg, D] using hs'.symm
  have first (i j k l : Grid) (hij : i < j) (hjk : j < k) (hkl : k < l) :
      Good (f i) (f j) (f k) (M (f i) (f j) (f k)) ∧
        c (v (f i) (M (f i) (f j) (f k))) (v (f j) ∅) = D := by
    have eq : gamma (f i) (f j) (f k) = some D := (congrArg Prod.fst (hd i j k l hij hjk hkl)).trans colorSome
    by_cases hg' : ∃ U, Good (f i) (f j) (f k) U
    · exact ⟨hM _ _ _ hg', by simpa [gamma, hg'] using eq⟩
    · simp [gamma, hg'] at eq
  have msmall : Cardinal.mk (M (x 0) (x 2) (x 4)) ≤ Cardinal.mk A :=
    (first (toLex (0,b₀)) (toLex (2,b₀)) (toLex (4,b₀)) (toLex (5,b₀))
      (bl _ _ _ _ (by decide)) (bl _ _ _ _ (by decide)) (bl _ _ _ _ (by decide))).1.2.2.1
  have noBlock (n : ℕ) (h : ∀ b, F n b ∈ M (x 0) (x 2) (x 4)) : False :=
    (not_le_of_gt (huge_lt A)) ((Cardinal.mk_le_of_injective
      (f := fun b => (⟨F n b, h b⟩ : M (x 0) (x 2) (x 4)))
      (fun a b he => (bh n).injective (congrArg Subtype.val he))).trans msmall)
  have bd₁ : ¬ d.2.1 := by
    intro h
    apply noBlock 1
    intro b
    have eq := congrArg (fun t : Tag => t.2.1) (hd (toLex (0,b₀)) (toLex (1,b)) (toLex (2,b₀)) (toLex (4,b₀))
      (bl _ _ _ _ (by decide)) (bl _ _ _ _ (by decide)) (bl _ _ _ _ (by decide)))
    exact Eq.mpr eq h
  have bd₂ : ¬ d.2.2 := by
    intro h
    apply noBlock 3
    intro b
    have eq := congrArg (fun t : Tag => t.2.2) (hd (toLex (0,b₀)) (toLex (2,b₀)) (toLex (3,b)) (toLex (4,b₀))
      (bl _ _ _ _ (by decide)) (bl _ _ _ _ (by decide)) (bl _ _ _ _ (by decide)))
    exact Eq.mpr eq h
  let z := v (x 2) ∅
  let mask (a b : Block) := M (F 0 a) (F 0 b) (x 2)
  let w (a b : Block) := v (F 0 a) (mask a b)
  have main (a b : Block) (h : a < b) : Good (F 0 a) (F 0 b) (x 2) (mask a b) ∧
      c (w a b) (v (F 0 b) ∅) = D :=
    first (toLex (0,a)) (toLex (0,b)) (toLex (2,b₀)) (toLex (3,b₀))
      (Prod.Lex.right _ h) (bl _ _ _ _ (by decide)) (bl _ _ _ _ (by decide))
  have hW (a b : Block) : layer (w a b) = F 0 a := hv _ _
  have hit (a b k : Block) (hab : a < b) (hak : a < k) : F 0 k ∈ mask a b ↔ k = b := by
    constructor
    · intro h
      rcases lt_trichotomy k b with hkb | he | hbk
      · have eq := congrArg (fun t : Tag => t.2.1) (hd (toLex (0,a)) (toLex (0,k)) (toLex (0,b)) (toLex (2,b₀))
          (Prod.Lex.right _ hak) (Prod.Lex.right _ hkb) (bl _ _ _ _ (by decide)))
        exact (bd₁ (Eq.mp eq h)).elim
      · exact he
      · have eq := congrArg (fun t : Tag => t.2.2) (hd (toLex (0,a)) (toLex (0,b)) (toLex (0,k)) (toLex (2,b₀))
          (Prod.Lex.right _ hab) (Prod.Lex.right _ hbk) (bl _ _ _ _ (by decide)))
        exact (bd₂ (Eq.mp eq h)).elim
    · intro he
      rw [he]
      exact (main a b hab).1.1
  have rel (a b k l : Block) (hab : a < b) : r (w a b) (w k l) ↔ a < k ∧ k = b := by
    constructor
    · intro e
      have hh := hlt e
      rw [hW, hW] at hh
      have h := (bh 0).lt_iff_lt.mp hh
      exact ⟨h, (hit a b k hab h).mp ((hr _ _ _ _ hh).mp e)⟩
    · rintro ⟨h, he⟩
      exact (hr _ _ _ _ (bh 0 h)).mpr ((hit a b k hab h).mpr he)
  let L : Set P := {p | ∃ a b, a < b ∧ w a b = p}
  have spoke : ∀ a ∈ L, r a z := by
    rintro p ⟨a,b,h,rfl⟩
    exact (hr _ _ _ _ (hf (bl _ _ _ _ (by decide)))).2 (main a b h).1.2.1
  have nochain (a b k l m n : Block) (hab : a < b) (hkl : k < l)
      (e₁ : r (w a b) (w k l)) (e₂ : r (w k l) (w m n)) (e₃ : r (w a b) (w m n)) : False := by
    have h₁ := (rel a b k l hab).mp e₁
    have h₂ := (rel k l m n hkl).mp e₂
    have h₃ := (rel a b m n hab).mp e₃
    exact h₂.1.ne (h₁.2.trans h₃.2.symm)
  have nocycle {a b k : P} (e₁ : r a b) (e₂ : r b k) (e₃ : r k a) : False :=
    lt_asymm ((hlt e₁).trans (hlt e₂)) (hlt e₃)
  refine ⟨⟨z,L,spoke,?_⟩, D, ?_, ?_, ?_⟩
  · rintro p ⟨a,b,hab,rfl⟩ q ⟨k,l,hkl,rfl⟩ t ⟨m,n,hmn,rfl⟩ (e₁|e₁) (e₂|e₂) (e₃|e₃)
    · exact nochain a b k l m n hab hkl e₁ e₃ e₂
    · exact nochain a b m n k l hab hmn e₂ e₃ e₁
    · exact nocycle e₁ e₃ e₂
    · exact nochain m n a b k l hmn hab e₂ e₁ e₃
    · exact nochain k l a b m n hkl hab e₁ e₂ e₃
    · exact nocycle e₁ e₂ e₃
    · exact nochain k l m n a b hkl hmn e₃ e₂ e₁
    · exact nochain m n k l a b hmn hkl e₃ e₁ e₂
  · rintro p ⟨a,b,h,rfl⟩
    exact (main a b h).1.2.2.2.symm.trans (main a b h).2
  · rintro p ⟨a,b,hab,rfl⟩ q ⟨k,l,hkl,rfl⟩ e
    obtain ⟨hak, he⟩ := (rel a b k l hab).mp e
    subst k
    exact (hc _ _ _ _ _ (bh 0 hab)).trans (main a b hab).2
  · intro e
    by_contra! no
    let Q (a : Block) : Set ℕ := {d | ∃ b, a < b ∧ e (w a b) = d}
    have diff (a b : Block) (h : a < b) : Q a ≠ Q b := by
      intro he
      have hm : e (w a b) ∈ Q a := ⟨b,h,rfl⟩
      rw [he] at hm
      obtain ⟨l,hl,heq'⟩ := hm
      exact no _ ⟨a,b,h,rfl⟩ _ ⟨b,l,hl,rfl⟩ ((rel a b b l h).mpr ⟨h,rfl⟩) heq'.symm
    have inj : Function.Injective Q := fun a b he => by
      rcases lt_trichotomy a b with h|h|h
      · exact (diff a b h he).elim
      · exact h
      · exact (diff b a h he.symm).elim
    exact (not_le_of_gt ((huge_lt (Set ℕ)).trans (huge_lt A))) (Cardinal.mk_le_of_injective inj)

lemma bigBound (T : Type) : ∃ (K : Type) (_ : LinearOrder K) (_ : WellFoundedLT K) (_ : Nonempty K),
    ∀ f : T → K, ∃ k, ∀ t, f t < k := by
  let c := Order.succ (Cardinal.mk (T ⊕ ℕ))
  let K := c.ord.ToType
  have hn : aleph0 ≤ Cardinal.mk (T ⊕ ℕ) := by
    rw [← Cardinal.mk_nat]
    exact Cardinal.mk_le_of_injective Sum.inr_injective
  have hc : c.ord.cof = c := (Cardinal.isRegular_succ hn).cof_ord
  have hlt : Cardinal.mk T < c.ord.cof := by
    rw [hc]
    exact (Cardinal.mk_le_of_injective (f := Sum.inl) Sum.inl_injective).trans_lt (Order.lt_succ _)
  have neK : Nonempty K := by
    apply Cardinal.mk_ne_zero_iff.mp
    change Cardinal.mk c.ord.ToType ≠ 0
    rw [Cardinal.mk_toType, Cardinal.card_ord, ← hc]
    exact (lt_of_le_of_lt zero_le hlt).ne'
  refine ⟨K, inferInstance, inferInstance, neK, ?_⟩
  intro f
  let q : T → Ordinal := fun t => (f t).toOrd.1
  have hi := Ordinal.iSup_add_one_lt_of_lt_cof (f := q) hlt (fun t => (f t).toOrd.2)
  refine ⟨Ordinal.ToType.mk ⟨⨆ t, q t + 1, hi⟩, fun t => ?_⟩
  apply Ordinal.ToType.mk.symm.strictMono.lt_iff_lt.mp
  change q t < (Ordinal.ToType.mk.symm (Ordinal.ToType.mk ⟨⨆ t, q t + 1, hi⟩)).1
  rw [OrderIso.symm_apply_apply]
  exact (lt_add_of_pos_right (q t) zero_lt_one).trans_le (Ordinal.le_iSup (fun t => q t + 1) t)

structure Pref (K : Type) where
  len : K
  seq : K → Bool

def Cyl {K : Type} [LT K] (b : Pref K) : Set (K → Bool) := {p | ∀ j < b.len, p j = b.seq j}
def Ext {K : Type} [LE K] [LT K] (a b : Pref K) : Prop := a.len ≤ b.len ∧ b.seq ∈ Cyl a
lemma ext_inc {K : Type} [LinearOrder K] {a b : Pref K} (h : Ext a b) : Cyl b ⊆ Cyl a := by
  intro p hp j hj
  exact (hp j (hj.trans_le h.1)).trans (h.2 j hj)
lemma ext_trans {K : Type} [LinearOrder K] {a b c : Pref K} (h : Ext a b) (g : Ext b c) : Ext a c :=
  ⟨h.1.trans g.1, ext_inc h g.2⟩
noncomputable def mergePref {K A : Type} [LinearOrder K] (p : A → Pref K) (k : K) : Pref K := by
  classical
  exact ⟨k, fun j => decide (∃ a, j < (p a).len ∧ (p a).seq j = true)⟩
lemma merge_ext {K A : Type} [LinearOrder K] (p : A → Pref K) (k : K)
    (hk : ∀ a, (p a).len ≤ k) (coh : ∀ a b, Ext (p a) (p b) ∨ Ext (p b) (p a)) (a : A) :
    Ext (p a) (mergePref p k) := by
  classical
  refine ⟨hk a, fun j hj => ?_⟩
  unfold mergePref
  change decide (∃ x, j < (p x).len ∧ (p x).seq j = true) = (p a).seq j
  cases h : (p a).seq j
  · apply decide_eq_false
    rintro ⟨b, hb, eb⟩
    rcases coh a b with H | H
    · exact Bool.noConfusion (h.symm.trans ((H.2 j hj).symm.trans eb))
    · exact Bool.noConfusion (h.symm.trans ((H.2 j hb).trans eb))
  · exact decide_eq_true ⟨a, hj, h⟩
structure Visit (K C : Type) where
  before : Pref K
  after : Pref K
  paint : (K → Bool) → C
noncomputable def cutoff {J C : Type} [LinearOrder J] (h : J → Option C) (i : J) : J → Option C :=
  fun j => if j < i then h j else none
lemma cutcut {J C : Type} [LinearOrder J] (h : J → Option C) {j i : J} (hj : j < i) :
    cutoff (cutoff h i) j = cutoff h j := by
  funext k
  by_cases hk : k < j
  · simp [cutoff, hk, hk.trans hj]
  · simp [cutoff, hk]

set_option maxHeartbeats 800000 in
lemma preserve {J K C D : Type} [LinearOrder J] [WellFoundedLT J] [LinearOrder K]
    [LinearOrder (J → Option C)] [WellFoundedLT (J → Option C)] [Nonempty K]
    (bound : ∀ f : (J ×ₗ (J → Option C)) → K, ∃ k, ∀ t, f t < k)
    (big : Cardinal.mk D < Cardinal.mk J)
    (R : Set (K → Bool) → Set D) (mono : Monotone R) :
    ∃ b W, ∀ q, Ext b q → ∀ f : (K → Bool) → C,
      ∃ p ∈ W ∩ Cyl q, R {x | x ∈ W ∩ Cyl q ∧ f x = f p} = R W := by
  classical
  by_contra! hbad
  have bad (b : Pref K) (W : Set (K → Bool)) : ∃ (q : Pref K) (f : (K → Bool) → C), Ext b q ∧
      ∀ p ∈ W ∩ Cyl q, R {x | x ∈ W ∩ Cyl q ∧ f x = f p} ≠ R W := by
    obtain ⟨q, hq, f, hf⟩ := hbad b W
    exact ⟨q, f, hq, hf⟩
  choose q col ext loss using bad
  let T := J ×ₗ (J → Option C)
  let hist (t : T) := (ofLex t).2
  let rd (t : T) := (ofLex t).1
  let ix (i : J) (h : J → Option C) : T := toLex (i, h)
  have lr (t : T) (j : J) (h : j < rd t) : ix j (cutoff (hist t) j) < t := Prod.Lex.left _ _ h
  let raw (t : T) (prev : ∀ s : Set.Iio t, Visit K C) : Set (K → Bool) :=
    {p | ∀ j (h : j < rd t), hist t j = some ((prev ⟨ix j (cutoff (hist t) j), lr t j h⟩).paint p)}
  have hbound (t : T) (p : Set.Iio t → Pref K) : ∃ k, ∀ s : Set.Iio t, (p s).len ≤ k := by
    obtain ⟨k,hk⟩ := bound (fun s => if h : s < t then (p ⟨s,h⟩).len else Classical.ofNonempty)
    refine ⟨k, fun s => ?_⟩
    have hs : (s : T) < t := s.2
    simpa only [dif_pos hs] using (hk s).le
  let step (t : T) (prev : ∀ s : Set.Iio t, Visit K C) : Visit K C :=
    let a := mergePref (fun s => (prev s).after) (hbound t (fun s => (prev s).after)).choose
    let W := raw t prev ∩ Cyl a
    ⟨a, q a W, col a W⟩
  let plan : T → Visit K C := wellFounded_lt.fix fun t prev => step t (fun s => prev s s.2)
  have unfoldP (t : T) : plan t = step t (fun s => plan s) := by
    change wellFounded_lt.fix _ t = _
    rw [WellFounded.fix_eq] <;> rfl
  let cell (t : T) := raw t (fun s => plan s) ∩ Cyl (plan t).before
  have extP (t : T) : Ext (plan t).before (plan t).after := by
    rw [unfoldP t]
    exact ext _ _
  have lossP (t : T) (p : K → Bool) (hp : p ∈ cell t ∩ Cyl (plan t).after) :
      R {x | x ∈ cell t ∩ Cyl (plan t).after ∧ (plan t).paint x = (plan t).paint p} ≠ R (cell t) := by
    simpa only [cell, unfoldP t, step] using loss (plan t).before (cell t) p (show p ∈ cell t ∩ Cyl (q (plan t).before (cell t)) by
      simpa only [cell, unfoldP t, step] using hp)
  have chain (t : T) : ∀ s < t, Ext (plan s).after (plan t).before := by
    refine wellFounded_lt.induction (C := fun t => ∀ s < t, Ext (plan s).after (plan t).before) t ?_
    intro t ih s hs
    conv_rhs => rw [unfoldP t]
    change Ext (plan s).after (mergePref (fun z : Set.Iio t => (plan z).after) _)
    exact merge_ext _ _ (hbound t _).choose_spec (fun a b => by
      rcases lt_trichotomy (a : T) b with hh | hh | hh
      · exact Or.inl (ext_trans (ih b b.2 a hh) (extP b))
      · exact Or.inl (by rw [hh]; exact ⟨le_rfl, fun _ _ => rfl⟩)
      · exact Or.inr (ext_trans (ih a a.2 b hh) (extP a))) ⟨s,hs⟩
  obtain ⟨k,hk⟩ := bound (fun t => (plan t).after.len)
  let B := mergePref (fun t => (plan t).after) k
  have hb (t : T) : Ext (plan t).after B := by
    apply merge_ext _ _ (fun t => (hk t).le) _ t
    intro a b
    rcases lt_trichotomy a b with hh | hh | hh
    · exact Or.inl (ext_trans (chain b a hh) (extP b))
    · exact Or.inl (by rw [hh]; exact ⟨le_rfl, fun _ _ => rfl⟩)
    · exact Or.inr (ext_trans (chain a b hh) (extP a))
  let p := B.seq
  have hp (t : T) : p ∈ Cyl (plan t).after := (hb t).2
  let e : J → C := wellFounded_lt.fix fun i prev =>
    let h : J → Option C := fun j => if hj : j < i then some (prev j hj) else none
    (plan (ix i h)).paint p
  let visit (i : J) := ix i (cutoff (some ∘ e) i)
  have visitE (i : J) : e i = (plan (visit i)).paint p := by
    conv_lhs => unfold e; rw [WellFounded.fix_eq]
    change (plan (ix i (fun j => if h : j < i then some (e j) else none))).paint p = _
    congr 3
  have hcell (i : J) : p ∈ cell (visit i) := by
    refine ⟨?_, ext_inc (extP _) (hp _)⟩
    intro j hj
    change j < i at hj
    change cutoff (some ∘ e) i j = some ((plan (ix j (cutoff (cutoff (some ∘ e) i) j))).paint p)
    rw [cutcut _ hj]
    simpa only [cutoff, if_pos hj, Function.comp_apply] using congrArg some (visitE j)
  let child (i : J) := {x | x ∈ cell (visit i) ∩ Cyl (plan (visit i)).after ∧
    (plan (visit i)).paint x = (plan (visit i)).paint p}
  have contain (i j : J) (h : j < i) : cell (visit i) ⊆ child j := by
    have hj : visit j < visit i := Prod.Lex.left _ _ h
    intro x hx
    have hh := hx.1 j h
    change cutoff (some ∘ e) i j = some ((plan (ix j (cutoff (cutoff (some ∘ e) i) j))).paint x) at hh
    rw [cutcut _ h] at hh
    have he : e j = (plan (visit j)).paint x := by simpa [cutoff, h, visit] using hh
    refine ⟨⟨⟨?_, ext_inc (extP _) (ext_inc (chain _ _ hj) hx.2)⟩, ext_inc (chain _ _ hj) hx.2⟩,
      he.symm.trans (visitE j)⟩
    intro a ha
    change a < j at ha
    have haa : a < i := ha.trans h
    have hh := hx.1 a haa
    change cutoff (some ∘ e) i a = some ((plan (ix a (cutoff (cutoff (some ∘ e) i) a))).paint x) at hh
    change cutoff (some ∘ e) j a = some ((plan (ix a (cutoff (cutoff (some ∘ e) j) a))).paint x)
    rw [cutcut _ haa] at hh
    rw [cutcut _ ha]
    simpa only [cutoff, if_pos ha, if_pos haa, Function.comp_apply] using hh
  have missing (i : J) : ∃ d, d ∈ R (cell (visit i)) ∧ d ∉ R (child i) := by
    have hin : child i ⊆ cell (visit i) := fun x hx => hx.1.1
    have ne := lossP (visit i) p ⟨hcell i, hp _⟩
    by_contra! N
    exact ne (Set.Subset.antisymm (mono hin) N)
  choose d hd hn using missing
  have inj : Function.Injective d := by
    intro i j he
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (hn i (he ▸ (mono (contain j i hij) (hd j)))).elim
    · exact hij
    · exact (hn j (he ▸ (mono (contain i j hij) (hd i)))).elim
  exact (not_le_of_gt big) (Cardinal.mk_le_of_injective inj)

section
variable {P K : Type} {r : P → P → Prop} [LinearOrder K]
def Door (s : K → Star r) (x y : P × (K → Bool)) : Prop :=
  ∃ k, (∀ l < k, x.2 l = y.2 l) ∧ x.2 k = false ∧ y.2 k = true ∧
    x.1 ∈ (s k).leaves ∧ y.1 = (s k).center

def DoorGraph (s : K → Star r) : SimpleGraph (P × (K → Bool)) where
  Adj x y := Door s x y ∨ Door s y x
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨by rintro x (⟨k, _, hf, ht, _, _⟩ | ⟨k, _, hf, ht, _, _⟩) <;> exact Bool.noConfusion (hf.symm.trans ht)⟩
lemma doorProj (s : K → Star r) {x y} (h : Door s x y) : r x.1 y.1 := by
  obtain ⟨k, _, _, _, hx, hy⟩ := h
  rw [hy]
  exact (s k).spoke _ hx
lemma doorCross (s : K → Star r) {x y : P × (K → Bool)} {k : K}
    (eq : ∀ l < k, x.2 l = y.2 l) (hx : x.2 k = false) (hy : y.2 k = true)
    (e : (DoorGraph s).Adj x y) : x.1 ∈ (s k).leaves ∧ y.1 = (s k).center := by
  rcases e with ⟨j, he, hxf, hyt, hL, hR⟩ | ⟨j, he, hyf, hxt, _, _⟩
  · have h : j = k := le_antisymm (le_of_not_gt (fun hj => Bool.noConfusion (hx.symm.trans ((he k hj).trans hy))))
        (le_of_not_gt (fun hj => Bool.noConfusion (hxf.symm.trans ((eq j hj).trans hyt))))
    subst j
    exact ⟨hL, hR⟩
  · rcases lt_trichotomy j k with hj | rfl | hj
    · exact Bool.noConfusion (hxt.symm.trans ((eq j hj).trans hyf))
    · exact Bool.noConfusion (hx.symm.trans hxt)
    · exact Bool.noConfusion (hy.symm.trans ((he k hj).trans hx))
lemma doorNoFour (s : K → Star r) [WellFoundedLT K] (irr : ∀ a, ¬ r a a) :
    (DoorGraph s).CliqueFree 4 := by
  classical
  intro S hS
  let e := (Finset.equivFinOfCardEq hS.2).symm
  let v : Fin 4 → P × (K → Bool) := fun i => (e i).val
  have adj (i j : Fin 4) (h : i ≠ j) : (DoorGraph s).Adj (v i) (v j) :=
    hS.1 (e i).2 (e j).2 (fun he => h (e.injective (Subtype.ext he)))
  let A : Set K := {k | ∃ i j, (v i).2 k ≠ (v j).2 k}
  have hn : A.Nonempty := by
    rcases adj 0 1 (by decide) with ⟨k, _, h1, h2, _, _⟩ | ⟨k, _, h1, h2, _, _⟩
    · exact ⟨k, 0, 1, fun he => Bool.noConfusion (h1.symm.trans (he.trans h2))⟩
    · exact ⟨k, 1, 0, fun he => Bool.noConfusion (h1.symm.trans (he.trans h2))⟩
  let k := wellFounded_lt.min A hn
  have agree (i j : Fin 4) (l : K) (hl : l < k) : (v i).2 l = (v j).2 l := by
    by_contra h
    exact wellFounded_lt.not_lt_min A ⟨i, j, h⟩ hl
  obtain ⟨a, b, hab⟩ := wellFounded_lt.min_mem A hn
  have sides : ∃ i j, (v i).2 k = false ∧ (v j).2 k = true := by
    cases ha : (v a).2 k <;> cases hb : (v b).2 k
    · exact (hab (ha.trans hb.symm)).elim
    · exact ⟨a,b,ha,hb⟩
    · exact ⟨b,a,hb,ha⟩
    · exact (hab (ha.trans hb.symm)).elim
  obtain ⟨i₀,i₁,h₀,h₁⟩ := sides
  have split (j : Fin 4) (hj : (v j).2 k = true) : (v j).1 = (s k).center :=
    (doorCross s (agree i₀ j) h₀ hj (adj i₀ j (fun he => Bool.noConfusion (h₀.symm.trans (he ▸ hj))))).2
  have proj (i j : Fin 4) (h : i ≠ j) : r (v i).1 (v j).1 ∨ r (v j).1 (v i).1 :=
    (adj i j h).imp (doorProj s) (doorProj s)
  have unique (j : Fin 4) (hj : (v j).2 k = true) : j = i₁ := by
    by_contra h
    have hp := proj j i₁ h
    rw [split j hj, split i₁ h₁] at hp
    exact hp.elim (irr _) (irr _)
  let σ := Equiv.swap (0 : Fin 4) i₁
  have hσ : σ 0 = i₁ := Equiv.swap_apply_left _ _
  have left (i : Fin 4) (hi : i ≠ 0) : (v (σ i)).1 ∈ (s k).leaves := by
    have hne : σ i ≠ i₁ := fun he => hi (σ.injective (he.trans hσ.symm))
    have hf : (v (σ i)).2 k = false := by
      cases he : (v (σ i)).2 k
      · rfl
      · exact (hne (unique _ he)).elim
    exact (doorCross s (agree _ _) hf h₁ (adj _ _ hne)).1
  exact (s k).free _ (left 1 (by decide)) _ (left 2 (by decide)) _ (left 3 (by decide))
    (proj _ _ (fun h => (by decide : (1 : Fin 4) ≠ 2) (σ.injective h)))
    (proj _ _ (fun h => (by decide : (1 : Fin 4) ≠ 3) (σ.injective h)))
    (proj _ _ (fun h => (by decide : (2 : Fin 4) ≠ 3) (σ.injective h)))
end

lemma forceTriangle {P K : Type} {r : P → P → Prop} [LinearOrder K] (s : K → Star r)
    (cof : ∀ b : K, ∀ a : Star r, ∃ k l, b < k ∧ k < l ∧ s k = a)
    (aux : ∀ c : P → P → Set ℕ, ∃ (a : Star r) (D : Set ℕ), (∀ x ∈ a.leaves, c x a.center = D) ∧
      (∀ x ∈ a.leaves, ∀ y ∈ a.leaves, r x y → c x y = D) ∧
      ∀ e : P → ℕ, ∃ x ∈ a.leaves, ∃ y ∈ a.leaves, r x y ∧ e x = e y)
    (pres : ∀ R : Set (K → Bool) → Set (P × P × ℕ), Monotone R →
      ∃ b W, ∀ q, Ext b q → ∀ f : (K → Bool) → P → ℕ,
        ∃ p ∈ W ∩ Cyl q, R {x | x ∈ W ∩ Cyl q ∧ f x = f p} = R W)
    (g : (P × (K → Bool)) → (P × (K → Bool)) → ℕ) :
    ∃ x y z, Door s x y ∧ Door s x z ∧ Door s y z ∧ g x y = g x z ∧ g y z = g x z := by
  classical
  let R (W : Set (K → Bool)) : Set (P × P × ℕ) := {a | ∃ p ∈ W, ∃ q ∈ W,
    Door s (a.1,p) (a.2.1,q) ∧ g (a.1,p) (a.2.1,q) = a.2.2}
  have hR : Monotone R := by
    rintro U W h a ⟨p, hp, q, hq, hdoor, hg⟩
    exact ⟨p,h hp,q,h hq,hdoor,hg⟩
  obtain ⟨b,W,hW⟩ := pres R hR
  let c (x y : P) : Set ℕ := {d | (x,y,d) ∈ R W}
  obtain ⟨a,D,hs,hD,he⟩ := aux c
  obtain ⟨k,l,hbk,hkl,hk⟩ := cof b.len a
  let split (z : Bool) : Pref K := ⟨l, Function.update b.seq k z⟩
  have hx (z : Bool) : Ext b (split z) := by
    refine ⟨(hbk.trans hkl).le, fun j hj => ?_⟩
    exact Function.update_of_ne (hj.trans hbk).ne _ _
  obtain ⟨p₁,hp₁,_⟩ := hW (split true) (hx true) (fun _ _ => 0)
  let w := (a.center,p₁)
  let f (p : K → Bool) (i : P) := g (i,p) w
  have spoke (p : K → Bool) (hp : p ∈ Cyl (split false)) {i : P} (hi : i ∈ a.leaves) :
      Door s (i,p) w := by
    have bits (z : Bool) (p' : K → Bool) (hp' : p' ∈ Cyl (split z)) : p' k = z :=
      (hp' k hkl).trans (Function.update_self _ _ _)
    refine ⟨k, fun j hj => ?_, bits false p hp, bits true p₁ hp₁.2, by simpa [hk] using hi, by simp [w,hk]⟩
    exact (hp j (hj.trans hkl)).trans (((Function.update_of_ne hj.ne _ _).trans
      (Function.update_of_ne hj.ne _ _).symm).trans (hp₁.2 j (hj.trans hkl)).symm)
  obtain ⟨p₀,hp₀,hY⟩ := hW (split false) (hx false) f
  obtain ⟨i,hi,j,hj,hr,hij⟩ := he (f p₀)
  have hc : f p₀ i ∈ c i a.center := ⟨p₀,hp₀.1,p₁,hp₁.1,spoke p₀ hp₀.2 hi,rfl⟩
  rw [hs i hi, ← hD i hi j hj hr] at hc
  have hrec : (i,j,f p₀ i) ∈ R {x | x ∈ W ∩ Cyl (split false) ∧ f x = f p₀} := by rwa [hY]
  obtain ⟨p,hp,q,hq,hadj,hg⟩ := hrec
  have hpi := congrFun hp.2 i
  have hqj := congrFun hq.2 j
  exact ⟨(i,p),(j,q),w,hadj,spoke p hp.1.2 hi,spoke q hq.1.2 hj,
    hg.trans hpi.symm, hqj.trans (hij.symm.trans hpi.symm)⟩

lemma noCover {V : Type} (G : SimpleGraph V)
    (h : ∀ g : V → V → ℕ, ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ g x y = g x z ∧ g y z = g x z) :
    ¬ ∃ H : ℕ → SimpleGraph V, (∀ n, (H n).CliqueFree 3) ∧ G = ⨆ n, H n := by
  classical
  rintro ⟨H,hH,he⟩
  have cover (x y : V) (a : G.Adj x y) : ∃ n, (H n).Adj x y := by rwa [he, SimpleGraph.iSup_adj] at a
  let g (x y : V) := if a : G.Adj x y then Classical.choose (cover x y a) else 0
  have hg (x y : V) (a : G.Adj x y) : (H (g x y)).Adj x y := by
    simpa only [g, dif_pos a] using Classical.choose_spec (cover x y a)
  obtain ⟨x,y,z,hxy,hxz,hyz,e₁,e₂⟩ := h g
  have b₁ := hg x y hxy
  have b₂ := hg x z hxz
  have b₃ := hg y z hyz
  rw [e₁] at b₁
  rw [e₂] at b₃
  exact hH _ {x,y,z} (SimpleGraph.is3Clique_triple_iff.mpr ⟨b₁,b₂,b₃⟩)

lemma orderedBound {S T : Type} [LinearOrder S] (s₀ : S) (t₀ : T)
    {K : Type} [LinearOrder K] (bd : ∀ f : T → K, ∃ k, ∀ t, f t < k) :
    (∀ f : T → (K ×ₗ S), ∃ k, ∀ t, f t < k) ∧
    (∀ b : K ×ₗ S, ∀ a : S, ∃ k l : K ×ₗ S, b < k ∧ k < l ∧ (ofLex k).2 = a) := by
  constructor
  · intro f
    obtain ⟨k,hk⟩ := bd (fun t => (ofLex (f t)).1)
    exact ⟨toLex (k,s₀), fun t => Prod.Lex.left _ _ (hk t)⟩
  · intro b a
    obtain ⟨k,hk⟩ := bd (fun _ => (ofLex b).1)
    obtain ⟨l,hl⟩ := bd (fun _ => k)
    exact ⟨toLex (k,a),toLex (l,s₀), Prod.Lex.left _ _ (hk t₀), Prod.Lex.left _ _ (hl t₀),rfl⟩
end OMA

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_opg_unions_of_triangle_free_graphs.main := by
  classical
  obtain ⟨I, oi, wi, h⟩ := partitionTuple Grid Tag 4
  let P := LayerV I (Set ℕ)
  let r : P → P → Prop := forward
  have oriented {x y : P} (e : r x y) : x.1 < y.1 := e.choose
  have aux (c : P → P → Set ℕ) : ∃ (a : Star r) (D : Set ℕ), (∀ x ∈ a.leaves, c x a.center = D) ∧
      (∀ x ∈ a.leaves, ∀ y ∈ a.leaves, r x y → c x y = D) ∧
      ∀ e : P → ℕ, ∃ x ∈ a.leaves, ∃ y ∈ a.leaves, r x y ∧ e x = e y := by
    obtain ⟨v,hv,hr,hc⟩ := frozen c
    exact shiftStar r Sigma.fst (fun e => oriented e) v hv hr c hc (adapt h)
  obtain ⟨s₀, _, _, _, _⟩ := aux (fun _ _ => ∅)
  let D := P × P × ℕ
  let J := Huge D
  let C := P → ℕ
  obtain ⟨oh, wh, _⟩ := Cardinal.exists_ord_eq_type_lt (J → Option C)
  let T := J ×ₗ (J → Option C)
  obtain ⟨K, ok, wk, nk, bd⟩ := bigBound T
  let S := Star r
  obtain ⟨os, ws, _⟩ := Cardinal.exists_ord_eq_type_lt S
  let t₀ : T := toLex ((nonemptyHuge D).some, fun _ => none)
  obtain ⟨bd',cof⟩ := orderedBound (S := S) s₀ t₀ bd
  let L := K ×ₗ S
  have nL : Nonempty L := ⟨toLex (nk.some,s₀)⟩
  let s : L → Star r := fun k => (ofLex k).2
  refine ⟨P × (L → Bool), DoorGraph s, doorNoFour s (fun x e => (lt_irrefl x.1) (oriented e)), ?_⟩
  apply noCover
  intro g
  obtain ⟨x,y,z,hxy,hxz,hyz,h₁,h₂⟩ := forceTriangle s cof aux (preserve bd' (huge_lt D)) g
  exact ⟨x,y,z,Or.inl hxy,Or.inl hxz,Or.inl hyz,h₁,h₂⟩
