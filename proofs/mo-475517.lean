import OMAStatements.S_mo_475517
import Mathlib

open OMA.S_mo_475517

namespace OMA

abbrev Bits := ℕ → Bool

def Agree {α : Type} (n : ℕ) (f g : ℕ → α) : Prop := ∀ i < n, f i = g i

@[simp] lemma pref_length {α : Type} (f : ℕ → α) (n : ℕ) : (prefixOf f n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [prefixOf, ih]

lemma pref_eq {α : Type} (f g : ℕ → α) (n : ℕ) : prefixOf f n = prefixOf g n ↔ Agree n f g := by
  induction n with
  | zero => simp [prefixOf, Agree]
  | succ n ih =>
    rw [show Agree (n+1) f g ↔ Agree n f g ∧ f n = g n by
      constructor
      · intro h
        exact ⟨fun i hi => h i (by omega), h n (by omega)⟩
      · rintro ⟨h, e⟩ i hi
        by_cases h' : i = n
        · simpa [h'] using e
        · exact h i (by omega), ← ih]
    constructor
    · intro h
      have hh := List.append_inj h (by simp)
      exact ⟨hh.1, by simpa using hh.2⟩
    · rintro ⟨h,e⟩
      simp [prefixOf, h, e]

lemma tree_down {α : Type} {T : List α → Prop} (hT : IsTree T) {f : ℕ → α} {m n : ℕ}
    (h : m ≤ n) (hn : T (prefixOf f n)) : T (prefixOf f m) := by
  induction n with
  | zero => simpa [show m = 0 by omega] using hn
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le h with e | e
    · simpa [e] using hn
    · exact ih (by omega) (hT _ _ hn)

def toBit (k : ℕ) : Bool := if k = 0 then false else true

@[simp] lemma bit_round (b : Bool) : toBit (if b then 1 else 0) = b := by cases b <;> rfl

lemma borel_formula (φ : ArithFormula) (env : ℕ → ℕ) : IsBorel2 (fun X Y => φ.eval X Y env) := by
  induction φ generalizing env with
  | eq t u =>
    have hh : IsBorel2 (fun X _ => ∃ k : ℕ, X 0 = toBit k) := .iUnion (fun k => .cylX _ _)
    have ht : IsBorel2 (fun _ _ => True) := by
      convert hh using 1
      funext X Y
      exact propext ⟨fun _ => ⟨if X 0 then 1 else 0, (bit_round _).symm⟩, fun _ => trivial⟩
    by_cases he : t.eval env = u.eval env
    · simpa [ArithFormula.eval, he] using ht
    · simpa [ArithFormula.eval, he] using IsBorel2.compl ht
  | memX t => exact .cylX _ _
  | memY t => exact .cylY _ _
  | not φ ih => exact .compl (ih env)
  | and φ ψ hφ hψ =>
    have h : IsBorel2 (fun X Y => ¬ ∃ k : ℕ, if k = 0 then ¬φ.eval X Y env else ¬ψ.eval X Y env) :=
      .compl (.iUnion (fun k => by
        by_cases hk : k = 0
        · simpa [hk] using IsBorel2.compl (hφ env)
        · simpa [hk] using IsBorel2.compl (hψ env)))
    convert h using 1
    funext X Y
    apply propext
    simp only [ArithFormula.eval, not_exists]
    constructor
    · rintro ⟨a,b⟩ k; split <;> tauto
    · intro h
      exact ⟨by simpa using h 0, by simpa using h 1⟩
  | existsN φ ih => exact .iUnion (fun k => ih (updateEnv env k))

-- Closed sets described by countably many tests decided by finite prefixes.
def LocalTest {α : Type} (P : (ℕ → α) → Prop) : Prop :=
  ∀ f, ∃ n, ∀ g, Agree n f g → (P f ↔ P g)

def ClosedCode {α : Type} (S : (ℕ → α) → Prop) : Prop :=
  ∃ P : ℕ → (ℕ → α) → Prop, (∀ k, LocalTest (P k)) ∧ ∀ f, S f ↔ ∀ k, P k f

def ProjCode {α : Type} (S : (ℕ → α) → Prop) : Prop :=
  ∃ C : (ℕ → α × ℕ) → Prop, ClosedCode C ∧ ∀ f, S f ↔ ∃ w : ℕ → ℕ, C (fun i => (f i, w i))

lemma local_comp {α β : Type} {P : (ℕ → β) → Prop} (hP : LocalTest P)
    (H : (ℕ → α) → (ℕ → β))
    (hH : ∀ n, ∃ m, ∀ f g, Agree m f g → Agree n (H f) (H g)) : LocalTest (fun f => P (H f)) := by
  intro f
  obtain ⟨n, hn⟩ := hP (H f)
  obtain ⟨m, hm⟩ := hH n
  exact ⟨m, fun g h => hn (H g) (hm f g h)⟩

lemma local_reindex {α β : Type} {P : (ℕ → β) → Prop} (hP : LocalTest P)
    (a b : ℕ → ℕ) (F : α → α → β) : LocalTest (fun f => P (fun i => F (f (a i)) (f (b i)))) := by
  apply local_comp hP (fun f i => F (f (a i)) (f (b i)))
  intro n
  refine ⟨(Finset.range n).sup (fun i => max (a i) (b i)) + 1, ?_⟩
  intro f g h i hi
  have hh := Finset.le_sup (f := fun i => max (a i) (b i)) (Finset.mem_range.mpr hi)
  dsimp
  rw [h (a i) (by omega), h (b i) (by omega)]

lemma code_tree {α : Type} {S : (ℕ → α) → Prop} (hS : ClosedCode S) :
    ∃ T : List α → Prop, IsTree T ∧ ∀ f, S f ↔ ∀ n, T (prefixOf f n) := by
  obtain ⟨P, hP, hS⟩ := hS
  refine ⟨fun s => ∃ g, prefixOf g s.length = s ∧ S g, ?_, ?_⟩
  · rintro s a ⟨g, hg, hs⟩
    simp only [List.length_append, List.length_singleton, prefixOf] at hg
    exact ⟨g, (List.append_inj hg (by simp)).1, hs⟩
  · intro f
    constructor
    · intro hf n
      exact ⟨f, by simp, hf⟩
    · intro hf
      apply (hS f).2
      intro k
      obtain ⟨n, hn⟩ := hP k f
      obtain ⟨g, hg, hs⟩ := hf n
      simp only [pref_length] at hg
      exact (hn g ((pref_eq f g n).1 hg.symm)).2 ((hS g).1 hs k)

lemma project_local {α : Type} {S : (ℕ → α) → Prop} (hS : LocalTest S) : ProjCode S := by
  refine ⟨fun f => S (fun i => (f i).1), ?_, ?_⟩
  · exact ⟨fun _ f => S (fun i => (f i).1), fun _ => local_reindex hS id id (fun (x : α × ℕ) _ => x.1),
      fun f => ⟨fun h _ => h, fun h => h 0⟩⟩
  · intro f
    exact ⟨fun h => ⟨fun _ => 0, h⟩, fun ⟨_, h⟩ => h⟩

lemma project_inter {α : Type} {S : ℕ → (ℕ → α) → Prop} (hS : ∀ k, ProjCode (S k)) :
    ProjCode (fun f => ∀ k, S k f) := by
  classical
  choose C hC hS using hS
  choose P hP hC using hC
  let H (k : ℕ) (f : ℕ → α × ℕ) (i : ℕ) := ((f i).1, (f (Nat.pair k i)).2)
  refine ⟨fun f => ∀ k, C k (H k f), ?_, ?_⟩
  · refine ⟨fun j f => P j.unpair.1 j.unpair.2 (H j.unpair.1 f), ?_, ?_⟩
    · intro j
      exact local_reindex (hP _ _) id (Nat.pair j.unpair.1) (fun (x y : α × ℕ) => (x.1, y.2))
    · intro f
      constructor
      · exact fun h j => (hC _ _).1 (h _) _
      · intro h k
        apply (hC _ _).2
        intro i
        simpa only [Nat.unpair_pair] using h (Nat.pair k i)
  · intro f
    constructor
    · intro h
      choose w hw using fun k => (hS k f).1 (h k)
      refine ⟨fun j => w j.unpair.1 j.unpair.2, fun k => ?_⟩
      simpa [H, Nat.unpair_pair] using hw k
    · rintro ⟨w, hw⟩ k
      exact (hS k f).2 ⟨fun i => w (Nat.pair k i), hw k⟩

lemma project_union {α : Type} {S : ℕ → (ℕ → α) → Prop} (hS : ∀ k, ProjCode (S k)) :
    ProjCode (fun f => ∃ k, S k f) := by
  classical
  choose C hC hS using hS
  choose P hP hC using hC
  let H (f : ℕ → α × ℕ) (i : ℕ) := ((f i).1, (f (i+1)).2)
  refine ⟨fun f => C (f 0).2 (H f), ?_, ?_⟩
  · refine ⟨fun j f => P (f 0).2 j (H f), ?_, fun f => hC _ _⟩
    intro j f
    obtain ⟨n, hn⟩ := local_reindex (hP (f 0).2 j) id (fun i => i+1) (fun x y => (x.1, y.2)) f
    refine ⟨n+1, fun g h => ?_⟩
    dsimp only
    rw [← h 0 (Nat.zero_lt_succ n)]
    exact hn g (fun i hi => h i (by omega))
  · intro f
    constructor
    · rintro ⟨k, hk⟩
      obtain ⟨w, hw⟩ := (hS k f).1 hk
      exact ⟨fun | 0 => k | i+1 => w i, hw⟩
    · rintro ⟨w, hw⟩
      exact ⟨w 0, (hS _ _).2 ⟨fun i => w (i+1), hw⟩⟩

lemma borel_project {R : Bits → Bits → Prop} (hR : IsBorel2 R) :
    ProjCode (fun f : ℕ → Bool × Bool => R (fun i => (f i).1) (fun i => (f i).2)) ∧
    ProjCode (fun f : ℕ → Bool × Bool => ¬ R (fun i => (f i).1) (fun i => (f i).2)) := by
  induction hR with
  | cylX n b =>
    exact ⟨project_local (fun f => ⟨n+1, fun g h => by dsimp only; rw [h n (by omega)]⟩),
      project_local (fun f => ⟨n+1, fun g h => by dsimp only; rw [h n (by omega)]⟩)⟩
  | cylY n b =>
    exact ⟨project_local (fun f => ⟨n+1, fun g h => by dsimp only; rw [h n (by omega)]⟩),
      project_local (fun f => ⟨n+1, fun g h => by dsimp only; rw [h n (by omega)]⟩)⟩
  | compl h ih =>
    refine ⟨ih.2, ?_⟩
    classical
    simpa only [not_not] using ih.1
  | iUnion h ih =>
    exact ⟨project_union (fun k => (ih k).1), by simpa only [not_exists] using project_inter (fun k => (ih k).2)⟩

lemma unary_project {S : Bits → Prop} (hS : ProjCode S) : IsAnalytic S := by
  obtain ⟨C,hC,hS⟩ := hS
  obtain ⟨T,hT,he⟩ := code_tree hC
  exact ⟨T,hT,fun f => (hS f).trans (exists_congr fun _ => he _)⟩

lemma borel_analytic (R : Bits → Bits → Prop) (hR : IsBorel2 R) : IsAnalytic2 R := by
  obtain ⟨C,hC,hR⟩ := (borel_project hR).1
  have hD : ClosedCode (fun f : ℕ → Bool × Bool × ℕ => C (fun i => (((f i).1,(f i).2.1),(f i).2.2))) := by
    obtain ⟨P,hP,h⟩ := hC
    exact ⟨fun j f => P j (fun i => (((f i).1,(f i).2.1),(f i).2.2)),
      fun j => local_reindex (hP j) id id (fun (x : Bool × Bool × ℕ) _ => ((x.1,x.2.1),x.2.2)), fun f => h _⟩
  obtain ⟨T,hT,h⟩ := code_tree hD
  exact ⟨T,hT,fun X Y => (hR (fun i => (X i, Y i))).trans (exists_congr fun w => h (fun i => (X i,Y i,w i)))⟩

structure SigmaOps (M : (Bits → Prop) → Prop) : Prop where
  top : M (fun _ => True)
  neg {P : Bits → Prop} : M P → M (fun x => ¬P x)
  union {P : ℕ → Bits → Prop} : (∀ k, M (P k)) → M (fun x => ∃ k, P k x)

lemma SigmaOps.congr {M : (Bits → Prop) → Prop} {P Q : Bits → Prop}
    (h : M P) (e : ∀ X, P X ↔ Q X) : M Q :=
  (show P = Q from funext fun X => propext (e X)) ▸ h

lemma SigmaOps.const {M : (Bits → Prop) → Prop} (hM : SigmaOps M) (p : Prop) : M (fun _ => p) := by
  classical
  by_cases h : p
  · simpa [h] using hM.top
  · simpa [h] using hM.neg hM.top

lemma SigmaOps.inter {M : (Bits → Prop) → Prop} (hM : SigmaOps M) {P : ℕ → Bits → Prop}
    (h : ∀ k, M (P k)) : M (fun X => ∀ k, P k X) := by
  classical
  simpa only [not_exists, not_not] using hM.neg (hM.union (fun k => hM.neg (h k)))

lemma SigmaOps.and {M : (Bits → Prop) → Prop} (hM : SigmaOps M) {P Q : Bits → Prop}
    (hP : M P) (hQ : M Q) : M (fun X => P X ∧ Q X) := by
  have h : M (fun X => ∀ k : ℕ, if k = 0 then P X else Q X) := hM.inter (fun k => by
    by_cases hk : k = 0
    · simpa [hk] using hP
    · simpa [hk] using hQ)
  apply SigmaOps.congr h
  intro X
  exact ⟨fun h => ⟨by simpa using h 0, by simpa using h 1⟩, fun ⟨a,b⟩ k => by split <;> assumption⟩

lemma SigmaOps.exists_enc {M : (Bits → Prop) → Prop} (hM : SigmaOps M) {α : Type} [Encodable α]
    {P : α → Bits → Prop} (h : ∀ a, M (P a)) : M (fun X => ∃ a, P a X) := by
  let F (k : ℕ) : Bits → Prop := match Encodable.decode (α := α) k with
    | none => fun _ => False
    | some a => P a
  have hm : M (fun X => ∃ k, F k X) := hM.union (fun k => by
    cases hd : Encodable.decode (α := α) k with
    | none => simpa [F,hd] using hM.const False
    | some a => simpa [F,hd] using h a)
  apply SigmaOps.congr hm
  intro X
  constructor
  · rintro ⟨k,hk⟩
    cases hd : Encodable.decode (α := α) k with
    | none => simp [F,hd] at hk
    | some a => exact ⟨a, by simpa [F,hd] using hk⟩
  · rintro ⟨a,ha⟩
    exact ⟨Encodable.encode a, by simpa [F, Encodable.encodek] using ha⟩

lemma sigma_pull {M : (Bits → Prop) → Prop} (hM : SigmaOps M) (Z : Bits → Bits)
    (hZ : ∀ n b, M (fun X => Z X n = b)) {B : Bits → Prop} (hB : IsBorel B) : M (fun X => B (Z X)) := by
  induction hB with
  | cyl n b => exact hZ n b
  | compl h ih => exact hM.neg ih
  | iUnion h ih => exact hM.union ih

lemma borel_sigma : SigmaOps IsBorel := by
  refine ⟨?_, fun h => .compl h, fun h => .iUnion h⟩
  have h : IsBorel (fun X => ∃ k : ℕ, X 0 = toBit k) := .iUnion (fun k => .cyl _ _)
  exact SigmaOps.congr h (fun X => ⟨fun _ => trivial, fun _ => ⟨_, (bit_round (X 0)).symm⟩⟩)

lemma analytic_sigma : SigmaOps IsSigma11Measurable :=
  ⟨.analytic (unary_project (project_local (fun _ => ⟨0, fun _ _ => Iff.rfl⟩))),
    fun h => .compl h, fun h => .iUnion h⟩

-- Choose the first next symbol admitting an extension.
noncomputable def pickIdx {α : Type} (E : List α → Prop) (d : ℕ → α) (s : List α) : ℕ := by
  classical
  exact if h : ∃ k, E (s ++ [d k]) then Nat.find h else 0

noncomputable def pickPref {α : Type} (E : List α → Prop) (d : ℕ → α) : ℕ → List α
  | 0 => []
  | n+1 => pickPref E d n ++ [d (pickIdx E d (pickPref E d n))]

lemma pick_prefix {α : Type} (E : List α → Prop) (d : ℕ → α) (n : ℕ) :
    prefixOf (fun i => d (pickIdx E d (pickPref E d i))) n = pickPref E d n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [prefixOf, pickPref, ih]

lemma select_stream {α : Type} [Encodable α] {M : (Bits → Prop) → Prop} (hM : SigmaOps M)
    (E : Bits → List α → Prop) (d : ℕ → α) (hmeas : ∀ s, M (fun X => E X s))
    (h0 : ∀ X, E X []) (hs : ∀ X s, E X s → ∃ k, E X (s ++ [d k])) :
    ∃ Z : Bits → ℕ → α, (∀ X n, E X (prefixOf (Z X) n)) ∧ ∀ n a, M (fun X => Z X n = a) := by
  classical
  let Z (X : Bits) (i : ℕ) := d (pickIdx (E X) d (pickPref (E X) d i))
  have hp (X n) : prefixOf (Z X) n = pickPref (E X) d n := pick_prefix _ _ _
  have hg (X) (n) : E X (pickPref (E X) d n) := by
    induction n with
    | zero => exact h0 X
    | succ n ih =>
      have he := hs X _ ih
      simpa only [pickPref, pickIdx, dif_pos he] using Nat.find_spec he
  refine ⟨Z, fun X n => hp X n ▸ hg X n, ?_⟩
  let L (s : List α) (k : ℕ) (X : Bits) := E X (s ++ [d k]) ∧ ∀ j, j < k → ¬ E X (s ++ [d j])
  have ml (s k) : M (L s k) := by
    apply hM.and (hmeas _)
    apply hM.inter
    intro j
    by_cases hj : j < k
    · simpa only [hj, true_implies] using hM.neg (hmeas (s ++ [d j]))
    · simpa only [hj, false_implies] using hM.top
  have lk (X n s k) (h : pickPref (E X) d n = s) : L s k X ↔ pickIdx (E X) d s = k := by
    have he := hs X s (h ▸ hg X n)
    rw [pickIdx, dif_pos he]
    constructor
    · rintro ⟨h₁,h₂⟩
      have hh := Nat.find_min' he h₁
      by_contra hne
      exact h₂ _ (by omega) (Nat.find_spec he)
    · rintro rfl
      exact ⟨Nat.find_spec he, fun j hj => Nat.find_min he hj⟩
  have step (n : ℕ) (t : List α) (a : α) (hm : M (fun X => pickPref (E X) d n = t)) :
      M (fun X => pickPref (E X) d n = t ∧ Z X n = a) := by
    have hc : M (fun X => ∃ k, (pickPref (E X) d n = t ∧ L t k X) ∧ d k = a) :=
      hM.union (fun k => hM.and (hM.and hm (ml t k)) (hM.const _))
    apply SigmaOps.congr hc
    intro X
    constructor
    · rintro ⟨k,⟨h₁,h₂⟩,h₃⟩
      have h₄ := (lk X n t k h₁).1 h₂
      exact ⟨h₁, by simp [Z,h₁,h₄,h₃]⟩
    · rintro ⟨h₁,h₂⟩
      refine ⟨pickIdx (E X) d t, ⟨h₁,(lk X n t _ h₁).2 rfl⟩, ?_⟩
      simpa only [Z,h₁] using h₂
  have measP : ∀ n s, M (fun X => pickPref (E X) d n = s) := by
    intro n
    induction n with
    | zero => intro s; exact hM.const ([] = s)
    | succ n ih =>
      intro s
      induction s using List.reverseRecOn with
      | nil =>
        apply SigmaOps.congr (hM.const False)
        intro X
        simp [pickPref]
      | append_singleton t a _ =>
        by_cases ht : t.length = n
        · apply SigmaOps.congr (step n t a (ih t))
          intro X
          change (_ = t ∧ Z X n = a) ↔ pickPref (E X) d n ++ [Z X n] = t ++ [a]
          constructor
          · rintro ⟨h₁,h₂⟩; rw [h₁,h₂]
          · intro h
            have hh := List.append_inj h (by rw [← hp]; simp [ht])
            exact ⟨hh.1, by simpa using hh.2⟩
        · apply SigmaOps.congr (hM.const False)
          intro X
          rw [← hp]
          refine ⟨False.elim, fun h => ht ?_⟩
          have hh := congrArg List.length h
          simp at hh
          omega
  intro n a
  apply SigmaOps.congr (hM.exists_enc (fun t : List α => step n t a (measP n t)))
  intro X
  exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨_, rfl, h⟩⟩

def Extends {α β : Type} (G : Bool → α → β) (T : List β → Prop) (X : Bits) (s : List α) : Prop :=
  ∃ w : ℕ → α, prefixOf w s.length = s ∧ ∀ n, T (prefixOf (fun i => G (X i) (w i)) n)

lemma ext_step {α β : Type} (G : Bool → α → β) (T : List β → Prop) (d : ℕ → α)
    (hd : Function.Surjective d) {X : Bits} {s : List α} (h : Extends G T X s) :
    ∃ k, Extends G T X (s ++ [d k]) := by
  obtain ⟨w, hw, ht⟩ := h
  obtain ⟨k,hk⟩ := hd (w s.length)
  exact ⟨k, w, by simp [prefixOf,hw,hk], ht⟩

lemma ext_sound {α β : Type} (G : Bool → α → β) (T : List β → Prop) (X : Bits) (w : ℕ → α)
    (h : ∀ n, Extends G T X (prefixOf w n)) (n : ℕ) : T (prefixOf (fun i => G (X i) (w i)) n) := by
  obtain ⟨v,hv,ht⟩ := h n
  have he : prefixOf v n = prefixOf w n := by simpa using hv
  have hh := (pref_eq v w n).1 he
  have he' := (pref_eq (fun i => G (X i) (v i)) (fun i => G (X i) (w i)) n).2
    (fun i hi => congrArg (G (X i)) (hh i hi))
  rw [← he']
  exact ht n

lemma ext_analytic {β : Type} (G : Bool → ℕ → β) (T : List β → Prop) (s : List ℕ) :
    IsAnalytic (fun X => Extends G T X s) := by
  apply unary_project
  let P (n : ℕ) (f : ℕ → Bool × ℕ) :=
    prefixOf (fun i => (f i).2) s.length = s ∧ T (prefixOf (fun i => G (f i).1 (f i).2) n)
  refine ⟨fun f => ∀ n, P n f, ⟨P, ?_, fun _ => Iff.rfl⟩, ?_⟩
  · intro n f
    refine ⟨max s.length n, fun g h => ?_⟩
    have h₁ := (pref_eq (fun i => (f i).2) (fun i => (g i).2) s.length).2
      (fun i hi => congrArg Prod.snd (h i (by omega)))
    have h₂ := (pref_eq (fun i => G (f i).1 (f i).2) (fun i => G (g i).1 (g i).2) n).2
      (fun i hi => congrArg (fun p : Bool × ℕ => G p.1 p.2) (h i (by omega)))
    simp only [P,h₁,h₂]
  · intro X
    constructor
    · rintro ⟨w,h₁,h₂⟩
      exact ⟨w,fun n => ⟨h₁,h₂ n⟩⟩
    · rintro ⟨w,h⟩
      exact ⟨w,(h 0).1,fun n => (h n).2⟩

def triple (b : Bool) (k : ℕ) : Bool × Bool × ℕ := (b,toBit k.unpair.1,k.unpair.2)

lemma analytic_selection (R : Bits → Bits → Prop) (hR : IsAnalytic2 R)
    (hTotal : ∀ X, ∃ Y, R X Y) : ∃ Z : Bits → Bits, (∀ X, R X (Z X)) ∧
    ∀ B : Bits → Prop, IsBorel B → IsSigma11Measurable (fun X => B (Z X)) := by
  obtain ⟨T,_,hT⟩ := hR
  have h0 (X : Bits) : Extends triple T X [] := by
    obtain ⟨Y,hY⟩ := hTotal X
    obtain ⟨w,hw⟩ := (hT X Y).1 hY
    refine ⟨fun i => Nat.pair (if Y i then 1 else 0) (w i), rfl, ?_⟩
    simpa only [triple, Nat.unpair_pair, bit_round] using hw
  obtain ⟨W,hW,hm⟩ := select_stream analytic_sigma (Extends triple T) id
    (fun s => .analytic (ext_analytic triple T s)) h0
    (fun X s => ext_step triple T id (fun n => ⟨n,rfl⟩))
  let Z (X : Bits) (n : ℕ) := toBit (W X n).unpair.1
  refine ⟨Z, ?_, fun B hB => sigma_pull analytic_sigma Z ?_ hB⟩
  · intro X
    exact (hT X (Z X)).2 ⟨fun i => (W X i).unpair.2, ext_sound triple T X _ (hW X)⟩
  · intro n b
    have he := analytic_sigma.union (fun k : ℕ => analytic_sigma.and (hm n k)
      (analytic_sigma.const (toBit k.unpair.1 = b)))
    apply SigmaOps.congr he
    intro X
    change (∃ k, W X n = k ∧ toBit k.unpair.1 = b) ↔ toBit (W X n).unpair.1 = b
    exact ⟨fun ⟨_,hk,hb⟩ => by rw [hk]; exact hb, fun h => ⟨_,rfl,h⟩⟩

lemma borel_pref (n : ℕ) (s : List Bool) : IsBorel (fun X => prefixOf X n = s) := by
  classical
  by_cases h : ∃ f : Bits, prefixOf f n = s
  · obtain ⟨f,hf⟩ := h
    have hm : IsBorel (fun X => ∀ i : ℕ, if i < n then X i = f i else True) :=
      borel_sigma.inter (fun i => by
        by_cases hi : i < n
        · simpa [hi] using (IsBorel.cyl i (f i))
        · simpa [hi] using borel_sigma.top)
    apply SigmaOps.congr hm
    intro X
    rw [← hf, pref_eq]
    exact ⟨fun h i hi => by simpa [hi] using h i,
      fun h i => by by_cases hi : i < n <;> simp [hi, show i < n → X i = f i from h i]⟩
  · exact SigmaOps.congr (borel_sigma.const False) (fun X => ⟨False.elim, fun he => h ⟨X,he⟩⟩)

lemma borel_finite (n : ℕ) {P : Bits → Prop}
    (h : ∀ f g, Agree n f g → (P f ↔ P g)) : IsBorel P := by
  have hm := borel_sigma.exists_enc (fun s : List Bool => borel_sigma.and (borel_pref n s)
    (borel_sigma.const (∃ f : Bits, prefixOf f n = s ∧ P f)))
  refine SigmaOps.congr hm (fun X => ⟨?_, ?_⟩)
  · rintro ⟨s,hX,f,hf,hP⟩
    exact (h f X ((pref_eq f X n).1 (hf.trans hX.symm))).1 hP
  · intro hX
    exact ⟨_,rfl,X,rfl,hX⟩

lemma finite_closed (n : ℕ) {P : Bits → Prop}
    (h : ∀ f g, Agree n f g → (P f ↔ P g)) : IsClosed {f | P f} := by
  let Q : Set (Fin n → Bool) := {s | ∃ f : Bits, (∀ i : Fin n, f i = s i) ∧ P f}
  have hC : IsClosed Q := isClosed_discrete _
  have hcont : Continuous (fun f : Bits => fun i : Fin n => f i) := continuous_pi (fun i => continuous_apply _)
  have he : {f | P f} = (fun f : Bits => fun i : Fin n => f i) ⁻¹' Q := by
    ext f
    change P f ↔ ∃ g : Bits, (∀ i : Fin n, g i = f i) ∧ P g
    exact ⟨fun hf => ⟨f, fun _ => rfl, hf⟩, fun ⟨g, hg, hp⟩ => (h g f (fun i hi => hg ⟨i,hi⟩)).1 hp⟩
  rw [he]
  exact hC.preimage hcont

lemma ext_borel (T : List (Bool × Bool) → Prop) (hT : IsTree T) (s : List Bool) :
    IsBorel (fun X => Extends Prod.mk T X s) := by
  let F (X : Bits) (n : ℕ) : Set Bits := {w | prefixOf w s.length = s ∧ T (prefixOf (fun i => (X i, w i)) n)}
  have hFin (n : ℕ) : IsBorel (fun X => (F X n).Nonempty) := by
    apply borel_finite n
    intro f g h
    have eq (w : Bits) := (pref_eq (fun i => (f i,w i)) (fun i => (g i,w i)) n).2
      (fun i hi => congrArg (fun b => (b,w i)) (h i hi))
    change (∃ w, prefixOf w s.length = s ∧ T (prefixOf (fun i => (f i,w i)) n)) ↔
      (∃ w, prefixOf w s.length = s ∧ T (prefixOf (fun i => (g i,w i)) n))
    exact exists_congr (fun w => by rw [eq w])
  apply SigmaOps.congr (borel_sigma.inter hFin)
  intro X
  constructor
  · intro hn
    have hc (n : ℕ) : IsClosed (F X n) := by
      apply finite_closed (max n s.length)
      intro f g h
      have e₁ := (pref_eq f g s.length).2 (fun i hi => h i (by omega))
      have e₂ := (pref_eq (fun i => (X i,f i)) (fun i => (X i,g i)) n).2
        (fun i hi => congrArg (Prod.mk (X i)) (h i (by omega)))
      change (prefixOf f s.length = s ∧ T (prefixOf (fun i => (X i, f i)) n)) ↔
        (prefixOf g s.length = s ∧ T (prefixOf (fun i => (X i, g i)) n))
      rw [e₁,e₂]
    have hsub (n : ℕ) : F X (n+1) ⊆ F X n := fun w hw => ⟨hw.1, tree_down hT (by omega) hw.2⟩
    obtain ⟨w,hw⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (F X) hsub hn (hc 0).isCompact hc
    have hh := Set.mem_iInter.mp hw
    exact ⟨w,(hh 0).1,fun n => (hh n).2⟩
  · rintro ⟨w,h₁,h₂⟩ n
    exact ⟨w,h₁,h₂ n⟩

lemma closed_selection (T : List (Bool × Bool) → Prop) (hT : IsTree T)
    (hTotal : ∀ X : Bits, ∃ Y : Bits, ∀ n, T (prefixOf (fun i => (X i, Y i)) n)) :
    ∃ Z : Bits → Bits, (∀ X n, T (prefixOf (fun i => (X i, Z X i)) n)) ∧
      ∀ B : Bits → Prop, IsBorel B → IsBorel (fun X => B (Z X)) := by
  have h0 (X : Bits) : Extends Prod.mk T X [] := by
    obtain ⟨w,hw⟩ := hTotal X
    exact ⟨w,rfl,hw⟩
  obtain ⟨Z,hZ,hm⟩ := select_stream borel_sigma (Extends Prod.mk T) toBit (ext_borel T hT) h0
    (fun X s => ext_step Prod.mk T toBit (fun b => ⟨_,bit_round b⟩))
  exact ⟨Z, fun X => ext_sound Prod.mk T X _ (hZ X), fun _ hB => sigma_pull borel_sigma Z hm hB⟩

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_475517.main := by
  exact ⟨borel_formula, borel_analytic, analytic_selection,
    fun φ env => analytic_selection _ (borel_analytic _ (borel_formula φ env)), closed_selection⟩