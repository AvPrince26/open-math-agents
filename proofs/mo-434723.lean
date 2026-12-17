import OMAStatements.S_mo_434723
import Mathlib.Order.Zorn

-- Problem: A modal logic with two diamonds, one is interpreted as the complement of the relation corresponding to the other one
-- Upstream: formal-conjectures statements/mo-434723.lean:0 (declaration OMA.S_mo_434723.main)

open OMA.S_mo_434723
namespace OMA.ModalComplement

abbrev add (Γ : Set Form) (a : Form) : Set Form := fun x => Γ x ∨ x = a

lemma ident (a : Form) : Provable (a.imp a) := by
  exact .mp (.mp (.axS a (a.imp a) a) (.axK a (a.imp a))) (.axK a a)

lemma deduction {Γ : Set Form} {a b : Form} (d : Derives (add Γ a) b) :
    Derives Γ (a.imp b) := by
  induction d with
  | @hyp b p =>
    rcases p with p | rfl
    · exact .mp (.thm (.axK b a)) (.hyp p)
    · exact .thm (ident _)
  | @thm b p => exact .mp (.thm (.axK b a)) (.thm p)
  | @mp b c _ _ i j => exact .mp (.mp (.thm (.axS a b c)) i) j

lemma noHyps {a : Form} (h : Derives (fun _ => False) a) : Provable a := by
  induction h with
  | hyp p => exact p.elim
  | thm p => exact p
  | mp _ _ i j => exact .mp i j

lemma boom (a : Form) : Provable (Form.bot.imp a) := by
  apply noHyps
  apply deduction
  exact .mp (.thm (.axDNE a)) (.mp (.thm (.axK .bot (neg a))) (.hyp (Or.inr rfl)))

lemma dbl (a : Form) : Provable (a.imp (neg (neg a))) := by
  apply noHyps
  apply deduction
  apply deduction (a := neg a) (b := Form.bot)
  exact .mp (.hyp (Or.inr rfl)) (.hyp (Or.inl (Or.inr rfl)))

lemma inclOr (a b : Form) : Provable (a.imp (OMA.S_mo_434723.or a b)) := by
  apply noHyps
  apply deduction
  change Derives _ ((neg a).imp b)
  apply deduction
  exact .mp (.thm (boom b)) (.mp (.hyp (Or.inr rfl)) (.hyp (Or.inl (Or.inr rfl))))

lemma negCons {Γ : Set Form} {a : Form} (h : ¬ Derives Γ a) :
    ¬ Derives (add Γ (neg a)) .bot := by
  intro d
  exact h (.mp (.thm (.axDNE a)) (deduction d))

structure Closed (Γ : Set Form) : Prop where
  th {a} : Provable a → Γ a
  mp {a b} : Γ (a.imp b) → Γ a → Γ b
  ok : ¬ Γ .bot

structure World where
  s : Set Form
  cl : Closed s
  complete : ∀ a, ¬ s a → s (neg a)

lemma closeDerives {Γ : Set Form} (h : ¬ Derives Γ .bot) :
    Closed (fun a => Derives Γ a) := ⟨Derives.thm, Derives.mp, h⟩

lemma extension {Γ : Set Form} (h : ¬ Derives Γ .bot) : ∃ w : World, Γ ⊆ w.s := by
  let S : Set (Set Form) := {X | Closed X}
  have hc : ∀ c ⊆ S, IsChain (fun X Y : Set Form => X ⊆ Y) c → c.Nonempty →
      ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hsub chain hne
    let U : Set Form := fun a => ∃ X ∈ c, X a
    refine ⟨U, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro a ha
        obtain ⟨X,hX⟩ := hne
        exact ⟨X,hX,(hsub hX).th ha⟩
      · intro a b hab ha
        obtain ⟨X,hX,himp⟩ := hab
        obtain ⟨Y,hY,ha⟩ := ha
        rcases chain.total hX hY with hXY | hYX
        · exact ⟨Y,hY,(hsub hY).mp (hXY himp) ha⟩
        · exact ⟨X,hX,(hsub hX).mp himp (hYX ha)⟩
      · rintro ⟨X,hX,hbot⟩
        exact (hsub hX).ok hbot
    · intro X hX a ha
      exact ⟨X,hX,ha⟩
  obtain ⟨X,hX,hmax⟩ := zorn_subset_nonempty S hc (fun a => Derives Γ a) (closeDerives h)
  refine ⟨⟨X,hmax.1,?_⟩, fun a ha => hX (.hyp ha)⟩
  intro a ha
  by_contra hn
  have hcon : ¬ Derives (add X a) .bot := by
    intro d
    have hhold : ∀ {b}, Derives X b → X b := by
      intro b db
      induction db with
      | hyp hb => exact hb
      | thm hb => exact hmax.1.th hb
      | mp _ _ i j => exact hmax.1.mp i j
    exact hn (hhold (deduction d))
  have hs : X ⊆ (fun b => Derives (add X a) b) := fun b hb => .hyp (Or.inl hb)
  exact ha (hmax.2 (closeDerives hcon) hs (Derives.hyp (Or.inr rfl)))

lemma negMem (x : World) (a : Form) : x.s (neg a) ↔ ¬ x.s a :=
  ⟨fun hn ha => x.cl.ok (x.cl.mp hn ha), x.complete a⟩

lemma impMem (x : World) (a b : Form) : x.s (a.imp b) ↔ (x.s a → x.s b) := by
  constructor
  · exact x.cl.mp
  · intro h
    by_cases ha : x.s a
    · exact x.cl.mp (x.cl.th (.axK b a)) (h ha)
    · have hn := x.complete a ha
      exact x.cl.mp (x.cl.mp (x.cl.th (.axS a .bot b)) (x.cl.th (.mp (.axK (Form.bot.imp b) a) (boom b)))) hn

lemma univMem (x : World) (a : Form) : x.s (univ a) ↔ x.s a.box ∧ x.s a.cbox := by
  unfold univ OMA.S_mo_434723.and
  rw [negMem, impMem, negMem]
  tauto

abbrev modal (k : Bool) (a : Form) : Form := if k then a.cbox else a.box

lemma modalK (k : Bool) (a b : Form) : Provable ((modal k (a.imp b)).imp ((modal k a).imp (modal k b))) := by
  cases k
  · exact .axKBox a b
  · exact .axKCBox a b

lemma modalNec (k : Bool) {a : Form} (h : Provable a) : Provable (modal k a) := by
  cases k
  · exact .necBox h
  · exact .necCBox h

lemma modalMono (x : World) (k : Bool) {a b : Form} (h : Provable (a.imp b))
    (ha : x.s (modal k a)) : x.s (modal k b) :=
  x.cl.mp (x.cl.mp (x.cl.th (modalK k a b)) (x.cl.th (modalNec k h))) ha

def CR (k : Bool) (x y : World) : Prop := ∀ a, x.s (modal k a) → y.s a

def UR (x y : World) : Prop := ∀ a, x.s (univ a) → y.s a

lemma urRefl (x : World) : UR x x := fun a h => x.cl.mp (x.cl.th (.axUnivT a)) h

lemma urTrans {x y z : World} (h : UR x y) (j : UR y z) : UR x z :=
  fun a ha => j a (h (univ a) (x.cl.mp (x.cl.th (.axUniv4 a)) ha))

lemma urSymm {x y : World} (h : UR x y) : UR y x := by
  intro a ha
  by_contra hn
  have hneg := x.complete a hn
  have hbad := h (neg (univ (neg (neg a)))) (x.cl.mp (x.cl.th (.axUnivB (neg a))) hneg)
  apply (negMem y _).1 hbad
  have p := (univMem y a).1 ha
  exact (univMem y _).2 ⟨modalMono y false (dbl a) p.1, modalMono y true (dbl a) p.2⟩

lemma crUr {k : Bool} {x y : World} (h : CR k x y) : UR x y := by
  intro a ha
  have p := (univMem x a).1 ha
  cases k
  · exact h a p.1
  · exact h a p.2

lemma urUnion {x y : World} (h : UR x y) : CR false x y ∨ CR true x y := by
  classical
  by_contra hh
  simp only [CR, not_or, not_forall, Classical.not_imp] at hh
  obtain ⟨⟨a, ha, hna⟩, ⟨b, hb, hnb⟩⟩ := hh
  have hb' : Provable (b.imp (OMA.S_mo_434723.or a b)) := .axK b (neg a)
  have hu := (univMem x (OMA.S_mo_434723.or a b)).2
    ⟨modalMono x false (inclOr a b) ha, modalMono x true hb' hb⟩
  exact hnb (y.cl.mp (h _ hu) (y.complete a hna))

lemma witness (k : Bool) (x : World) (a : Form) (h : ¬ x.s (modal k a)) :
    ∃ y, CR k x y ∧ ¬ y.s a := by
  let Γ : Set Form := fun b => x.s (modal k b)
  have lift {b : Form} (hb : Derives Γ b) : x.s (modal k b) := by
    induction hb with
    | hyp p => exact p
    | thm p => exact x.cl.th (modalNec k p)
    | mp _ _ i j => exact x.cl.mp (x.cl.mp (x.cl.th (modalK k _ _)) i) j
  obtain ⟨y, hy⟩ := extension (negCons (fun d => h (lift d)))
  exact ⟨y, fun b hb => hy (Or.inl hb), (negMem y a).1 (hy (Or.inr rfl))⟩

-- Take two copies of the universal equivalence class. Common edges are split
-- between matching and opposite copy indices, so both kinds of witness lift.
abbrev Cluster (root : World) := {x : World // UR root x}

abbrev Doubled (root : World) := Cluster root × Bool

def model (root : World) : KripkeModel where
  W := Doubled root
  R x y := CR false x.1.val y.1.val ∧ (¬ CR true x.1.val y.1.val ∨ x.2 = y.2)
  V x n := x.1.val.s (.var n)

def edge (root : World) (k : Bool) (x y : Doubled root) : Prop :=
  if k then ¬ (model root).R x y else (model root).R x y

lemma edgeCR (root : World) (k : Bool) (x y : Doubled root)
    (h : edge root k x y) : CR k x.1.val y.1.val := by
  cases k
  · exact h.1
  · change ¬ (model root).R x y at h
    rcases urUnion (urTrans (urSymm x.1.property) y.1.property) with hf | ht
    · by_contra hn
      exact h ⟨hf, Or.inl hn⟩
    · exact ht

lemma pickEdge (root : World) (k : Bool) (x : Doubled root) (y : Cluster root)
    (h : CR k x.1.val y.val) : ∃ j : Bool, edge root k x (y,j) := by
  cases k
  · exact ⟨x.2, h, Or.inr rfl⟩
  · refine ⟨!x.2, ?_⟩
    change ¬ (CR false x.1.val y.val ∧ (¬ CR true x.1.val y.val ∨ x.2 = !x.2))
    rintro ⟨_, hn | he⟩
    · exact hn h
    · cases x.2 <;> simp at he

lemma modelBox (root : World) (k : Bool) (x : Doubled root) (a : Form) :
    x.1.val.s (modal k a) ↔ ∀ y, edge root k x y → y.1.val.s a := by
  constructor
  · intro h y hy
    exact edgeCR root k x y hy a h
  · intro h
    by_contra hn
    obtain ⟨y, hy, ha⟩ := witness k x.1.val a hn
    let z : Cluster root := ⟨y, urTrans x.1.property (crUr hy)⟩
    obtain ⟨j, hj⟩ := pickEdge root k x z hy
    exact ha (h (z,j) hj)

lemma truth (root : World) (x : Doubled root) (a : Form) :
    eval (model root) x a ↔ x.1.val.s a := by
  induction a generalizing x with
  | var n => rfl
  | bot => exact ⟨False.elim, x.1.val.cl.ok⟩
  | imp a b ia ib => simp only [eval, impMem, ia, ib]
  | box a ih =>
    change (∀ y : Doubled root, edge root false x y → eval (model root) y a) ↔
      x.1.val.s (modal false a)
    simp only [ih]
    exact (modelBox root false x a).symm
  | cbox a ih =>
    change (∀ y : Doubled root, edge root true x y → eval (model root) y a) ↔
      x.1.val.s (modal true a)
    simp only [ih]
    exact (modelBox root true x a).symm

lemma completeDer (Γ : Set Form) (a : Form) (h : SemConseq Γ a) : Derives Γ a := by
  by_contra hn
  obtain ⟨w, hw⟩ := extension (negCons hn)
  let x : Doubled w := (⟨w,urRefl w⟩,false)
  have p : eval (model w) x a := h (model w) x (fun b hb => (truth w x b).2 (hw (Or.inl hb)))
  exact (negMem w a).1 (hw (Or.inr rfl)) ((truth w x a).1 p)

lemma evalDia (M : KripkeModel) (w : M.W) (a : Form) :
    eval M w (dia a) ↔ ∃ v, M.R w v ∧ eval M v a := by
  classical
  simp [dia, neg, eval, not_forall, Classical.not_imp]

lemma evalCdia (M : KripkeModel) (w : M.W) (a : Form) :
    eval M w (cdia a) ↔ ∃ v, ¬ M.R w v ∧ eval M v a := by
  classical
  simp [cdia, neg, eval, not_forall, Classical.not_imp]

lemma evalUniv (M : KripkeModel) (w : M.W) (a : Form) :
    eval M w (univ a) ↔ ∀ v, eval M v a := by
  classical
  have h : ((∀ v, M.R w v → eval M v a) ∧ (∀ v, ¬ M.R w v → eval M v a)) ↔
      ∀ v, eval M v a := by
    exact ⟨fun ⟨p,q⟩ v => by_cases (fun hv => p v hv) (fun hv => q v hv),
      fun p => ⟨fun v _ => p v, fun v _ => p v⟩⟩
  change (¬ ((∀ v, M.R w v → eval M v a) → ¬ (∀ v, ¬ M.R w v → eval M v a))) ↔ _
  rw [Classical.not_imp, not_not, h]

lemma evalExis (M : KripkeModel) (w : M.W) (a : Form) :
    eval M w (exis a) ↔ ∃ v, eval M v a := by
  classical
  change (¬ eval M w (dia a) → eval M w (cdia a)) ↔ _
  rw [evalDia, evalCdia]
  constructor
  · intro h
    by_cases hp : ∃ v, M.R w v ∧ eval M v a
    · obtain ⟨v,_,hv⟩ := hp
      exact ⟨v,hv⟩
    · obtain ⟨v,_,hv⟩ := h hp
      exact ⟨v,hv⟩
  · rintro ⟨v,hv⟩ hp
    exact ⟨v,fun hr => hp ⟨v,hr,hv⟩,hv⟩

lemma soundProv {a : Form} (h : Provable a) : Valid a := by
  classical
  induction h with
  | axK a b => exact fun M w ha _ => ha
  | axS a b c => exact fun M w habc hab ha => habc ha (hab ha)
  | axDNE a => exact fun M w h => Classical.byContradiction h
  | axKBox a b => exact fun M w hab ha v hv => hab v hv (ha v hv)
  | axKCBox a b => exact fun M w hab ha v hv => hab v hv (ha v hv)
  | axUnivT a => exact fun M w ha => (evalUniv M w a).1 ha w
  | axUniv4 a =>
    intro M w
    change eval M w (univ a) → eval M w (univ (univ a))
    intro ha
    exact (evalUniv M w _).2 (fun v => (evalUniv M v a).2 ((evalUniv M w a).1 ha))
  | axUnivB a =>
    intro M w
    change eval M w a → eval M w (univ (neg (univ (neg a))))
    intro ha
    apply (evalUniv M w _).2
    intro v
    change eval M v (univ (neg a)) → False
    exact fun hv => ((evalUniv M v (neg a)).1 hv w) ha
  | mp _ _ i j => exact fun M w => i M w (j M w)
  | necBox _ i => exact fun M w v _ => i M v
  | necCBox _ i => exact fun M w v _ => i M v

lemma soundDer {Γ : Set Form} {a : Form} (h : Derives Γ a) : SemConseq Γ a := by
  induction h with
  | hyp ha => exact fun M w hg => hg _ ha
  | thm ha => exact fun M w _ => soundProv ha M w
  | mp _ _ i j => exact fun M w hg => i M w hg (j M w hg)

end OMA.ModalComplement

open OMA.ModalComplement

theorem OMA.solution : type_of% @OMA.S_mo_434723.main := by
  refine ⟨fun M w a => ⟨evalDia M w a, evalCdia M w a⟩,
    fun M w a => ⟨evalUniv M w a, evalExis M w a⟩,
    fun Γ a => ⟨soundDer, completeDer Γ a⟩, fun a => ⟨soundProv, ?_⟩⟩
  intro h
  exact noHyps (completeDer (fun _ => False) a (fun M w _ => h M w))