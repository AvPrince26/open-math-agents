import OMAStatements.S_mo_419983
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Sum

open FirstOrder FirstOrder.Language OMA.S_mo_419983
namespace TreeCounter
universe u v w
abbrev B := ℕ → Bool
abbrev X := ℕ ⊕ B

def E (n : ℕ) (a b : B) : Prop := ∀ k < n, a k = b k
def D (n : ℕ) (a b : B) : Prop := E n a b ∧ a n ≠ b n
lemma E_succ {n : ℕ} {a b : B} : E (n+1) a b ↔ E n a b ∧ a n = b n := by
  unfold E
  constructor
  · intro h
    exact ⟨fun k hk => h k (by omega), h n (by omega)⟩
  · rintro ⟨h, hk⟩ k hkn
    by_cases he : k = n
    · simpa [he] using hk
    exact h k (by omega)
lemma exists_D {a b : B} (h : a ≠ b) : ∃ n, D n a b := by
  classical
  have he : ∃ n, a n ≠ b n := by
    by_contra! hn
    exact h (funext hn)
  exact ⟨Nat.find he, fun k hk => by
    by_contra hh
    exact (Nat.find_min he hk) hh, Nat.find_spec he⟩
lemma E_of_D {a b : B} {n m : ℕ} (h : D n a b) : E m a b ↔ m ≤ n := by
  constructor
  · intro he
    by_contra! hlt
    exact h.2 (he _ hlt)
  · exact fun hm k hk => h.1 k (lt_of_lt_of_le hk hm)
noncomputable def flip {ι : Type w} (a b : ι → B) (x : B) (n : ℕ) : Bool :=
  open Classical in if ∃ i, E n x (a i) ∧ a i n ≠ b i n then true else false
noncomputable def move {ι : Type w} (a b : ι → B) (x : B) : B :=
  fun n => (x n).xor (flip a b x n)
lemma flip_congr {ι : Type w} (a b : ι → B) {x y : B} {n : ℕ} (h : E n x y) :
    flip a b x n = flip a b y n := by
  have h' (i : ι) : E n x (a i) ↔ E n y (a i) := by
    unfold E
    exact ⟨fun H k hk => (h k hk).symm.trans (H k hk), fun H k hk => (h k hk).trans (H k hk)⟩
  simp [flip, h']
lemma xor_eq_iff (a b c : Bool) : a.xor c = b.xor c ↔ a = b := by
  cases a <;> cases b <;> cases c <;> decide
lemma move_E {ι : Type w} (a b : ι → B) (x y : B) (n : ℕ) :
    E n (move a b x) (move a b y) ↔ E n x y := by
  induction n with
  | zero => simp [E]
  | succ n ih =>
    rw [E_succ, E_succ, ih]
    exact and_congr_right fun h => by simp only [move, flip_congr a b h, xor_eq_iff]
lemma move_D {ι : Type w} (a b : ι → B) (x y : B) (n : ℕ) :
    D n (move a b x) (move a b y) ↔ D n x y := by
  unfold D
  rw [move_E]
  exact and_congr_right fun h => by
    simp only [move, flip_congr a b h, Ne, xor_eq_iff]
lemma move_tuple {ι : Type w} (a b : ι → B)
    (h : ∀ i j n, E n (a i) (a j) ↔ E n (b i) (b j)) (i : ι) :
    move a b (a i) = b i := by
  classical
  funext n
  have hf : (∃ j, E n (a i) (a j) ∧ a j n ≠ b j n) ↔ a i n ≠ b i n := by
    constructor
    · rintro ⟨j, hj, hn⟩
      have hB := (h i j n).mp hj
      have hh : a i n = a j n ↔ b i n = b j n := by
        simpa [E_succ, hj, hB] using h i j (n+1)
      revert hh hn
      cases a i n <;> cases a j n <;> cases b i n <;> cases b j n <;> decide
    · exact fun hi => ⟨i, fun _ _ => rfl, hi⟩
  simp only [move, flip, hf]
  cases a i n <;> cases b i n <;> decide
lemma move_inv {ι : Type w} (a b : ι → B)
    (h : ∀ i j n, E n (a i) (a j) ↔ E n (b i) (b j)) (x : B) :
    move b a (move a b x) = x := by
  classical
  funext n
  have he (i : ι) : E n (move a b x) (b i) ↔ E n x (a i) := by
    rw [← move_tuple a b h i, move_E]
  have hp : (∃ i, E n (move a b x) (b i) ∧ b i n ≠ a i n) ↔
      (∃ i, E n x (a i) ∧ a i n ≠ b i n) :=
    exists_congr fun i => and_congr (he i) (not_congr eq_comm)
  have hf : flip b a (move a b x) n = flip a b x n := by
    by_cases hh : ∃ i, E n x (a i) ∧ a i n ≠ b i n
    · simp only [flip, if_pos hh, if_pos (hp.mpr hh)]
    · have hh' := mt hp.mp hh
      simp only [flip, if_neg hh, if_neg hh']
  simp only [move, hf]
  cases x n <;> cases flip a b x n <;> rfl

inductive R : ℕ → Type u
  | p : R 1
  | q : R 1
  | e : R 3
  | d : R 3
abbrev L : Language.{u,u} := ⟨fun _ => PEmpty, R⟩
def eval₃ (f : ℕ → B → B → Prop) : X → X → X → Prop
  | .inl n, .inr a, .inr b => f n a b
  | _, _, _ => False
instance base : L.{u}.Structure X where
  funMap f := PEmpty.elim f
  RelMap r := match r with
    | .p => fun x => (x 0).isRight
    | .q => fun x => (x 0).isLeft
    | .e => fun x => eval₃ E (x 0) (x 1) (x 2)
    | .d => fun x => eval₃ D (x 0) (x 1) (x 2)
abbrev T : L.{u}.Theory := L.completeTheory X
abbrev p {M : Type v} [L.{u}.Structure M] (x : M) : Prop := x ∈ extension (L := L.{u}) (M := M) R.p
abbrev q {M : Type v} [L.{u}.Structure M] (x : M) : Prop := x ∈ extension (L := L.{u}) (M := M) R.q
abbrev e {M : Type v} [L.{u}.Structure M] (n x y : M) : Prop := Structure.RelMap (L := L.{u}) R.e ![n,x,y]
abbrev d {M : Type v} [L.{u}.Structure M] (n x y : M) : Prop := Structure.RelMap (L := L.{u}) R.d ![n,x,y]
abbrev fp {α : Type v} (x : α) : L.{u}.Formula α := Relations.formula₁ (L := L.{u}) R.p (.var x)
abbrev fq {α : Type v} (x : α) : L.{u}.Formula α := Relations.formula₁ (L := L.{u}) R.q (.var x)
abbrev fe {α : Type v} (n x y : α) : L.{u}.Formula α := Relations.formula (L := L.{u}) R.e ![.var n,.var x,.var y]
abbrev fd {α : Type v} (n x y : α) : L.{u}.Formula α := Relations.formula (L := L.{u}) R.d ![.var n,.var x,.var y]
abbrev eqf {α : Type v} (x y : α) : L.{u}.Formula α := (Term.var x).equal (.var y)
@[simp] lemma rp {M : Type v} [L.{u}.Structure M] {α : Type w} (a : α → M) (i : α) : (fp i).Realize a ↔ p (a i) := by
  rw [Formula.realize_rel₁]
  change Structure.RelMap (L := L.{u}) R.p ![a i] ↔ Structure.RelMap (L := L.{u}) R.p (fun _ => a i)
  have h : (![a i] : Fin 1 → M) = fun _ => a i := by funext t; fin_cases t; rfl
  rw [h]
@[simp] lemma rq {M : Type v} [L.{u}.Structure M] {α : Type w} (a : α → M) (i : α) : (fq i).Realize a ↔ q (a i) := by
  rw [Formula.realize_rel₁]
  change Structure.RelMap (L := L.{u}) R.q ![a i] ↔ Structure.RelMap (L := L.{u}) R.q (fun _ => a i)
  have h : (![a i] : Fin 1 → M) = fun _ => a i := by funext t; fin_cases t; rfl
  rw [h]
@[simp] lemma re {M : Type v} [L.{u}.Structure M] {α : Type w} (a : α → M) (i j k : α) : (fe i j k).Realize a ↔ e (a i) (a j) (a k) := by
  rw [Formula.realize_rel]
  have h : (fun t => Term.realize a (![Term.var i, Term.var j, Term.var k] t : L.{u}.Term α)) = ![a i,a j,a k] := by
    funext t; fin_cases t <;> rfl
  rw [h]
@[simp] lemma rd {M : Type v} [L.{u}.Structure M] {α : Type w} (a : α → M) (i j k : α) : (fd i j k).Realize a ↔ d (a i) (a j) (a k) := by
  rw [Formula.realize_rel]
  have h : (fun t => Term.realize a (![Term.var i, Term.var j, Term.var k] t : L.{u}.Term α)) = ![a i,a j,a k] := by
    funext t; fin_cases t <;> rfl
  rw [h]
lemma close_realize {α : Type w} [Finite α] {N : Type v} [L.{u}.Structure N] (φ : L.{u}.Formula α) :
    N ⊨ Formula.iAlls α (φ.relabel (Sum.inr : α → Empty ⊕ α)) ↔ ∀ v : α → N, φ.Realize v := by
  unfold Sentence.Realize
  simp only [Formula.realize_iAlls, Formula.realize_relabel]
  rfl
lemma transfer {α : Type w} [Finite α] {M : Type v} [L.{u}.Structure M] [M ⊨ T.{u}]
    (φ : L.{u}.Formula α) (h : ∀ v : α → X, φ.Realize v) : ∀ v : α → M, φ.Realize v := by
  exact (close_realize φ).mp ((L.realize_iff_of_model_completeTheory X M _).mpr ((close_realize φ).mpr h))
lemma base_p (x : X) : p.{u} x ↔ ∃ a : B, x = .inr a := by
  cases x <;> simp [p, extension, Structure.RelMap]
lemma base_q (x : X) : q.{u} x ↔ ∃ n : ℕ, x = .inl n := by
  cases x <;> simp [q, extension, Structure.RelMap]
lemma base_d (n : ℕ) (x y : B) : d.{u} (Sum.inl n : X) (Sum.inr x) (Sum.inr y) ↔ D n x y := Iff.rfl

noncomputable def auto {ι : Type w} (a b : ι → B)
    (h : ∀ i j n, E n (a i) (a j) ↔ E n (b i) (b j)) : L.{u}.Equiv X X where
  toEquiv := Equiv.sumCongr (Equiv.refl ℕ) {
    toFun := move a b
    invFun := move b a
    left_inv := move_inv a b h
    right_inv := move_inv b a (fun i j n => (h i j n).symm) }
  map_fun' f := PEmpty.elim f
  map_rel' r x := by
    cases r with
    | p => change ((Sum.map id (move a b) (x 0)).isRight : Prop) ↔ (x 0).isRight; cases x 0 <;> rfl
    | q => change ((Sum.map id (move a b) (x 0)).isLeft : Prop) ↔ (x 0).isLeft; cases x 0 <;> rfl
    | e =>
      change eval₃ E (Sum.map id (move a b) (x 0)) (Sum.map id (move a b) (x 1))
        (Sum.map id (move a b) (x 2)) ↔ eval₃ E (x 0) (x 1) (x 2)
      cases x 0 <;> cases x 1 <;> cases x 2 <;> first | rfl | apply move_E
    | d =>
      change eval₃ D (Sum.map id (move a b) (x 0)) (Sum.map id (move a b) (x 1))
        (Sum.map id (move a b) (x 2)) ↔ eval₃ D (x 0) (x 1) (x 2)
      cases x 0 <;> cases x 1 <;> cases x 2 <;> first | rfl | apply move_D

lemma partition {M : Type v} [L.{u}.Structure M] [M ⊨ T.{u}] (x : M) : p.{u} x ∨ q.{u} x := by
  have h : ∀ a : Unit → M, p.{u} (a ()) ∨ q.{u} (a ()) := by
    simpa only [Formula.realize_sup, rp, rq] using
      (transfer (M := M) (fp.{u} () ⊔ fq ()) (by
        intro a; simp only [Formula.realize_sup, rp, rq]
        cases a () with
        | inl n => exact Or.inr ((base_q _).mpr ⟨n,rfl⟩)
        | inr b => exact Or.inl ((base_p _).mpr ⟨b,rfl⟩)))
  exact h (fun _ => x)

noncomputable def sepF : L.{u}.Formula (Fin 2) := (fp 0 ⊓ fp 1 ⊓ (eqf 0 1).not).imp
    (Formula.iExs Unit (fq (Sum.inr ()) ⊓ fd (Sum.inr ()) (Sum.inl 0) (Sum.inl 1)))
lemma sep_sem {N : Type v} [L.{u}.Structure N] (a : Fin 2 → N) : sepF.{u}.Realize a ↔
    (p (a 0) ∧ p (a 1)) ∧ a 0 ≠ a 1 → ∃ n, q n ∧ d n (a 0) (a 1) := by
  simp only [sepF, Formula.realize_imp, Formula.realize_inf, rp, Formula.realize_not, eqf,
    Formula.realize_equal, Term.realize_var, Formula.realize_iExs, rq, rd, Sum.elim_inr, Sum.elim_inl]
  exact imp_congr_right fun _ => ⟨fun ⟨f,h⟩ => ⟨f (),h⟩, fun ⟨n,h⟩ => ⟨fun _ => n,h⟩⟩
lemma separate {M : Type v} [L.{u}.Structure M] [M ⊨ T.{u}] (x y : M) (hx : p x) (hy : p y) (hxy : x ≠ y) :
    ∃ n, q n ∧ d n x y := by
  have H := transfer (M := M) sepF.{u} (fun a => (sep_sem a).mpr (by
    rintro ⟨⟨hx,hy⟩,hh⟩
    obtain ⟨b,hb⟩ := (base_p _).mp hx
    obtain ⟨c,hc⟩ := (base_p _).mp hy
    rw [hb,hc] at hh ⊢
    obtain ⟨n,hn⟩ := exists_D (fun h => hh (congrArg Sum.inr h))
    exact ⟨Sum.inl n, (base_q.{u} _).mpr ⟨n,rfl⟩, (base_d.{u} n b c).mpr hn⟩))
  exact (sep_sem ![x,y]).mp (H ![x,y]) ⟨⟨hx,hy⟩,hxy⟩

noncomputable def cardF (n : ℕ) : L.{u}.Sentence := Formula.iExs (Fin n)
  ((Formula.iInf fun i : Fin n => fq (Sum.inr i)) ⊓
   (Formula.iInf fun ij : Fin n × Fin n => if ij.1 = ij.2 then ⊤ else (eqf (Sum.inr ij.1) (Sum.inr ij.2)).not))
lemma card_sem {N : Type v} [L.{u}.Structure N] (n : ℕ) :
    N ⊨ cardF.{u} n ↔ ∃ a : Fin n → N, (∀ i, q (a i)) ∧ Function.Injective a := by
  unfold Sentence.Realize
  simp only [cardF, Formula.realize_iExs, Formula.realize_inf, Formula.realize_iInf, rq, Sum.elim_inr]
  refine exists_congr fun a => and_congr_right fun _ => ?_
  constructor
  · intro h i j hij
    by_contra hn
    simpa [hn, eqf, hij] using h (i,j)
  · intro h ij
    by_cases hh : ij.1 = ij.2
    · simp [hh]
    · simpa [hh, eqf] using fun he : a ij.1 = a ij.2 => hh (h he)
lemma all_infinite {M : Type u} [L.{u}.Structure M] [M ⊨ T.{u}] : Infinite (extension (L := L.{u}) (M := M) R.q) := by
  apply Cardinal.aleph0_le_mk_iff.mp
  apply Cardinal.aleph0_le.2
  intro n
  have hf := (L.realize_iff_of_model_completeTheory X M (cardF.{u} n)).mpr
    ((card_sem (N := X) n).mpr ⟨fun i => Sum.inl i.val, fun _ => rfl, fun _ _ h => Fin.ext (Sum.inl.inj h)⟩)
  obtain ⟨a, ha, hi⟩ := (card_sem (N := M) n).mp hf
  let f : Fin n → extension (L := L.{u}) (M := M) R.q := fun i => ⟨a i, ha i⟩
  have h := Cardinal.lift_mk_le_lift_mk_of_injective (f := f) (fun i j h => hi (congrArg Subtype.val h))
  simpa using h

abbrev C (α : Type w) := α ⊕ (α × α)
def Config {α : Type w} {M : Type v} [L.{u}.Structure M] (S : Set α) (H : Set (α × α))
    (a : α → M) (c : C α → M) : Prop :=
  open Classical in
  (∀ i, if i ∈ S then p (a i) else q (a i) ∧ a i = c (.inl i)) ∧
  (∀ ij : α × α, if ij.1 ∈ S ∧ ij.2 ∈ S then
    if ij ∈ H then a ij.1 = a ij.2 else d (c (.inr ij)) (a ij.1) (a ij.2) else True)

noncomputable def configF {α : Type w} [Finite α] {γ : Type*} (S : Set α) (H : Set (α × α))
    (a : α → γ) (c : C α → γ) : L.{u}.Formula γ :=
  open Classical in
  (Formula.iInf fun i => if i ∈ S then fp (a i) else fq (a i) ⊓ eqf (a i) (c (.inl i))) ⊓
  (Formula.iInf fun ij : α × α => if ij.1 ∈ S ∧ ij.2 ∈ S then
    if ij ∈ H then eqf (a ij.1) (a ij.2) else fd (c (.inr ij)) (a ij.1) (a ij.2) else ⊤)
@[simp] lemma config_sem {α : Type w} [Finite α] {γ : Type*} {M : Type v} [L.{u}.Structure M]
    (S : Set α) (H : Set (α × α)) (a : α → γ) (c : C α → γ) (z : γ → M) :
    (configF.{u} S H a c).Realize z ↔ Config.{u} S H (z ∘ a) (z ∘ c) := by
  classical
  simp only [configF, Config, Formula.realize_inf, Formula.realize_iInf]
  apply and_congr
  · apply forall_congr'; intro i
    by_cases hi : i ∈ S <;> simp only [hi, if_true, if_false, rp, rq, Formula.realize_inf,
      eqf, Formula.realize_equal, Term.realize_var, Function.comp_apply]
  · apply forall_congr'; intro ij
    by_cases hs : ij.1 ∈ S ∧ ij.2 ∈ S <;> by_cases hh : ij ∈ H <;>
      simp only [hs, hh, if_true, if_false, true_and, eqf, Formula.realize_equal, Term.realize_var, rd,
        Formula.realize_top, Function.comp_apply]

lemma config_auto {α : Type w} {S : Set α} {H : Set (α × α)} {a b : α → X} {c : C α → X}
    (ha : Config.{u} S H a c) (hb : Config.{u} S H b c) :
    ∃ g : L.{u}.Equiv X X, (∀ n : ℕ, g (Sum.inl n) = Sum.inl n) ∧ g ∘ a = b := by
  classical
  have haS (i : S) : ∃ x : B, a i = .inr x := (base_p.{u} _).mp (by simpa [i.property] using ha.1 i)
  have hbS (i : S) : ∃ x : B, b i = .inr x := (base_p.{u} _).mp (by simpa [i.property] using hb.1 i)
  choose A hA using haS
  choose B' hB using hbS
  have h (i j : S) (n : ℕ) : E n (A i) (A j) ↔ E n (B' i) (B' j) := by
    have Aij := ha.2 (i.val,j.val)
    have Bij := hb.2 (i.val,j.val)
    by_cases hij : (i.val,j.val) ∈ H
    · have h1 : A i = A j := by simpa [i.property,j.property,hij,hA i,hA j] using Aij
      have h2 : B' i = B' j := by simpa [i.property,j.property,hij,hB i,hB j] using Bij
      simp [h1,h2,E]
    · have h1 : d.{u} (c (.inr (i.val,j.val))) (Sum.inr (A i)) (Sum.inr (A j)) := by
        simpa [i.property,j.property,hij,hA i,hA j] using Aij
      have h2 : d.{u} (c (.inr (i.val,j.val))) (Sum.inr (B' i)) (Sum.inr (B' j)) := by
        simpa [i.property,j.property,hij,hB i,hB j] using Bij
      cases hc : c (.inr (i.val,j.val)) with
      | inl m =>
        rw [hc] at h1 h2
        exact (E_of_D ((base_d.{u} _ _ _).mp h1)).trans (E_of_D ((base_d.{u} _ _ _).mp h2)).symm
      | inr x => rw [hc] at h1; exact False.elim h1
  refine ⟨auto A B' h, fun _ => rfl, ?_⟩
  funext i
  by_cases hi : i ∈ S
  · change auto.{u} A B' h (a i) = b i
    rw [hA ⟨i,hi⟩, hB ⟨i,hi⟩]
    exact congrArg Sum.inr (move_tuple A B' h ⟨i,hi⟩)
  · have A0 : q.{u} (a i) ∧ a i = c (.inl i) := by simpa [hi] using ha.1 i
    have B0 : q.{u} (b i) ∧ b i = c (.inl i) := by simpa [hi] using hb.1 i
    obtain ⟨n,hn⟩ := (base_q.{u} _).mp A0.1
    change auto.{u} A B' h (a i) = b i
    rw [hn, B0.2, ← A0.2, hn]
    rfl

lemma config_exists {α : Type w} {M : Type u} [L.{u}.Structure M] [M ⊨ T.{u}] (a : α → M) :
    ∃ (S : Set α) (H : Set (α × α)) (c : C α → M), (∀ j, q.{u} (c j)) ∧ Config.{u} S H a c := by
  classical
  let S : Set α := {i | p.{u} (a i)}
  let H : Set (α × α) := {ij | a ij.1 = a ij.2}
  obtain ⟨q0⟩ := (all_infinite (M := M)).nonempty
  have h (ij : α × α) : ∃ n, q.{u} n ∧ ((ij.1 ∈ S ∧ ij.2 ∈ S) → ij ∉ H → d.{u} n (a ij.1) (a ij.2)) := by
    by_cases hs : ij.1 ∈ S ∧ ij.2 ∈ S
    · by_cases hh : ij ∈ H
      · exact ⟨q0, q0.property, fun _ hn => (hn hh).elim⟩
      · obtain ⟨n,hn,hd⟩ := separate (a ij.1) (a ij.2) hs.1 hs.2 hh
        exact ⟨n,hn,fun _ _ => hd⟩
    · exact ⟨q0,q0.property,fun hp _ => (hs hp).elim⟩
  choose r hr using h
  let c : C α → M := Sum.elim (fun i => if i ∈ S then q0.val else a i) r
  have hq (i : α) (hi : i ∉ S) : q.{u} (a i) := (partition (a i)).resolve_left hi
  refine ⟨S,H,c,?_,?_⟩
  · intro j
    cases j with
    | inl i =>
      by_cases hi : i ∈ S
      · simpa only [c, Sum.elim_inl, if_pos hi] using q0.property
      · simpa only [c, Sum.elim_inl, if_neg hi] using hq i hi
    | inr ij => exact (hr ij).1
  · constructor
    · intro i
      by_cases hi : i ∈ S
      · simpa only [if_pos hi] using (show p.{u} (a i) from hi)
      · simp only [if_neg hi, c, Sum.elim_inl]; exact ⟨hq i hi,trivial⟩
    · intro ij
      by_cases hs : ij.1 ∈ S ∧ ij.2 ∈ S
      · by_cases hh : ij ∈ H
        · simpa only [if_pos hs, if_pos hh] using (show a ij.1 = a ij.2 from hh)
        · simp only [if_pos hs, if_neg hh, c, Sum.elim_inr]; exact (hr ij).2 hs hh
      · simp only [if_neg hs]

abbrev G (α : Type w) (β : Type*) := (C α ⊕ β) ⊕ α
abbrev liftF {α : Type w} {β : Type*} (φ : L.{u}.Formula (α ⊕ β)) : L.{u}.Formula (G α β) :=
  φ.relabel (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr))
noncomputable def cF {α : Type w} [Finite α] {β : Type*} (S : Set α) (H : Set (α × α)) : L.{u}.Formula (G α β) :=
  configF S H Sum.inr (Sum.inl ∘ Sum.inl)
noncomputable def qF (α : Type w) (β : Type*) [Finite β] : L.{u}.Formula (G α β) :=
  Formula.iInf fun i : β => fq (Sum.inl (Sum.inr i))
noncomputable def traced {α : Type w} [Finite α] {β : Type*} [Finite β]
    (φ : L.{u}.Formula (α ⊕ β)) (S : Set α) (H : Set (α × α)) : L.{u}.Formula (C α ⊕ β) :=
  Formula.iExs α ((cF S H ⊓ qF α β) ⊓ liftF φ)

lemma trace_sem {α : Type w} [Finite α] {β : Type*} [Finite β] {M : Type v} [L.{u}.Structure M]
    (φ : L.{u}.Formula (α ⊕ β)) (S : Set α) (H : Set (α × α)) (c : C α → M) (x : β → M) :
    (traced φ S H).Realize (Sum.elim c x) ↔
    ∃ a : α → M, (Config.{u} S H a c ∧ ∀ i, q.{u} (x i)) ∧ φ.Realize (Sum.elim a x) := by
  simp only [traced, cF, qF, liftF, Formula.realize_iExs, Formula.realize_inf, config_sem,
    Formula.realize_iInf, rq, Sum.elim_inl, Sum.elim_inr, Formula.realize_relabel]
  refine exists_congr fun a => ?_
  have h1 : Sum.elim (Sum.elim c x) a ∘ Sum.inr = a := rfl
  have h2 : Sum.elim (Sum.elim c x) a ∘ Sum.inl ∘ Sum.inl = c := rfl
  have h3 : Sum.elim (Sum.elim c x) a ∘ Sum.elim Sum.inr (Sum.inl ∘ Sum.inr) = Sum.elim a x := by
    funext i; cases i <;> rfl
  rw [h1,h2,h3]

noncomputable def theta {α : Type w} [Finite α] {β : Type*} [Finite β]
    (φ : L.{u}.Formula (α ⊕ β)) (S : Set α) (H : Set (α × α)) : L.{u}.Formula (G α β) :=
  (cF S H).imp (((traced φ S H).relabel Sum.inl).iff (liftF φ ⊓ qF α β))
lemma theta_sem {α : Type w} [Finite α] {β : Type*} [Finite β] {N : Type v}
    [L.{u}.Structure N] (φ : L.{u}.Formula (α ⊕ β)) (S : Set α) (H : Set (α × α))
    (z : G α β → N) : (theta φ S H).Realize z ↔
    Config.{u} S H (z ∘ Sum.inr) (z ∘ Sum.inl ∘ Sum.inl) →
    ((traced φ S H).Realize (z ∘ Sum.inl) ↔ φ.Realize (z ∘ Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)) ∧
      ∀ i, q.{u} (z (Sum.inl (Sum.inr i)))) := by
  simp only [theta, cF, qF, liftF, Formula.realize_imp, config_sem, Formula.realize_iff,
    Formula.realize_inf, Formula.realize_relabel, Formula.realize_iInf, rq]

set_option maxHeartbeats 1000000 in
lemma transfer_trace {α : Type w} [Finite α] {β : Type*} [Finite β] {M : Type v}
    [L.{u}.Structure M] [M ⊨ T.{u}] (φ : L.{u}.Formula (α ⊕ β)) (S : Set α) (H : Set (α × α))
    (a : α → M) (c : C α → M) (x : β → M) (h : Config.{u} S H a c) :
    (traced φ S H).Realize (Sum.elim c x) ↔ φ.Realize (Sum.elim a x) ∧ ∀ i, q.{u} (x i) := by
  letI : Fintype α := Fintype.ofFinite α
  letI : Fintype β := Fintype.ofFinite β
  letI : Finite (G α β) := by unfold G C; infer_instance
  have ht := transfer (M := M) (theta φ S H) (fun z => (theta_sem φ S H z).mpr (by
    intro ha
    let a := z ∘ Sum.inr
    let c := z ∘ Sum.inl ∘ Sum.inl
    let x := z ∘ Sum.inl ∘ Sum.inr
    have hz1 : z ∘ Sum.inl = Sum.elim c x := by funext i; cases i <;> rfl
    have hz2 : z ∘ Sum.elim Sum.inr (Sum.inl ∘ Sum.inr) = Sum.elim a x := by
      funext i; cases i <;> rfl
    rw [hz1, hz2, trace_sem]
    constructor
    · rintro ⟨b,⟨hb,hq⟩,hφ⟩
      obtain ⟨g,hg,hgab⟩ := config_auto ha hb
      have hh : (g : X → X) ∘ Sum.elim a x = Sum.elim b x := by
        funext i
        cases i with
        | inl i => exact congrFun hgab i
        | inr i =>
          obtain ⟨n,hn⟩ := (base_q.{u} _).mp (hq i)
          change g (x i) = x i
          rw [hn,hg]
      exact ⟨(StrongHomClass.realize_formula g φ).mp (hh.symm ▸ hφ), hq⟩
    · rintro ⟨hφ,hq⟩
      exact ⟨a, ⟨ha,hq⟩,hφ⟩))
  let z : G α β → M := Sum.elim (Sum.elim c x) a
  have hz : z ∘ Sum.elim Sum.inr (Sum.inl ∘ Sum.inr) = Sum.elim a x := by
    funext i; cases i <;> rfl
  have ht' := (theta_sem φ S H z).mp (ht z) h
  rw [hz] at ht'
  exact ht'

lemma all_stably {M : Type u} [L.{u}.Structure M] [M ⊨ T.{u}] :
    StablyEmbedded (L := L.{u}) (extension (L := L.{u}) (M := M) R.q) := by
  intro n U hU
  obtain ⟨A,_,hA⟩ := Set.definable_iff_finitely_definable.mp hU
  obtain ⟨φ,hφ⟩ := Set.definable_iff_exists_formula_sum.mp hA
  subst U
  let a : (↑A : Set M) → M := Subtype.val
  obtain ⟨S,H,c,hc,ha⟩ := config_exists a
  let Q := extension (L := L.{u}) (M := M) R.q
  let g : C (↑A : Set M) → Q := fun i => ⟨c i,hc i⟩
  refine Set.definable_iff_exists_formula_sum.mpr ⟨(traced φ S H).relabel (Sum.map g id), ?_⟩
  ext x
  change (φ.Realize (Sum.elim a x) ∧ ∀ i, q.{u} (x i)) ↔ _
  rw [Set.mem_ofPred_eq, Formula.realize_relabel]
  have he : Sum.elim (Subtype.val : Q → M) x ∘ Sum.map g id = Sum.elim c x := by
    funext i; cases i <;> rfl
  rw [he, transfer_trace φ S H a c x ha]

lemma e_refl {M : Type v} [L.{u}.Structure M] [M ⊨ T.{u}]
    (n x : M) (hn : q.{u} n) (hx : p.{u} x) : e.{u} n x x := by
  let ψ : L.{u}.Formula (Fin 2) := (fq 0 ⊓ fp 1).imp (fe 0 1 1)
  have h := transfer (M := M) ψ (by
    intro a
    simp only [ψ, Formula.realize_imp, Formula.realize_inf, rp, rq, re]
    rintro ⟨hn,hx⟩
    obtain ⟨m,hm⟩ := (base_q.{u} _).mp hn
    obtain ⟨b,hb⟩ := (base_p.{u} _).mp hx
    rw [hm,hb]
    exact fun _ _ => rfl)
  have H := h ![n,x]
  simp only [ψ, Formula.realize_imp, Formula.realize_inf, rp, rq, re] at H
  exact H ⟨hn,hx⟩

lemma splitting {M : Type v} [L.{u}.Structure M] [M ⊨ T.{u}] (n x y z : M)
    (hn : q.{u} n) (hx : p.{u} x) (hy : p.{u} y) (hz : p.{u} z) (hxy : d.{u} n x y) :
    (e.{u} n x z ↔ e.{u} n y z) ∧ (e.{u} n x z → (d.{u} n x z ↔ ¬d.{u} n y z)) := by
  let ψ : L.{u}.Formula (Fin 4) := (fq 0 ⊓ fp 1 ⊓ fp 2 ⊓ fp 3 ⊓ fd 0 1 2).imp
    (((fe 0 1 3).iff (fe 0 2 3)) ⊓ ((fe 0 1 3).imp ((fd 0 1 3).iff (fd 0 2 3).not)))
  have h := transfer (M := M) ψ (by
    intro a
    simp only [ψ, Formula.realize_imp, Formula.realize_inf, Formula.realize_iff, Formula.realize_not, rp, rq, re, rd]
    rintro ⟨⟨⟨⟨hn,hx⟩,hy⟩,hz⟩,hd⟩
    obtain ⟨m,hm⟩ := (base_q.{u} _).mp hn
    obtain ⟨b,hb⟩ := (base_p.{u} _).mp hx
    obtain ⟨c,hc⟩ := (base_p.{u} _).mp hy
    obtain ⟨s,hs⟩ := (base_p.{u} _).mp hz
    rw [hm,hb,hc] at hd ⊢
    rw [hs]
    change D m b c at hd
    change (E m b s ↔ E m c s) ∧ (E m b s → (D m b s ↔ ¬D m c s))
    have he : E m b s ↔ E m c s :=
      ⟨fun H i hi => (hd.1 i hi).symm.trans (H i hi), fun H i hi => (hd.1 i hi).trans (H i hi)⟩
    refine ⟨he, fun hb => ?_⟩
    have hc := he.mp hb
    simp only [D, hb, hc, true_and]
    have hbc := hd.2
    revert hbc
    cases b m <;> cases c m <;> cases s m <;> decide)
  have H := h ![n,x,y,z]
  simp only [ψ, Formula.realize_imp, Formula.realize_inf, Formula.realize_iff, Formula.realize_not, rp, rq, re, rd] at H
  exact H ⟨⟨⟨⟨hn,hx⟩,hy⟩,hz⟩,hxy⟩

lemma bounded : BoundedOver T.{u} R.p R.q := by
  classical
  intro κ
  refine ⟨2 ^ κ, ?_⟩
  intro M _ _ hQ
  let P := extension (L := L.{u}) (M := M) R.p
  let Q := extension (L := L.{u}) (M := M) R.q
  suffices h : Cardinal.mk P ≤ Cardinal.mk (Set Q) by
    rw [Cardinal.mk_set] at h
    exact h.trans (Cardinal.power_le_power_left two_ne_zero hQ)
  by_cases hp : Nonempty P
  · letI : Nonempty P := hp
    let rep (n : Q) (x : P) : P := Classical.epsilon fun z : P => e.{u} n.val x.val z.val
    let f (x : P) : Set Q := {n | d.{u} n.val x.val (rep n x).val}
    apply Cardinal.mk_le_of_injective (f := f)
    intro x y hh
    by_contra hn
    obtain ⟨n,hnq,hnd⟩ := separate x.val y.val x.property y.property (fun he => hn (Subtype.ext he))
    let k : Q := ⟨n,hnq⟩
    have he : rep k x = rep k y := by
      unfold rep
      congr 1
      funext z
      exact propext (splitting n x.val y.val z.val hnq x.property y.property z.property hnd).1
    have hf : e.{u} n x.val (rep k x).val := by
      exact Classical.epsilon_spec_aux hp (fun z : P => e.{u} n x.val z.val)
        ⟨x,e_refl n x.val hnq x.property⟩
    have ht := (splitting n x.val y.val (rep k x).val hnq x.property y.property (rep k x).property hnd).2 hf
    have hk : d.{u} n x.val (rep k x).val ↔ d.{u} n y.val (rep k x).val := by
      have hm := Iff.of_eq (congrArg (fun s : Set Q => k ∈ s) hh)
      change d.{u} n x.val (rep k x).val ↔ d.{u} n y.val (rep k y).val at hm
      rwa [← he] at hm
    have hh' := hk.symm.trans ht
    by_cases hy : d.{u} n y.val (rep k x).val
    · exact (hh'.mp hy) hy
    · exact hy (hh'.mpr hy)
  · letI : IsEmpty P := not_nonempty_iff.mp hp
    simp

lemma not_strict (h : ∀ (M : Type u) [L.{u}.Structure M] [M ⊨ T.{u}],
    Cardinal.mk (extension (L := L.{u}) (M := M) R.p) ≤ Cardinal.mk (extension (L := L.{u}) (M := M) R.q)) : False := by
  let l : X ≃ ULift.{u} X := Equiv.ulift.symm
  letI : L.{u}.Structure (ULift.{u} X) := l.inducedStructure
  let g := Equiv.inducedStructureEquiv (L := L.{u}) l
  letI : ULift.{u} X ⊨ T.{u} := StrongHomClass.theory_model g
  let P := extension (L := L.{u}) (M := ULift.{u} X) R.p
  let Q := extension (L := L.{u}) (M := ULift.{u} X) R.q
  have hp : Cardinal.mk (ULift.{u} B) ≤ Cardinal.mk P := by
    let f : ULift.{u} B → P := fun b => ⟨⟨Sum.inr b.down⟩, by rfl⟩
    apply Cardinal.mk_le_of_injective (f := f)
    intro a b h
    exact ULift.ext a b (Sum.inr.inj (congrArg (fun z : P => z.val.down) h))
  have hq : Cardinal.mk Q ≤ Cardinal.mk (ULift.{u} ℕ) := by
    have he (z : Q) : ∃ n : ℕ, z.val.down = Sum.inl n := (base_q.{u} _).mp z.property
    choose f hf using he
    apply Cardinal.mk_le_of_injective (f := fun z => (ULift.up (f z) : ULift.{u} ℕ))
    intro a b hab
    have hab' : f a = f b := congrArg ULift.down hab
    apply Subtype.ext
    apply ULift.ext
    rw [hf a,hf b,hab']
  have hh : Cardinal.mk (ULift.{u} B) ≤ Cardinal.mk (ULift.{u} ℕ) := hp.trans ((h _).trans hq)
  rw [Cardinal.mk_uLift, Cardinal.mk_uLift, Cardinal.lift_le] at hh
  have hc := Cardinal.cantor (Cardinal.mk ℕ)
  rw [← Cardinal.mk_bool, Cardinal.power_def] at hc
  exact (not_le_of_gt hc) hh

end TreeCounter

open TreeCounter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_419983.main) := by
  intro h
  exact not_strict (h L T R.p R.q bounded (fun _ => ⟨all_infinite, all_stably⟩))