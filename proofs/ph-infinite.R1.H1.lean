import OMAReductions.R_ph_infinite_R1
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/110fdc13a451cf31f9803b581f046768d070b4ba/proofs/ComplexityTheory.P_ne_NP.R18.H4.R2.H2.R1.H3.R1.H2.lean
-- Credit: @damred
-- Credit: @Zauberio for the TM2 simulation and polynomial monotonicity arguments adapted below.

/-!
To prepend a dummy existential block, remove the second packed component before
running the old verifier. One stack counts unary length bits, and another saves the
first component in reverse. Negate the output by changing its alphabet equivalence.
The preprocessing time bound applies to all bit strings, including truncated tuples.
-/

namespace OMA.PHComplement

open OMA.S_ph_infinite Turing Computability

private def unary : List Bool → ℕ
  | true :: xs => unary xs + 1
  | _ => 0

private theorem unary_le (xs : List Bool) : unary xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons b xs ih =>
    cases b
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ ih

private theorem unary_pack (x t : List Bool) : unary (pack x ++ t) = x.length := by
  have aux (n : ℕ) (u : List Bool) :
      unary (List.replicate n true ++ false :: u) = n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, List.cons_append, unary, ih]
  rw [pack, List.append_assoc, List.cons_append, aux]

private def width (xs : List Bool) := unary xs + (unary xs + 1)
private def rest (xs : List Bool) := xs.drop (width xs)
private def trim (xs : List Bool) := xs.take (width xs) ++ rest (rest xs)

private theorem trim_le (xs : List Bool) : (trim xs).length ≤ xs.length := by
  simp only [trim, rest, List.length_append, List.length_take, List.length_drop]
  omega

private theorem trim_pack (x y t : List Bool) :
    trim (pack x ++ (pack y ++ t)) = pack x ++ t := by
  have wid (z u : List Bool) : width (pack z ++ u) = (pack z).length := by
    rw [width, unary_pack]
    simp only [pack, List.length_append, List.length_replicate, List.length_cons]
  simp only [trim, rest, wid, List.take_left, List.drop_left]

private theorem poly_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => simp only [Polynomial.eval_add]; exact Nat.add_le_add h₁ h₂
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

private inductive Phase
  | header (keep : Bool)
  | payload (keep : Bool)
  | restore
  deriving DecidableEq

private instance : Fintype Phase :=
  ⟨⟨[Phase.header true, .header false, .payload true, .payload false, .restore], by decide⟩,
    fun x => by cases x with
      | header b => cases b <;> simp
      | payload b => cases b <;> simp
      | restore => simp⟩

private def nextPhase (keep : Bool) : Phase :=
  if keep then .header false else .restore

section
variable {V : List Bool → Bool} (M : TM2ComputableInPolyTime id encodeBool V)

local instance : DecidableEq M.tm.K := M.tm.kDecidableEq
local instance : Fintype M.tm.K := M.tm.kFin
local instance : Fintype M.tm.Λ := M.tm.ΛFin
local instance : Fintype M.tm.σ := M.tm.σFin
local instance : Fintype (M.tm.Γ M.tm.k₀) := M.tm.Γk₀Fin

private abbrev K := Bool ⊕ M.tm.K
private abbrev Γ : K M → Type
  | .inl _ => Bool
  | .inr k => M.tm.Γ k
private abbrev Λ := Phase ⊕ M.tm.Λ
private abbrev σ := Option Bool ⊕ M.tm.σ
private abbrev St := TM2.Stmt (Γ M) (Λ M) (σ M)
private abbrev Cfg := TM2.Cfg (Γ M) (Λ M) (σ M)

private def saved : σ M → Option Bool
  | .inl o => o
  | .inr _ => none

private def old : σ M → M.tm.σ
  | .inl _ => M.tm.initialState
  | .inr v => v

private def liftStmt : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ → St M
  | .push k g q => .push (.inr k) (fun s => g (old M s)) (liftStmt q)
  | .peek k g q => .peek (.inr k) (fun s o => .inr (g (old M s) o)) (liftStmt q)
  | .pop k g q => .pop (.inr k) (fun s o => .inr (g (old M s) o)) (liftStmt q)
  | .load g q => .load (fun s => .inr (g (old M s))) (liftStmt q)
  | .branch g q r => .branch (fun s => g (old M s)) (liftStmt q) (liftStmt r)
  | .goto g => .goto fun s => .inr (g (old M s))
  | .halt => .load (fun _ => .inl none) .halt

private def jump (p : Phase) : St M :=
  .load (fun _ => .inl none) (.goto fun _ => .inl p)

private def storeBit (keep : Bool) (q : St M) : St M :=
  if keep then .push (.inl true) (fun s => (saved M s).getD false) q else q

private def readBit (_ : σ M) (x : Option (M.tm.Γ M.tm.k₀)) : σ M :=
  .inl (x.map M.inputAlphabet.toFun)

private def prog : Λ M → St M
  | .inl (.header keep) =>
    .peek (.inr M.tm.k₀) (readBit M)
      (.push (.inl false) (fun _ => true)
        (.branch (fun s => (saved M s).getD false)
          (.pop (.inr M.tm.k₀) (readBit M) (storeBit M keep (jump M (.header keep))))
          (jump M (.payload keep))))
  | .inl (.payload keep) =>
    .pop (.inl false) (fun _ x => .inl x)
      (.branch (fun s => (saved M s).isSome)
        (.pop (.inr M.tm.k₀) (readBit M)
          (.branch (fun s => (saved M s).isSome)
            (storeBit M keep (jump M (.payload keep))) (jump M (.payload keep))))
        (jump M (nextPhase keep)))
  | .inl .restore =>
    .pop (.inl true) (fun _ x => .inl x)
      (.branch (fun s => (saved M s).isSome)
        (.push (.inr M.tm.k₀) (fun s => M.inputAlphabet.invFun ((saved M s).getD false))
          (jump M .restore))
        (.load (fun _ => .inr M.tm.initialState) (.goto fun _ => .inr M.tm.main)))
  | .inr l => liftStmt M (M.tm.m l)

private noncomputable abbrev machine : FinTM2 where
  K := K M
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := .inr M.tm.k₀
  k₁ := .inr M.tm.k₁
  Γ := Γ M
  Λ := Λ M
  main := .inl (.header true)
  ΛFin := inferInstance
  σ := σ M
  initialState := .inl none
  σFin := inferInstance
  Γk₀Fin := inferInstance
  m := prog M

private def joinedTapes (cnt acc : List Bool) (s : ∀ k, List (M.tm.Γ k)) :
    ∀ k : K M, List (Γ M k)
  | .inl false => cnt
  | .inl true => acc
  | .inr k => s k

private theorem updCnt (cnt acc s ys) :
    Function.update (joinedTapes M cnt acc s) (.inl false) ys = joinedTapes M ys acc s := by
  funext j; rcases j with b | k
  · cases b <;> rfl
  · rfl

private theorem updAcc (cnt acc s ys) :
    Function.update (joinedTapes M cnt acc s) (.inl true) ys = joinedTapes M cnt ys s := by
  funext j; rcases j with b | k
  · cases b <;> rfl
  · rfl

private theorem updOld (cnt acc s k ys) :
    Function.update (joinedTapes M cnt acc s) (.inr k) ys =
      joinedTapes M cnt acc (Function.update s k ys) := by
  funext j; rcases j with b | j
  · cases b <;> rfl
  · by_cases h : j = k
    · subst j; simp [Function.update, joinedTapes]
    · simp [Function.update, joinedTapes, h]

private def input (xs : List (M.tm.Γ M.tm.k₀)) : ∀ k, List (M.tm.Γ k) :=
  fun k => if h : k = M.tm.k₀ then (by rw [h]; exact xs) else []

private theorem input_at (xs) : input M xs M.tm.k₀ = xs := by simp [input]

private theorem updInput (xs ys) :
    Function.update (input M xs) M.tm.k₀ ys = input M ys := by
  funext k; by_cases h : k = M.tm.k₀
  · subst k; simp [Function.update, input]
  · simp [Function.update, input, h]

private noncomputable def run (t : ℕ) (c : Cfg M) : Option (Cfg M) :=
  (fun o => Option.bind o (TM2.step (prog M)))^[t] (some c)

private theorem run_succ (n : ℕ) (a b : Cfg M) (h : TM2.step (prog M) a = some b) :
    run M (n + 1) a = run M n b := by
  dsimp only [run]; rw [Function.iterate_succ_apply, Option.bind_some, h]

private theorem run_trans {m n : ℕ} {a b c : Cfg M}
    (h₁ : run M m a = some b) (h₂ : run M n b = some c) :
    run M (m + n) a = some c := by
  dsimp only [run] at h₁ h₂ ⊢
  rw [Nat.add_comm, Function.iterate_add_apply, h₁]
  exact h₂

private def liftCfg (c : M.tm.Cfg) : Cfg M :=
  match c.l with
  | some l => ⟨some (.inr l), .inr c.var, joinedTapes M [] [] c.stk⟩
  | none => ⟨none, .inl none, joinedTapes M [] [] c.stk⟩

private theorem stepLift (q : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ) :
    ∀ (v : M.tm.σ) (s : ∀ k, List (M.tm.Γ k)),
      TM2.stepAux (liftStmt M q) (.inr v) (joinedTapes M [] [] s) =
      liftCfg M (TM2.stepAux q v s) := by
  induction q with
  | push k g q ih => intro v s; simp only [liftStmt, TM2.stepAux, joinedTapes, updOld, old]; exact ih v _
  | peek k g q ih => intro v s; simp only [liftStmt, TM2.stepAux, joinedTapes, old]; exact ih _ s
  | pop k g q ih => intro v s; simp only [liftStmt, TM2.stepAux, joinedTapes, updOld, old]; exact ih _ _
  | load g q ih => intro v s; simp only [liftStmt, TM2.stepAux, old]; exact ih _ s
  | branch g q r ih ir =>
    intro v s; simp only [liftStmt, TM2.stepAux, old]; cases g v
    · exact ir v s
    · exact ih v s
  | goto g => intro v s; rfl
  | halt => intro v s; rfl

private theorem runLift :
    ∀ (t : ℕ) (a b : M.tm.Cfg),
      (fun o => Option.bind o M.tm.step)^[t] (some a) = some b →
      run M t (liftCfg M a) = some (liftCfg M b) := by
  intro t; induction t with
  | zero => intro a b h; simp only [Function.iterate_zero_apply, Option.some.injEq] at h; subst h; rfl
  | succ t ih =>
    intro a b h
    have hnone : ∀ m, (fun o => Option.bind o M.tm.step)^[m] none = none := by
      intro m; induction m with
      | zero => rfl
      | succ m ihm => rw [Function.iterate_succ_apply, Option.bind_none, ihm]
    simp only [Function.iterate_succ_apply, Option.bind_some] at h
    rcases a with ⟨l, v, s⟩; cases l with
    | none => have : M.tm.step ⟨none, v, s⟩ = none := rfl; rw [this, hnone] at h; cases h
    | some l =>
      have hst : TM2.step (prog M) (liftCfg M ⟨some l, v, s⟩) =
          some (liftCfg M (TM2.stepAux (M.tm.m l) v s)) := by
        simp only [liftCfg, TM2.step, prog]
        exact congrArg some (stepLift M (M.tm.m l) v s)
      rw [run_succ M t _ _ hst]
      exact ih _ b h

private def prep (p : Phase) (n : ℕ) (xs acc : List Bool) : Cfg M :=
  ⟨some (.inl p), .inl none, joinedTapes M (List.replicate n true) acc
    (input M (xs.map M.inputAlphabet.invFun))⟩

private def save (keep : Bool) (xs acc : List Bool) : List Bool :=
  if keep then xs.reverse ++ acc else acc

private theorem save_append (keep : Bool) (xs ys acc : List Bool) :
    save keep ys (save keep xs acc) = save keep (xs ++ ys) acc := by
  cases keep <;> simp [save, List.reverse_append, List.append_assoc]

private theorem read_inv (b : Bool) :
    M.inputAlphabet.toFun (M.inputAlphabet.invFun b) = b :=
  M.inputAlphabet.right_inv b

private theorem header_next (keep : Bool) (n : ℕ) (xs acc : List Bool) :
    TM2.step (prog M) (prep M (.header keep) n (true :: xs) acc) =
      some (prep M (.header keep) (n+1) xs (save keep [true] acc)) := by
  cases keep <;>
    simp [prep, TM2.step, prog, TM2.stepAux, joinedTapes, input_at, updOld, updInput, updCnt,
      updAcc, readBit, read_inv, save, saved, storeBit, jump, List.replicate_succ]

private theorem header_end (keep : Bool) (n : ℕ) (xs acc : List Bool)
    (h : unary xs = 0) :
    TM2.step (prog M) (prep M (.header keep) n xs acc) =
      some (prep M (.payload keep) (n+1) xs acc) := by
  cases xs with
  | nil =>
    simp [prep, TM2.step, prog, TM2.stepAux, joinedTapes, input_at, updCnt, readBit, saved,
      jump, List.replicate_succ]
  | cons b xs =>
    cases b
    · simp [prep, TM2.step, prog, TM2.stepAux, joinedTapes, input_at, updCnt, readBit, read_inv,
        saved, jump, List.replicate_succ]
    · simp [unary] at h

private theorem run_header (keep : Bool) (n : ℕ) (xs acc : List Bool) :
    run M (unary xs + 1) (prep M (.header keep) n xs acc) =
      some (prep M (.payload keep) (n + (unary xs + 1)) (xs.drop (unary xs))
        (save keep (xs.take (unary xs)) acc)) := by
  induction xs generalizing n acc with
  | nil =>
    rw [show unary [] = 0 from rfl, run_succ M 0 _ _ (header_end M keep n [] acc rfl)]
    have : save keep [] acc = acc := by cases keep <;> simp [save]
    rw [List.take_zero, this] <;> rfl
  | cons b xs ih =>
    cases b
    · rw [show unary (false :: xs) = 0 from rfl,
        run_succ M 0 _ _ (header_end M keep n (false :: xs) acc rfl)]
      have : save keep [] acc = acc := by cases keep <;> simp [save]
      rw [List.take_zero, this] <;> rfl
    · rw [unary, run_succ M _ _ _ (header_next M keep n xs acc), ih, save_append,
        List.singleton_append, List.take_succ_cons, List.drop_succ_cons,
        show n + 1 + (unary xs + 1) = n + (unary xs + 1 + 1) by omega]

private theorem data_next (keep : Bool) (n : ℕ) (xs acc : List Bool) :
    TM2.step (prog M) (prep M (.payload keep) (n+1) xs acc) =
      some (prep M (.payload keep) n xs.tail (save keep (xs.take 1) acc)) := by
  cases keep <;> cases xs <;>
    simp [prep, TM2.step, prog, TM2.stepAux, joinedTapes, input_at, updOld, updInput, updCnt,
      updAcc, readBit, read_inv, save, saved, storeBit, jump, List.replicate_succ]

private theorem run_data (keep : Bool) (n : ℕ) (xs acc : List Bool) :
    run M (n + 1) (prep M (.payload keep) n xs acc) =
      some (prep M (nextPhase keep) 0 (xs.drop n) (save keep (xs.take n) acc)) := by
  induction n generalizing xs acc with
  | zero =>
    have : save keep [] acc = acc := by cases keep <;> simp [save]
    rw [List.take_zero, this, List.drop_zero]
    refine run_succ M 0 _ _ ?_
    simp [prep, TM2.step, prog, TM2.stepAux, joinedTapes, updCnt, saved, jump]
  | succ n ih =>
    rw [run_succ M _ _ _ (data_next M keep n xs acc), ih, save_append]
    cases xs <;> simp

private theorem run_block (keep : Bool) (xs acc : List Bool) :
    run M (width xs + 2) (prep M (.header keep) 0 xs acc) =
      some (prep M (nextPhase keep) 0 (rest xs) (save keep (xs.take (width xs)) acc)) := by
  have h := run_header M keep 0 xs acc
  rw [Nat.zero_add] at h
  have h' := run_trans M h (run_data M keep (unary xs + 1) _ _)
  rw [save_append, List.drop_drop, ← List.take_add,
    show unary xs + 1 + (unary xs + 1 + 1) = width xs + 2 by unfold width; omega] at h'
  exact h'

private theorem run_restore (xs acc : List Bool) :
    run M (acc.length + 1) (prep M .restore 0 xs acc) =
      some (liftCfg M (initList M.tm ((acc.reverse ++ xs).map M.inputAlphabet.invFun))) := by
  induction acc generalizing xs with
  | nil =>
    rw [List.reverse_nil, List.nil_append]
    refine run_succ M 0 _ _ ?_
    simp [prep, TM2.step, prog, TM2.stepAux, joinedTapes, updAcc, saved, liftCfg, initList]
    rfl
  | cons b acc ih =>
    have h : TM2.step (prog M) (prep M .restore 0 xs (b :: acc)) =
        some (prep M .restore 0 (b :: xs) acc) := by
      simp [prep, TM2.step, prog, TM2.stepAux, joinedTapes, updAcc, saved, jump, input_at, updOld,
        updInput]
    rw [List.length_cons, run_succ M _ _ _ h, ih, List.reverse_cons, List.append_assoc,
      List.singleton_append]

private theorem init_eq (u : List Bool) :
    initList (machine M) (u.map M.inputAlphabet.invFun) = prep M (.header true) 0 u [] := by
  dsimp only [initList, machine, prep]
  congr 1
  funext j
  rcases j with b | j
  · cases b <;> rfl
  · dsimp only [joinedTapes, input]
    by_cases hj : j = M.tm.k₀
    · subst j; simp
    · simp [hj]

private theorem halt_eq (v : List (M.tm.Γ M.tm.k₁)) :
    liftCfg M (haltList M.tm v) = haltList (machine M) v := by
  dsimp only [liftCfg, haltList, machine]
  congr 1
  funext j
  rcases j with b | j
  · cases b <;> rfl
  · dsimp only [joinedTapes]
    by_cases hj : j = M.tm.k₁
    · subst j; simp
    · simp [hj]

private noncomputable def timeBound : Polynomial ℕ :=
  M.time + Polynomial.C 5 * Polynomial.X + Polynomial.C 7

private theorem exists_steps (u : List Bool) :
    ∃ t ≤ (timeBound M).eval u.length,
      run M t (initList (machine M) (u.map M.inputAlphabet.invFun)) =
        some (haltList (machine M) ([V (trim u)].map M.outputAlphabet.invFun)) := by
  have h₁ := run_block M true u []
  simp [nextPhase, save] at h₁
  have h₂ := run_block M false (rest u) (u.take (width u)).reverse
  simp [nextPhase, save] at h₂
  have h₃ := run_restore M (rest (rest u)) (u.take (width u)).reverse
  rw [List.reverse_reverse, List.length_reverse] at h₃
  let hv := M.outputsFun (trim u)
  have h₄ : run M hv.steps
      (liftCfg M (initList M.tm ((trim u).map M.inputAlphabet.invFun))) =
      some (liftCfg M (haltList M.tm ([V (trim u)].map M.outputAlphabet.invFun))) :=
    runLift M hv.steps _ _ hv.evals_in_steps
  rw [halt_eq] at h₄
  have hall := run_trans M (run_trans M (run_trans M h₁ h₂) h₃) h₄
  rw [init_eq]
  refine ⟨_, ?_, hall⟩
  have hvb : hv.steps ≤ M.time.eval u.length :=
    Nat.le_trans hv.steps_le_m (poly_mono M.time (trim_le u))
  have hr : (rest u).length ≤ u.length := by
    rw [rest, List.length_drop]
    exact Nat.sub_le _ _
  have hu := unary_le u
  have hs := unary_le (rest u)
  simp only [timeBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C, List.length_take, width]
  omega

private def flipOutput {α : Type} (e : α ≃ Bool) : α ≃ Bool where
  toFun x := !(e.toFun x)
  invFun x := e.invFun (!x)
  left_inv x := by
    change e.invFun (!(!(e.toFun x))) = x
    rw [Bool.not_not, e.left_inv x]
  right_inv x := by
    change (!(e.toFun (e.invFun (!x)))) = x
    rw [e.right_inv (!x), Bool.not_not]

private noncomputable def verifier :
    TM2ComputableInPolyTime id encodeBool (fun u => !(V (trim u))) where
  tm := machine M
  inputAlphabet := M.inputAlphabet
  outputAlphabet := flipOutput M.outputAlphabet
  time := timeBound M
  outputsFun u :=
    { steps := (exists_steps M u).choose
      evals_in_steps := by
        change run M _ (initList (machine M) (u.map M.inputAlphabet.invFun)) =
          some (haltList (machine M) [M.outputAlphabet.invFun (!(!(V (trim u))))])
        rw [Bool.not_not]
        exact (exists_steps M u).choose_spec.2
      steps_le_m := (exists_steps M u).choose_spec.1 }

end

private theorem alt_dual (V : List Bool → Bool) (bound k : ℕ) (x y : List Bool) :
    ∀ (b : Bool) (t : List Bool),
    Alt (fun u => !(V (trim u))) bound k (!b) (pack x ++ (pack y ++ t)) ↔
      ¬ Alt V bound k b (pack x ++ t) := by
  induction k with
  | zero =>
    intro b t
    rw [Alt, Alt, trim_pack]
    cases V (pack x ++ t) <;> decide
  | succ k ih =>
    intro b t
    cases b
    · change Alt _ _ (k+1) true _ ↔ _
      rw [Alt, Alt]
      constructor
      · rintro ⟨z, hz, h⟩ hAll
        rw [List.append_assoc, List.append_assoc] at h
        exact (ih true (t ++ pack z)).mp h (by rw [← List.append_assoc]; exact hAll z hz)
      · intro h
        apply Classical.byContradiction
        intro hnone
        apply h
        intro z hz
        apply Classical.byContradiction
        intro hn
        apply hnone
        refine ⟨z, hz, ?_⟩
        rw [List.append_assoc, List.append_assoc]
        apply (ih true (t ++ pack z)).mpr
        rw [← List.append_assoc]; exact hn
    · change Alt _ _ (k+1) false _ ↔ _
      rw [Alt, Alt]
      constructor
      · rintro hAll ⟨z, hz, h⟩
        have h' := hAll z hz
        rw [List.append_assoc, List.append_assoc] at h'
        exact (ih false (t ++ pack z)).mp h' (by rw [← List.append_assoc]; exact h)
      · intro h z hz
        rw [List.append_assoc, List.append_assoc]
        apply (ih false (t ++ pack z)).mpr
        intro hn
        exact h ⟨z, hz, by rw [List.append_assoc]; exact hn⟩

end OMA.PHComplement

open OMA.S_ph_infinite OMA.PHComplement

theorem OMA.solution : OMA.R_ph_infinite_R1.H1 := by
  intro k L h
  rcases h with ⟨V, a, b, ⟨M⟩, hV⟩
  refine ⟨fun u => !(V (trim u)), a, b, ⟨verifier M⟩, ?_⟩
  intro x
  let n := (a + 1) * (x.length + 1) ^ b
  have dual (y : List Bool) :
      Alt (fun u => !(V (trim u))) n k false (pack x ++ pack y) ↔ L x := by
    have d := alt_dual V n k x y true []
    simp only [List.append_nil, Bool.not_true] at d
    rw [d, ← hV x, Classical.not_not]
  rw [Alt]
  constructor
  · intro hx
    exact ⟨List.replicate n false, List.length_replicate, (dual _).mpr hx⟩
  · rintro ⟨y, _, hy⟩
    exact (dual y).mp hy
