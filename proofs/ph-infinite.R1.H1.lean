import OMAReductions.R_ph_infinite_R1

/-
Proof of `OMA.R_ph_infinite_R1.H1` (`Π_k^p ⊆ Σ_{k+1}^p` for all `k : ℕ`).

Given `InSigma k (fun x => ¬ L x)` witnessed by a polynomial-time `FinTM2` verifier `c` for `V`
and witness-length parameters `a, b`, we prove `InSigma (k + 1) L` in three self-contained steps:
1. De Morgan duality on `Alt`: `¬ Alt V B k true acc ↔ Alt (fun z => !V z) B k false acc`.
2. Pure function `stripSecondPack : List Bool → List Bool` (modeled in six linear passes) with
   `stripSecondPack (pack x ++ pack y ++ rest) = pack x ++ rest` and
   `(stripSecondPack s).length ≤ s.length`.
3. Explicit `FinTM2` preprocessor extending `c.tm` with two auxiliary `Bool` stacks (`buf`, `cnt`)
   and six preprocessor labels that compute `stripSecondPack` on the input stack in at most
   `6 * s.length + 6` steps, then hand control to `c.tm` unchanged, and negate the single output
   bit via `outputAlphabet.trans boolNotEquiv` (zero extra steps). Prepending a dummy existential
   witness `y₀` of length `B = (a + 1) * (|x| + 1) ^ b` yields `InSigma (k + 1) L`.
-/

open OMA.S_ph_infinite Turing StateTransition

/-! ### 1. Pure specification of `stripSecondPack` -/

private def p1LenFn : List Bool → List Bool → ℕ → List Bool × List Bool × ℕ
  | [], buf, cnt => ([], buf, cnt)
  | true :: inp, buf, cnt => p1LenFn inp (true :: buf) (cnt + 1)
  | false :: inp, buf, cnt => (inp, false :: buf, cnt)

private def p1BodyFn : List Bool → List Bool → ℕ → List Bool × List Bool
  | inp, buf, 0 => (inp, buf)
  | [], buf, cnt + 1 => p1BodyFn [] buf cnt
  | b :: inp, buf, cnt + 1 => p1BodyFn inp (b :: buf) cnt

private def p2LenFn : List Bool → ℕ → List Bool × ℕ
  | [], cnt => ([], cnt)
  | true :: inp, cnt => p2LenFn inp (cnt + 1)
  | false :: inp, cnt => (inp, cnt)

private def p2BodyFn : List Bool → ℕ → List Bool
  | inp, 0 => inp
  | [], cnt + 1 => p2BodyFn [] cnt
  | _ :: inp, cnt + 1 => p2BodyFn inp cnt

private def stripSecondPack (s : List Bool) : List Bool :=
  let (inp1, buf1, cnt1) := p1LenFn s [] 0
  let (inp2, buf2) := p1BodyFn inp1 buf1 cnt1
  let (inp3, cnt3) := p2LenFn inp2 0
  let inp4 := p2BodyFn inp3 cnt3
  (inp4.reverse ++ buf2).reverse

private lemma p1LenFn_replicate (m : ℕ) (rest buf : List Bool) (cnt : ℕ) :
    p1LenFn (List.replicate m true ++ false :: rest) buf cnt =
      (rest, false :: (List.replicate m true ++ buf), cnt + m) := by
  induction m generalizing buf cnt with
  | zero => simp [p1LenFn]
  | succ m ih =>
      simp only [List.replicate_succ, List.cons_append, p1LenFn]
      rw [ih (true :: buf) (cnt + 1)]
      have hrep : List.replicate m true ++ true :: buf =
          true :: (List.replicate m true ++ buf) := by
        clear ih
        induction m with
        | zero => simp
        | succ k ihk => simp [List.replicate_succ, ihk]
      rw [hrep, show cnt + 1 + m = cnt + (m + 1) by omega]

private lemma p1BodyFn_append (x rest buf : List Bool) :
    p1BodyFn (x ++ rest) buf x.length = (rest, x.reverse ++ buf) := by
  induction x generalizing buf with
  | nil => simp [p1BodyFn]
  | cons b xs ih =>
      simp only [List.cons_append, List.length_cons, p1BodyFn]
      rw [ih (b :: buf)]
      simp [List.reverse_cons]

private lemma p2LenFn_replicate (m : ℕ) (rest : List Bool) (cnt : ℕ) :
    p2LenFn (List.replicate m true ++ false :: rest) cnt = (rest, cnt + m) := by
  induction m generalizing cnt with
  | zero => simp [p2LenFn]
  | succ m ih =>
      simp only [List.replicate_succ, List.cons_append, p2LenFn]
      rw [ih (cnt + 1), show cnt + 1 + m = cnt + (m + 1) by omega]

private lemma p2BodyFn_append (y rest : List Bool) :
    p2BodyFn (y ++ rest) y.length = rest := by
  induction y with
  | nil => simp [p2BodyFn]
  | cons b ys ih =>
      simp only [List.cons_append, List.length_cons, p2BodyFn]
      exact ih

private lemma stripSecondPack_pack (x y rest : List Bool) :
    stripSecondPack (pack x ++ pack y ++ rest) = pack x ++ rest := by
  unfold stripSecondPack
  have h1 : pack x ++ pack y ++ rest =
      List.replicate x.length true ++ false :: (x ++ (pack y ++ rest)) := by
    simp [pack, List.append_assoc]
  rw [h1, p1LenFn_replicate]
  simp only [Nat.zero_add, List.append_nil]
  rw [p1BodyFn_append]
  have h2 : pack y ++ rest = List.replicate y.length true ++ false :: (y ++ rest) := by
    simp [pack, List.append_assoc]
  rw [h2, p2LenFn_replicate]
  simp only [Nat.zero_add]
  rw [p2BodyFn_append]
  have hbuf : x.reverse ++ false :: List.replicate x.length true = (pack x).reverse := by
    simp [pack, List.reverse_append, List.reverse_cons, List.reverse_replicate, List.append_assoc]
  rw [hbuf, List.reverse_append, List.reverse_reverse, List.reverse_reverse]

private lemma p1LenFn_bounds (s buf : List Bool) (cnt : ℕ) :
    let r := p1LenFn s buf cnt
    r.1.length + r.2.1.length ≤ s.length + buf.length ∧
      r.2.2 ≤ s.length + cnt := by
  induction s generalizing buf cnt with
  | nil => simp [p1LenFn]
  | cons b s ih =>
      cases b with
      | false =>
          simp only [p1LenFn, List.length_cons]
          omega
      | true =>
          simp only [p1LenFn]
          have h := ih (true :: buf) (cnt + 1)
          simp only [List.length_cons] at h ⊢
          omega

private lemma p1BodyFn_bounds (inp buf : List Bool) (cnt : ℕ) :
    let r := p1BodyFn inp buf cnt
    r.1.length + r.2.length ≤ inp.length + buf.length := by
  induction cnt generalizing inp buf with
  | zero => simp [p1BodyFn]
  | succ cnt ih =>
      cases inp with
      | nil =>
          simpa [p1BodyFn] using ih [] buf
      | cons b inp =>
          have h := ih inp (b :: buf)
          simp only [p1BodyFn, List.length_cons] at h ⊢
          omega

private lemma p2LenFn_bounds (inp : List Bool) (cnt : ℕ) :
    let r := p2LenFn inp cnt
    r.1.length ≤ inp.length ∧ r.2 ≤ inp.length + cnt := by
  induction inp generalizing cnt with
  | nil => simp [p2LenFn]
  | cons b inp ih =>
      cases b with
      | false =>
          simp only [p2LenFn, List.length_cons]
          omega
      | true =>
          have h := ih (cnt + 1)
          simp only [p2LenFn, List.length_cons] at h ⊢
          omega

private lemma p2BodyFn_bounds (inp : List Bool) (cnt : ℕ) :
    (p2BodyFn inp cnt).length ≤ inp.length := by
  induction cnt generalizing inp with
  | zero => simp [p2BodyFn]
  | succ cnt ih =>
      cases inp with
      | nil => simpa [p2BodyFn] using ih []
      | cons b inp =>
          have h := ih inp
          simp only [p2BodyFn, List.length_cons] at h ⊢
          omega

private lemma stripSecondPack_length_le (s : List Bool) :
    (stripSecondPack s).length ≤ s.length := by
  unfold stripSecondPack
  have h1 := p1LenFn_bounds s [] 0
  rcases h1eq : p1LenFn s [] 0 with ⟨inp1, buf1, cnt1⟩
  rw [h1eq] at h1
  have h2 := p1BodyFn_bounds inp1 buf1 cnt1
  rcases h2eq : p1BodyFn inp1 buf1 cnt1 with ⟨inp2, buf2⟩
  rw [h2eq] at h2
  have h3 := p2LenFn_bounds inp2 0
  rcases h3eq : p2LenFn inp2 0 with ⟨inp3, cnt3⟩
  rw [h3eq] at h3
  have h4 := p2BodyFn_bounds inp3 cnt3
  simp only [h1eq, h2eq, h3eq, List.length_reverse, List.length_append, List.length_nil,
    Nat.add_zero] at h1 h2 h3 h4 ⊢
  omega

/-! ### 2. `Alt` De Morgan duality and dummy-witness insertion -/

private lemma alt_not_iff (V : List Bool → Bool) (B : ℕ) :
    ∀ (k : ℕ) (ex : Bool) (acc : List Bool),
      ¬ Alt V B k ex acc ↔ Alt (fun z => !V z) B k (!ex) acc := by
  intro k
  induction k with
  | zero =>
      intro ex acc
      cases ex <;> simp [Alt]
  | succ k ih =>
      intro ex acc
      cases ex with
      | true =>
          simp only [Alt, Bool.not_true, not_exists, not_and]
          constructor
          · intro h y hy
            exact (ih false (acc ++ pack y)).mp (h y hy)
          · intro h y hy
            exact (ih false (acc ++ pack y)).mpr (h y hy)
      | false =>
          simp only [Alt, Bool.not_false, not_forall]
          constructor
          · rintro ⟨y, hy, hn⟩
            exact ⟨y, hy, (ih true (acc ++ pack y)).mp hn⟩
          · rintro ⟨y, hy, halt⟩
            exact ⟨y, hy, (ih true (acc ++ pack y)).mpr halt⟩

private lemma alt_stripSecondPack (V : List Bool → Bool) (B : ℕ) :
    ∀ (k : ℕ) (ex : Bool) (x y rest : List Bool),
      Alt (fun z => !V (stripSecondPack z)) B k ex (pack x ++ pack y ++ rest) ↔
        Alt (fun z => !V z) B k ex (pack x ++ rest) := by
  intro k
  induction k with
  | zero =>
      intro ex x y rest
      cases ex <;> simp [Alt, ← List.append_assoc, stripSecondPack_pack]
  | succ k ih =>
      intro ex x y rest
      cases ex with
      | true =>
          simp only [Alt, List.append_assoc]
          refine exists_congr (fun w => and_congr_right (fun _ => ?_))
          simpa [List.append_assoc] using ih false x y (rest ++ pack w)
      | false =>
          simp only [Alt, List.append_assoc]
          refine forall_congr' (fun w => imp_congr_right (fun _ => ?_))
          simpa [List.append_assoc] using ih true x y (rest ++ pack w)

/-! ### 3. Explicit `FinTM2` preprocessor for `stripSecondPack` + output negation -/

private inductive PreLabel
  | p1Len
  | p1Body
  | p2Len
  | p2Body
  | pRest
  | pRev
  deriving DecidableEq

private instance : Fintype PreLabel where
  elems := {.p1Len, .p1Body, .p2Len, .p2Body, .pRest, .pRev}
  complete := fun x => by cases x <;> simp

private def boolNotEquiv : Bool ≃ Bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv := Bool.not_not
  right_inv := Bool.not_not

section PreTM

variable (tm : FinTM2) (eIn : tm.Γ tm.k₀ ≃ Bool)

private abbrev K' := Option (Option tm.K)
private abbrev kBuf : K' tm := none
private abbrev kCnt : K' tm := some none
private abbrev kOrig (k : tm.K) : K' tm := some (some k)

private abbrev Γ' : K' tm → Type
  | none => Bool
  | some none => Bool
  | some (some k) => tm.Γ k

private abbrev Λ' := PreLabel ⊕ tm.Λ
private abbrev σ' := Option Bool × tm.σ

private def liftStmt : TM2.Stmt tm.Γ tm.Λ tm.σ → TM2.Stmt (Γ' tm) (Λ' tm) (σ' tm)
  | .push k f q => .push (kOrig tm k) (fun v => f v.2) (liftStmt q)
  | .peek k f q => .peek (kOrig tm k) (fun v o => (v.1, f v.2 o)) (liftStmt q)
  | .pop k f q => .pop (kOrig tm k) (fun v o => (v.1, f v.2 o)) (liftStmt q)
  | .load f q => .load (fun v => (v.1, f v.2)) (liftStmt q)
  | .branch f q1 q2 => .branch (fun v => f v.2) (liftStmt q1) (liftStmt q2)
  | .goto f => .goto (fun v => .inr (f v.2))
  | .halt => .halt

private def preStmt : PreLabel → TM2.Stmt (Γ' tm) (Λ' tm) (σ' tm)
  | .p1Len =>
      .pop (kOrig tm tm.k₀) (fun v o => (o.map eIn, v.2)) <|
      .branch (fun v => v.1.isSome)
        (.branch (fun v => v.1.getD false)
          (.push (kBuf tm) (fun _ => true) <|
            .push (kCnt tm) (fun _ => true) <|
            .load (fun v => (none, v.2)) <|
            .goto (fun _ => .inl .p1Len))
          (.push (kBuf tm) (fun _ => false) <|
            .load (fun v => (none, v.2)) <|
            .goto (fun _ => .inl .p1Body)))
        (.load (fun v => (none, v.2)) <|
          .goto (fun _ => .inl .p1Body))
  | .p1Body =>
      .pop (kCnt tm) (fun v o => (o, v.2)) <|
      .branch (fun v => v.1.isSome)
        (.pop (kOrig tm tm.k₀) (fun v o => (o.map eIn, v.2)) <|
          .branch (fun v => v.1.isSome)
            (.push (kBuf tm) (fun v => v.1.getD false) <|
              .load (fun v => (none, v.2)) <|
              .goto (fun _ => .inl .p1Body))
            (.load (fun v => (none, v.2)) <|
              .goto (fun _ => .inl .p1Body)))
        (.load (fun v => (none, v.2)) <|
          .goto (fun _ => .inl .p2Len))
  | .p2Len =>
      .pop (kOrig tm tm.k₀) (fun v o => (o.map eIn, v.2)) <|
      .branch (fun v => v.1.isSome)
        (.branch (fun v => v.1.getD false)
          (.push (kCnt tm) (fun _ => true) <|
            .load (fun v => (none, v.2)) <|
            .goto (fun _ => .inl .p2Len))
          (.load (fun v => (none, v.2)) <|
            .goto (fun _ => .inl .p2Body)))
        (.load (fun v => (none, v.2)) <|
          .goto (fun _ => .inl .p2Body))
  | .p2Body =>
      .pop (kCnt tm) (fun v o => (o, v.2)) <|
      .branch (fun v => v.1.isSome)
        (.pop (kOrig tm tm.k₀) (fun v _ => (none, v.2)) <|
          .goto (fun _ => .inl .p2Body))
        (.load (fun v => (none, v.2)) <|
          .goto (fun _ => .inl .pRest))
  | .pRest =>
      .pop (kOrig tm tm.k₀) (fun v o => (o.map eIn, v.2)) <|
      .branch (fun v => v.1.isSome)
        (.push (kBuf tm) (fun v => v.1.getD false) <|
          .load (fun v => (none, v.2)) <|
          .goto (fun _ => .inl .pRest))
        (.load (fun v => (none, v.2)) <|
          .goto (fun _ => .inl .pRev))
  | .pRev =>
      .pop (kBuf tm) (fun v o => (o, v.2)) <|
      .branch (fun v => v.1.isSome)
        (.push (kOrig tm tm.k₀) (fun v => eIn.symm (v.1.getD false)) <|
          .load (fun v => (none, v.2)) <|
          .goto (fun _ => .inl .pRev))
        (.load (fun v => (none, v.2)) <|
          .goto (fun _ => .inr tm.main))

private def instK' : DecidableEq (K' tm) := by
  letI := tm.kDecidableEq
  infer_instance

private def preTM : FinTM2 where
  K := K' tm
  kDecidableEq := instK' tm
  kFin := by
    letI := tm.kFin
    infer_instance
  k₀ := kOrig tm tm.k₀
  k₁ := kOrig tm tm.k₁
  Γ := Γ' tm
  Λ := Λ' tm
  main := .inl .p1Len
  ΛFin := by
    letI := tm.ΛFin
    infer_instance
  σ := σ' tm
  initialState := (none, tm.initialState)
  σFin := by
    letI := tm.σFin
    infer_instance
  Γk₀Fin := tm.Γk₀Fin
  m
    | .inl lbl => preStmt tm eIn lbl
    | .inr lbl => liftStmt tm (tm.m lbl)

private def embedStk (S : ∀ k : tm.K, List (tm.Γ k)) (buf cnt : List Bool) :
    ∀ k : K' tm, List (Γ' tm k)
  | none => buf
  | some none => cnt
  | some (some k) => S k

private def mkPreCfg (lbl : Option (Λ' tm)) (v : tm.σ)
    (inp buf cnt : List Bool) : (preTM tm eIn).Cfg where
  l := lbl
  var := (none, v)
  stk := embedStk tm (initList tm (inp.map eIn.symm)).stk buf cnt

private lemma initList_stk_k₀ (s : List (tm.Γ tm.k₀)) :
    (initList tm s).stk tm.k₀ = s := by
  simp [initList]

private lemma update_initList_stk_k₀ (s s' : List (tm.Γ tm.k₀)) :
    letI := tm.kDecidableEq
    Function.update (initList tm s).stk tm.k₀ s' = (initList tm s').stk := by
  funext k
  dsimp [initList, Function.update]
  by_cases hk : k = tm.k₀
  · subst hk; simp
  · simp [hk]

private lemma embedStk_update_buf [DecidableEq (K' tm)]
    (S : ∀ k : tm.K, List (tm.Γ k)) (buf cnt buf' : List Bool) :
    Function.update (embedStk tm S buf cnt) (kBuf tm) buf' =
      embedStk tm S buf' cnt := by
  funext k
  cases k with
  | none => exact Function.update_self (kBuf tm) buf' (embedStk tm S buf cnt)
  | some o =>
      cases o with
      | none =>
          have hne : (some none : K' tm) ≠ kBuf tm := by simp [kBuf]
          exact Function.update_of_ne hne buf' (embedStk tm S buf cnt)
      | some k =>
          have hne : (some (some k) : K' tm) ≠ kBuf tm := by simp [kBuf]
          exact Function.update_of_ne hne buf' (embedStk tm S buf cnt)

private lemma embedStk_update_cnt [DecidableEq (K' tm)]
    (S : ∀ k : tm.K, List (tm.Γ k)) (buf cnt cnt' : List Bool) :
    Function.update (embedStk tm S buf cnt) (kCnt tm) cnt' =
      embedStk tm S buf cnt' := by
  funext k
  cases k with
  | none =>
      have hne : (none : K' tm) ≠ kCnt tm := by simp [kCnt]
      exact Function.update_of_ne hne cnt' (embedStk tm S buf cnt)
  | some o =>
      cases o with
      | none => exact Function.update_self (kCnt tm) cnt' (embedStk tm S buf cnt)
      | some k =>
          have hne : (some (some k) : K' tm) ≠ kCnt tm := by simp [kCnt]
          exact Function.update_of_ne hne cnt' (embedStk tm S buf cnt)

private lemma embedStk_update_orig [DecidableEq (K' tm)] [DecidableEq tm.K]
    (S : ∀ k : tm.K, List (tm.Γ k)) (buf cnt : List Bool)
    (k : tm.K) (val : List (tm.Γ k)) :
    Function.update (embedStk tm S buf cnt) (kOrig tm k) val =
      embedStk tm (Function.update S k val) buf cnt := by
  funext k'
  cases k' with
  | none =>
      have hne : (none : K' tm) ≠ kOrig tm k := by simp [kOrig]
      exact Function.update_of_ne hne val (embedStk tm S buf cnt)
  | some o =>
      cases o with
      | none =>
          have hne : (some none : K' tm) ≠ kOrig tm k := by simp [kOrig]
          exact Function.update_of_ne hne val (embedStk tm S buf cnt)
      | some k' =>
          by_cases hk : k' = k
          · subst hk
            rw [Function.update_self]
            simp [embedStk, Function.update_self]
          · have hne : kOrig tm k' ≠ kOrig tm k := by
              intro h; exact hk (Option.some.inj (Option.some.inj h))
            rw [Function.update_of_ne hne]
            simp [embedStk, Function.update_of_ne hk]

private lemma embedStk_update_inp [DecidableEq (K' tm)]
    (buf cnt : List Bool) (s s' : List (tm.Γ tm.k₀)) :
    Function.update
      (embedStk tm (initList tm s).stk buf cnt)
      (kOrig tm tm.k₀) s' =
    embedStk tm (initList tm s').stk buf cnt := by
  letI := tm.kDecidableEq
  rw [embedStk_update_orig, update_initList_stk_k₀]

private lemma stepAux_liftStmt [DecidableEq (K' tm)] [DecidableEq tm.K]
    (q : TM2.Stmt tm.Γ tm.Λ tm.σ) (reg : Option Bool) (v : tm.σ)
    (S : ∀ k : tm.K, List (tm.Γ k)) :
    TM2.stepAux (liftStmt tm q) (reg, v) (embedStk tm S [] []) =
      let c := TM2.stepAux q v S
      ⟨c.l.map Sum.inr, (reg, c.var), embedStk tm c.stk [] []⟩ := by
  induction q generalizing v S with
  | push k f q ih =>
      simp only [liftStmt, TM2.stepAux, embedStk_update_orig]
      exact ih v (Function.update S k (f v :: S k))
  | peek k f q ih =>
      simp only [liftStmt, TM2.stepAux, embedStk]
      exact ih (f v (S k).head?) S
  | pop k f q ih =>
      simp only [liftStmt, TM2.stepAux, embedStk, embedStk_update_orig]
      exact ih (f v (S k).head?) (Function.update S k (S k).tail)
  | load f q ih =>
      simp only [liftStmt, TM2.stepAux]
      exact ih (f v) S
  | branch f q1 q2 ih1 ih2 =>
      simp only [liftStmt, TM2.stepAux]
      cases f v <;> simp [ih1, ih2]
  | goto f =>
      simp [liftStmt, TM2.stepAux]
  | halt =>
      simp [liftStmt, TM2.stepAux]

private def liftCfg (c : tm.Cfg) : (preTM tm eIn).Cfg :=
  ⟨c.l.map Sum.inr, (none, c.var), embedStk tm c.stk [] []⟩

private lemma preTM_step_inr (lbl : tm.Λ) (v : tm.σ) (S : ∀ k, List (tm.Γ k)) :
    (preTM tm eIn).step (liftCfg tm eIn ⟨some lbl, v, S⟩) =
      some (@TM2.stepAux (K' tm) (Γ' tm) (Λ' tm) (σ' tm) (instK' tm)
        (liftStmt tm (tm.m lbl)) (none, v) (embedStk tm S [] [])) := rfl

private lemma step_liftCfg (c : tm.Cfg) :
    (preTM tm eIn).step (liftCfg tm eIn c) = (tm.step c).map (liftCfg tm eIn) := by
  cases c with
  | mk l v S =>
      cases l with
      | none => rfl
      | some lbl =>
          letI : DecidableEq (K' tm) := instK' tm
          letI : DecidableEq tm.K := tm.kDecidableEq
          rw [preTM_step_inr, stepAux_liftStmt]
          rfl

private lemma iterate_step_liftCfg (n : ℕ) (c : tm.Cfg) :
    ((flip bind (preTM tm eIn).step)^[n]) (some (liftCfg tm eIn c)) =
      (((flip bind tm.step)^[n]) (some c)).map (liftCfg tm eIn) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
      simp only [Function.iterate_succ_apply, flip, Option.bind_eq_bind, Option.bind_some,
        step_liftCfg]
      cases h : tm.step c with
      | none =>
          simp only [Option.map_none]
          clear ih h
          induction n with
          | zero => rfl
          | succ n ihn =>
              rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
              exact ihn
      | some c' =>
          simpa using ih c'

private def evalsTo_liftCfg {s : List (tm.Γ tm.k₀)} {out : List (tm.Γ tm.k₁)} {m : ℕ}
    (h : TM2OutputsInTime tm s (some out) m) :
    EvalsToInTime (preTM tm eIn).step
      (liftCfg tm eIn (initList tm s))
      (some (haltList (preTM tm eIn) out)) m :=
  ⟨⟨h.steps, by
    have h1 := iterate_step_liftCfg tm eIn h.steps (initList tm s)
    rw [h.evals_in_steps] at h1
    simp only [Option.map_some] at h1
    rw [h1]
    congr 1
    dsimp [liftCfg, haltList, preTM]
    congr 1
    funext k
    cases k with
    | none =>
        have hne : (none : K' tm) ≠ kOrig tm tm.k₁ := by simp [kOrig]
        simp [embedStk, hne]
    | some o =>
        cases o with
        | none =>
            have hne : (some none : K' tm) ≠ kOrig tm tm.k₁ := by simp [kOrig]
            simp [embedStk, hne]
        | some k =>
            by_cases hk : k = tm.k₁
            · subst hk
              have hL : embedStk tm (haltList tm out).stk [] [] (some (some tm.k₁)) = out := by
                simp [embedStk, haltList]
              have hR : (haltList (preTM tm eIn) out).stk (preTM tm eIn).k₁ = out := by
                simp [haltList]; rfl
              exact hL.trans hR.symm
            · have hne : kOrig tm k ≠ kOrig tm tm.k₁ := by
                intro heq; exact hk (Option.some.inj (Option.some.inj heq))
              simp [embedStk, kOrig, hk, hne]⟩, h.steps_le_m⟩

/-! #### Exact step-by-step evaluation of the 6 preprocessor phases -/

private def eval_step_one {a b : (preTM tm eIn).Cfg}
    (h : (preTM tm eIn).step a = some b) :
    EvalsToInTime (preTM tm eIn).step a (some b) 1 :=
  ⟨⟨1, h⟩, le_refl 1⟩

private def evals_mono {a : (preTM tm eIn).Cfg} {b : Option (preTM tm eIn).Cfg} {m₁ m₂ : ℕ}
    (h : EvalsToInTime (preTM tm eIn).step a b m₁) (hle : m₁ ≤ m₂) :
    EvalsToInTime (preTM tm eIn).step a b m₂ :=
  ⟨h.toEvalsTo, le_trans h.steps_le_m hle⟩

private lemma preTM_step_inl (lbl : PreLabel) (v : tm.σ) (inp buf cnt : List Bool) :
    (preTM tm eIn).step (mkPreCfg tm eIn (some (.inl lbl)) v inp buf cnt) =
      some (@TM2.stepAux (K' tm) (Γ' tm) (Λ' tm) (σ' tm)
        (instK' tm)
        (preStmt tm eIn lbl) (none, v)
        (embedStk tm (initList tm (inp.map eIn.symm)).stk buf cnt)) := rfl

private def eval_p1Len : ∀ (inp buf : List Bool) (cnt : ℕ) (v : tm.σ),
    EvalsToInTime (preTM tm eIn).step
      (mkPreCfg tm eIn (some (.inl .p1Len)) v inp buf (List.replicate cnt true))
      (some (mkPreCfg tm eIn (some (.inl .p1Body)) v
        (p1LenFn inp buf cnt).1 (p1LenFn inp buf cnt).2.1 (List.replicate (p1LenFn inp buf cnt).2.2 true)))
      (inp.length + 1)
  | [], buf, cnt, v =>
      eval_step_one tm eIn (by
        rw [preTM_step_inl]
        dsimp only [preStmt, TM2.stepAux, embedStk, mkPreCfg, p1LenFn]
        simp [initList_stk_k₀, embedStk_update_inp]; rfl)
  | false :: inp, buf, cnt, v =>
      evals_mono tm eIn (eval_step_one tm eIn (by
        have hstep : (preTM tm eIn).step
            (mkPreCfg tm eIn (some (.inl .p1Len)) v (false :: inp) buf (List.replicate cnt true)) =
            some (mkPreCfg tm eIn (some (.inl .p1Body)) v inp (false :: buf) (List.replicate cnt true)) := by
          rw [preTM_step_inl]
          dsimp only [preStmt, TM2.stepAux, embedStk, mkPreCfg]
          simp [initList_stk_k₀, embedStk_update_inp, embedStk_update_buf, embedStk]; rfl
        simpa [p1LenFn] using hstep)) (by simp)
  | true :: inp, buf, cnt, v =>
      let hstep : (preTM tm eIn).step
          (mkPreCfg tm eIn (some (.inl .p1Len)) v (true :: inp) buf (List.replicate cnt true)) =
          some (mkPreCfg tm eIn (some (.inl .p1Len)) v inp (true :: buf) (List.replicate (cnt + 1) true)) := by
        rw [preTM_step_inl]
        dsimp only [preStmt, TM2.stepAux, embedStk, mkPreCfg]
        simp [initList_stk_k₀, List.replicate_succ, embedStk_update_inp, embedStk_update_buf,
          embedStk_update_cnt, embedStk]; rfl
      evals_mono tm eIn
        (EvalsToInTime.trans _ _ _ _ _ _ (eval_step_one tm eIn hstep)
          (eval_p1Len inp (true :: buf) (cnt + 1) v))
        (by simp only [List.length_cons]; omega)

private def eval_p1Body : ∀ (cnt : ℕ) (inp buf : List Bool) (v : tm.σ),
    EvalsToInTime (preTM tm eIn).step
      (mkPreCfg tm eIn (some (.inl .p1Body)) v inp buf (List.replicate cnt true))
      (some (mkPreCfg tm eIn (some (.inl .p2Len)) v
        (p1BodyFn inp buf cnt).1 (p1BodyFn inp buf cnt).2 []))
      (cnt + 1)
  | 0, inp, buf, v =>
      eval_step_one tm eIn (by
        rw [preTM_step_inl]
        dsimp only [preStmt, TM2.stepAux, embedStk, mkPreCfg, p1BodyFn]
        simp [embedStk_update_cnt]; rfl)
  | cnt + 1, [], buf, v =>
      let hstep : (preTM tm eIn).step
          (mkPreCfg tm eIn (some (.inl .p1Body)) v [] buf (List.replicate (cnt + 1) true)) =
          some (mkPreCfg tm eIn (some (.inl .p1Body)) v [] buf (List.replicate cnt true)) := by
        rw [preTM_step_inl]
        dsimp only [preStmt, TM2.stepAux, embedStk, mkPreCfg]
        simp [List.replicate_succ, embedStk_update_cnt, embedStk, initList_stk_k₀,
          embedStk_update_inp]; rfl
      evals_mono tm eIn
        (EvalsToInTime.trans _ _ _ _ _ _ (eval_step_one tm eIn hstep)
          (eval_p1Body cnt [] buf v))
        (by omega)
  | cnt + 1, b :: inp, buf, v =>
      let hstep : (preTM tm eIn).step
          (mkPreCfg tm eIn (some (.inl .p1Body)) v (b :: inp) buf (List.replicate (cnt + 1) true)) =
          some (mkPreCfg tm eIn (some (.inl .p1Body)) v inp (b :: buf) (List.replicate cnt true)) := by
        rw [preTM_step_inl]
        dsimp only [preStmt, TM2.stepAux, embedStk, mkPreCfg]
        simp [List.replicate_succ, embedStk_update_cnt, embedStk, initList_stk_k₀,
          embedStk_update_inp, embedStk_update_buf]; rfl
      evals_mono tm eIn
        (EvalsToInTime.trans _ _ _ _ _ _ (eval_step_one tm eIn hstep)
          (eval_p1Body cnt inp (b :: buf) v))
        (by omega)

private def eval_p2Len : ∀ (inp buf : List Bool) (cnt : ℕ) (v : tm.σ),
    EvalsToInTime (preTM tm eIn).step
      (mkPreCfg tm eIn (some (.inl .p2Len)) v inp buf (List.replicate cnt true))
      (some (mkPreCfg tm eIn (some (.inl .p2Body)) v
        (p2LenFn inp cnt).1 buf (List.replicate (p2LenFn inp cnt).2 true)))
      (inp.length + 1)
  | [], buf, cnt, v =>
      eval_step_one tm eIn (by
        rw [preTM_step_inl]
        dsimp only [preStmt, TM2.stepAux, embedStk, mkPreCfg, p2LenFn]
        simp [initList_stk_k₀, embedStk_update_inp]; rfl)
  | false :: inp, buf, cnt, v =>
      evals_mono tm eIn (eval_step_one tm eIn (by
        have hstep : (preTM tm eIn).step
            (mkPreCfg tm eIn (some (.inl .p2Len)) v (false :: inp) buf (List.replicate cnt true)) =
            some (mkPreCfg tm eIn (some (.inl .p2Body)) v inp buf (List.replicate cnt true)) := by
          rw [preTM_step_inl]
          dsimp only [preStmt, TM2.stepAux, embedStk, mkPreCfg]
          simp [initList_stk_k₀, embedStk_update_inp]; rfl
        simpa [p2LenFn] using hstep)) (by simp)
  | true :: inp, buf, cnt, v =>
      let hstep : (preTM tm eIn).step
          (mkPreCfg tm eIn (some (.inl .p2Len)) v (true :: inp) buf (List.replicate cnt true)) =
          some (mkPreCfg tm eIn (some (.inl .p2Len)) v inp buf (List.replicate (cnt + 1) true)) := by
        rw [preTM_step_inl]
        dsimp only [preStmt, TM2.stepAux, embedStk, mkPreCfg]
        simp [initList_stk_k₀, List.replicate_succ, embedStk_update_inp, embedStk_update_cnt,
          embedStk]; rfl
      evals_mono tm eIn
        (EvalsToInTime.trans _ _ _ _ _ _ (eval_step_one tm eIn hstep)
          (eval_p2Len inp buf (cnt + 1) v))
        (by simp only [List.length_cons]; omega)

private def eval_p2Body : ∀ (cnt : ℕ) (inp buf : List Bool) (v : tm.σ),
    EvalsToInTime (preTM tm eIn).step
      (mkPreCfg tm eIn (some (.inl .p2Body)) v inp buf (List.replicate cnt true))
      (some (mkPreCfg tm eIn (some (.inl .pRest)) v (p2BodyFn inp cnt) buf []))
      (cnt + 1)
  | 0, inp, buf, v =>
      eval_step_one tm eIn (by
        rw [preTM_step_inl]
        dsimp only [preStmt, TM2.stepAux, embedStk, mkPreCfg, p2BodyFn]
        simp [embedStk_update_cnt]; rfl)
  | cnt + 1, [], buf, v =>
      let hstep : (preTM tm eIn).step
          (mkPreCfg tm eIn (some (.inl .p2Body)) v [] buf (List.replicate (cnt + 1) true)) =
          some (mkPreCfg tm eIn (some (.inl .p2Body)) v [] buf (List.replicate cnt true)) := by
        rw [preTM_step_inl]
        dsimp only [preStmt, TM2.stepAux, embedStk, mkPreCfg]
        simp [List.replicate_succ, embedStk_update_cnt, embedStk, initList_stk_k₀,
          embedStk_update_inp]; rfl
      evals_mono tm eIn
        (EvalsToInTime.trans _ _ _ _ _ _ (eval_step_one tm eIn hstep)
          (eval_p2Body cnt [] buf v))
        (by omega)
  | cnt + 1, b :: inp, buf, v =>
      let hstep : (preTM tm eIn).step
          (mkPreCfg tm eIn (some (.inl .p2Body)) v (b :: inp) buf (List.replicate (cnt + 1) true)) =
          some (mkPreCfg tm eIn (some (.inl .p2Body)) v inp buf (List.replicate cnt true)) := by
        rw [preTM_step_inl]
        dsimp only [preStmt, TM2.stepAux, embedStk, mkPreCfg]
        simp [List.replicate_succ, embedStk_update_cnt, embedStk, initList_stk_k₀,
          embedStk_update_inp]; rfl
      evals_mono tm eIn
        (EvalsToInTime.trans _ _ _ _ _ _ (eval_step_one tm eIn hstep)
          (eval_p2Body cnt inp buf v))
        (by omega)

private def eval_pRest : ∀ (inp buf : List Bool) (v : tm.σ),
    EvalsToInTime (preTM tm eIn).step
      (mkPreCfg tm eIn (some (.inl .pRest)) v inp buf [])
      (some (mkPreCfg tm eIn (some (.inl .pRev)) v [] (inp.reverse ++ buf) []))
      (inp.length + 1)
  | [], buf, v =>
      eval_step_one tm eIn (by
        rw [preTM_step_inl]
        dsimp only [preStmt, TM2.stepAux, embedStk, mkPreCfg]
        simp [initList_stk_k₀, embedStk_update_inp]; rfl)
  | b :: inp, buf, v =>
      let hstep : (preTM tm eIn).step
          (mkPreCfg tm eIn (some (.inl .pRest)) v (b :: inp) buf []) =
          some (mkPreCfg tm eIn (some (.inl .pRest)) v inp (b :: buf) []) := by
        rw [preTM_step_inl]
        dsimp only [preStmt, TM2.stepAux, embedStk, mkPreCfg]
        simp [initList_stk_k₀, embedStk_update_inp, embedStk_update_buf, embedStk]; rfl
      let hrest := eval_pRest inp (b :: buf) v
      have hrev : inp.reverse ++ b :: buf = (b :: inp).reverse ++ buf := by
        simp [List.reverse_cons]
      evals_mono tm eIn
        (EvalsToInTime.trans _ _ _ _ _ _ (eval_step_one tm eIn hstep) (hrev ▸ hrest))
        (by simp only [List.length_cons]; omega)

private def eval_pRev : ∀ (buf inp : List Bool) (v : tm.σ),
    EvalsToInTime (preTM tm eIn).step
      (mkPreCfg tm eIn (some (.inl .pRev)) v inp buf [])
      (some (mkPreCfg tm eIn (some (.inr tm.main)) v (buf.reverse ++ inp) [] []))
      (buf.length + 1)
  | [], inp, v =>
      eval_step_one tm eIn (by
        rw [preTM_step_inl]
        dsimp only [preStmt, TM2.stepAux, embedStk, mkPreCfg]
        simp [embedStk_update_buf]; rfl)
  | b :: buf, inp, v =>
      let hstep : (preTM tm eIn).step
          (mkPreCfg tm eIn (some (.inl .pRev)) v inp (b :: buf) []) =
          some (mkPreCfg tm eIn (some (.inl .pRev)) v (b :: inp) buf []) := by
        rw [preTM_step_inl]
        dsimp only [preStmt, TM2.stepAux, embedStk, mkPreCfg]
        simp [embedStk_update_buf, embedStk, initList_stk_k₀, embedStk_update_inp]; rfl
      let hrest := eval_pRev buf (b :: inp) v
      have hrev : buf.reverse ++ b :: inp = (b :: buf).reverse ++ inp := by
        simp [List.reverse_cons]
      evals_mono tm eIn
        (EvalsToInTime.trans _ _ _ _ _ _ (eval_step_one tm eIn hstep) (hrev ▸ hrest))
        (by simp only [List.length_cons]; omega)

private lemma mkPreCfg_init_eq (s : List Bool) :
    initList (preTM tm eIn) (s.map eIn.symm) =
      mkPreCfg tm eIn (some (.inl .p1Len)) tm.initialState s [] [] := by
  dsimp [initList, mkPreCfg, preTM]
  congr 1
  funext k
  cases k with
  | none =>
      have hne : (none : K' tm) ≠ kOrig tm tm.k₀ := by simp [kOrig]
      simp [embedStk, hne]
  | some o =>
      cases o with
      | none =>
          have hne : (some none : K' tm) ≠ kOrig tm tm.k₀ := by simp [kOrig]
          simp [embedStk, hne]
      | some k =>
          by_cases hk : k = tm.k₀
          · subst hk
            simp [embedStk, kOrig]
          · have hne : kOrig tm k ≠ kOrig tm tm.k₀ := by
              intro heq; exact hk (Option.some.inj (Option.some.inj heq))
            simp [embedStk, kOrig, hk, hne]

private lemma mkPreCfg_handoff_eq (s : List Bool) :
    mkPreCfg tm eIn (some (.inr tm.main)) tm.initialState s [] [] =
      liftCfg tm eIn (initList tm (s.map eIn.symm)) := rfl

private def eval_pre_total (s : List Bool) :
    EvalsToInTime (preTM tm eIn).step
      (initList (preTM tm eIn) (s.map eIn.symm))
      (some (liftCfg tm eIn (initList tm ((stripSecondPack s).map eIn.symm))))
      (6 * s.length + 6) := by
  rw [mkPreCfg_init_eq]
  have hb1 := p1LenFn_bounds s [] 0
  set r1 := p1LenFn s [] 0
  have hb2 := p1BodyFn_bounds r1.1 r1.2.1 r1.2.2
  set r2 := p1BodyFn r1.1 r1.2.1 r1.2.2
  have hb3 := p2LenFn_bounds r2.1 0
  set r3 := p2LenFn r2.1 0
  have hb4 := p2BodyFn_bounds r3.1 r3.2
  set inp4 := p2BodyFn r3.1 r3.2
  let he1 := eval_p1Len tm eIn s [] 0 tm.initialState
  let he2 := eval_p1Body tm eIn r1.2.2 r1.1 r1.2.1 tm.initialState
  let he3 := eval_p2Len tm eIn r2.1 r2.2 0 tm.initialState
  let he4 := eval_p2Body tm eIn r3.2 r3.1 r2.2 tm.initialState
  let he5 := eval_pRest tm eIn inp4 r2.2 tm.initialState
  let he6 := eval_pRev tm eIn (inp4.reverse ++ r2.2) [] tm.initialState
  let h12 := EvalsToInTime.trans _ _ _ _ _ _ he1 he2
  let h123 := EvalsToInTime.trans _ _ _ _ _ _ h12 he3
  let h1234 := EvalsToInTime.trans _ _ _ _ _ _ h123 he4
  let h12345 := EvalsToInTime.trans _ _ _ _ _ _ h1234 he5
  let h123456 := EvalsToInTime.trans _ _ _ _ _ _ h12345 he6
  have hstrip : (inp4.reverse ++ r2.2).reverse ++ [] = stripSecondPack s := by
    simp [stripSecondPack, r1, r2, r3, inp4]
  rw [hstrip, mkPreCfg_handoff_eq] at h123456
  refine evals_mono tm eIn h123456 ?_
  simp only [List.length_append, List.length_reverse, List.length_nil, Nat.add_zero] at hb1 hb2 hb3 hb4 ⊢
  omega

end PreTM

private lemma poly_eval_mono (P : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    P.eval a ≤ P.eval b := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
      simp only [Polynomial.eval_add]
      exact Nat.add_le_add ihp ihq
  | monomial n c =>
      simp only [Polynomial.eval_monomial]
      exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

private noncomputable def compStripNot {V : List Bool → Bool}
    (c : TM2ComputableInPolyTime id Computability.encodeBool V) :
    TM2ComputableInPolyTime id Computability.encodeBool (fun z => !V (stripSecondPack z)) where
  tm := preTM c.tm c.inputAlphabet
  inputAlphabet := c.inputAlphabet
  outputAlphabet := c.outputAlphabet.trans boolNotEquiv
  time := c.time + Polynomial.C 6 * Polynomial.X + Polynomial.C 6
  outputsFun s := by
    let hpre := eval_pre_total c.tm c.inputAlphabet s
    let hrun := evalsTo_liftCfg c.tm c.inputAlphabet (c.outputsFun (stripSecondPack s))
    let hcomb := EvalsToInTime.trans _ _ _ _ _ _ hpre hrun
    have hout :
        List.map (c.outputAlphabet.trans boolNotEquiv).invFun
          (Computability.encodeBool (!V (stripSecondPack s))) =
        List.map c.outputAlphabet.invFun
          (Computability.encodeBool (V (stripSecondPack s))) := by
      simp [Computability.encodeBool, boolNotEquiv, Equiv.trans]
    have hbound :
        Polynomial.eval (stripSecondPack s).length c.time + (6 * s.length + 6) ≤
        Polynomial.eval s.length (c.time + Polynomial.C 6 * Polynomial.X + Polynomial.C 6) := by
      have hmono := poly_eval_mono c.time (stripSecondPack_length_le s)
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega
    let hfinal := evals_mono c.tm c.inputAlphabet hcomb hbound
    exact hout ▸ hfinal

theorem OMA.solution : OMA.R_ph_infinite_R1.H1 := by
  intro k L hpi
  rcases hpi with ⟨V, a, b, ⟨c⟩, hspec⟩
  refine ⟨fun z => !V (stripSecondPack z), a, b, ⟨compStripNot c⟩, fun x => ?_⟩
  set B : ℕ := (a + 1) * (x.length + 1) ^ b
  have hx : ¬ L x ↔ Alt V B k true (pack x) := hspec x
  have hL : L x ↔ Alt (fun z => !V z) B k false (pack x) := by
    have h1 : L x ↔ ¬ (¬ L x) := by simp
    rw [h1, hx]
    exact alt_not_iff V B k true (pack x)
  rw [hL]
  simp only [Alt]
  constructor
  · intro halt
    refine ⟨List.replicate B false, List.length_replicate, ?_⟩
    have h := (alt_stripSecondPack V B k false x (List.replicate B false) []).mpr
      (by simpa using halt)
    simpa using h
  · rintro ⟨y, _, halt⟩
    have h := (alt_stripSecondPack V B k false x y []).mp
      (by simpa using halt)
    simpa using h
