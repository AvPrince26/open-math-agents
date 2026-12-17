import OMAStatements.S_mo_468506
import Mathlib.Tactic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv

open OMA.S_mo_468506
open scoped BigOperators
namespace OMA.Mo468506Proof
universe u
variable {A : Type u} [CommRing A]

lemma op_add (n : ℕ) {f g : A → A} (hf : IsDiffOp n f) (hg : IsDiffOp n g) :
    IsDiffOp n (fun b => f b + g b) := by
  induction n generalizing f g with
  | zero => intro a b; simp only [hf a b, hg a b, mul_add]
  | succ n ih =>
    intro a
    convert ih (hf a) (hg a) using 1
    funext b
    ring

lemma op_scale (n : ℕ) (c : A) {f : A → A} (hf : IsDiffOp n f) :
    IsDiffOp n (fun b => c * f b) := by
  induction n generalizing f with
  | zero =>
    intro a b
    change c * f (a*b) = a * (c * f b)
    rw [hf a b]
    ring
  | succ n ih =>
    intro a
    convert ih (hf a) using 1
    funext b
    ring

lemma op_raise (n : ℕ) {f : A → A} (hf : IsDiffOp n f) : IsDiffOp (n+1) f := by
  induction n generalizing f with
  | zero => intro a b c; simp only [hf a, sub_self, mul_zero]
  | succ n ih => exact fun a => ih (hf a)

lemma op_mono {m n : ℕ} (h : m ≤ n) {f : A → A} (hf : IsDiffOp m f) : IsDiffOp n f := by
  induction h with
  | refl => exact hf
  | step _ ih => exact op_raise _ ih

lemma op_zero (n : ℕ) : IsDiffOp n (fun _ : A => 0) :=
  op_mono (Nat.zero_le n) (f := fun _ : A => 0) (by intro a b; simp)

lemma op_sum (n : ℕ) (s : Finset ℕ) (f : ℕ → A → A)
    (h : ∀ i ∈ s, IsDiffOp n (f i)) : IsDiffOp n (fun b => ∑ i ∈ s, f i b) := by
  induction s using Finset.induction_on with
  | empty => simpa using (op_zero n : IsDiffOp n (fun _ : A => 0))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact op_add n (h i (Finset.mem_insert_self _ _)) (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

@[local simp] lemma eval_add (k : ℕ) (s : Fin k → Bool) (x y : IterDual A k) :
    evalMask k s (iterAdd k x y) = evalMask k s x + evalMask k s y := by
  induction k with
  | zero => rfl
  | succ k ih => by_cases h : s 0 = true <;> simp [evalMask, iterAdd, h, ih]

@[local simp] lemma eval_false {k : ℕ} (t : Fin k → Bool) (x : IterDual A (k+1)) :
    evalMask (k+1) (Fin.cons false t) x = evalMask k t x.1 := by
  simp [evalMask]

@[local simp] lemma eval_true {k : ℕ} (t : Fin k → Bool) (x : IterDual A (k+1)) :
    evalMask (k+1) (Fin.cons true t) x = evalMask k t x.2 := by
  simp [evalMask]

lemma mul_bound (k n : ℕ) (s : Fin k → Bool) (x : IterDual A k) (f : A → IterDual A k)
    (h : ∀ t, maskWeight k t ≤ maskWeight k s → IsDiffOp n (fun b => evalMask k t (f b))) :
    IsDiffOp n (fun b => evalMask k s (iterMul k x (f b))) := by
  induction k with
  | zero => exact op_scale n x (h s le_rfl)
  | succ k ih =>
    let t : Fin k → Bool := fun i => s i.succ
    by_cases hs : s 0 = true
    · simp only [evalMask, iterMul, hs, if_true, eval_add]
      apply op_add n
      · apply ih t x.1 (fun b => (f b).2)
        intro r hr
        simpa using h (Fin.cons true r) (by simpa [maskWeight, hs, t] using Nat.add_le_add_left hr 1)
      · apply ih t x.2 (fun b => (f b).1)
        intro r hr
        have hr' : maskWeight k r ≤ 1 + maskWeight k t := by omega
        simpa using h (Fin.cons false r) (by simpa [maskWeight, hs, t] using hr')
    · simp only [evalMask, iterMul, hs]
      apply ih t x.1 (fun b => (f b).1)
      intro r hr
      simpa using h (Fin.cons false r) (by simpa [maskWeight, hs, t] using hr)

lemma comm_bound (k n : ℕ) (s : Fin k → Bool) (x : IterDual A k) (f : A → IterDual A k)
    (h : ∀ t, maskWeight k t < maskWeight k s → IsDiffOp n (fun b => evalMask k t (f b))) :
    IsDiffOp n (fun b => evalMask k s (iterMul k x (f b)) - baseProj k x * evalMask k s (f b)) := by
  induction k with
  | zero => simpa [evalMask, iterMul, baseProj] using (op_zero n : IsDiffOp n (fun _ : A => 0))
  | succ k ih =>
    let t : Fin k → Bool := fun i => s i.succ
    by_cases hs : s 0 = true
    · simp only [evalMask, iterMul, hs, if_true, eval_add, baseProj, add_sub_right_comm]
      apply op_add n
      · apply ih t x.1 (fun b => (f b).2)
        intro r hr
        simpa using h (Fin.cons true r) (by simpa [maskWeight, hs, t] using Nat.add_lt_add_left hr 1)
      · apply mul_bound k n t x.2 (fun b => (f b).1)
        intro r hr
        have hr' : maskWeight k r < 1 + maskWeight k t := by omega
        simpa using h (Fin.cons false r) (by simpa [maskWeight, hs, t] using hr')
    · simp only [evalMask, iterMul, hs, baseProj]
      apply ih t x.1 (fun b => (f b).1)
      intro r hr
      simpa using h (Fin.cons false r) (by simpa [maskWeight, hs, t] using hr)

lemma eval_base (k : ℕ) (s : Fin k → Bool) (x : IterDual A k) (h : maskWeight k s = 0) :
    evalMask k s x = baseProj k x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hs : s 0 ≠ true := by intro he; simp [maskWeight, he] at h
    simp only [evalMask, baseProj, hs]
    exact ih _ _ (by simpa [maskWeight, hs] using h)

lemma sec_ops (k : ℕ) (φ : A → IterDual A k) (h : IsIterTangentSec k φ) (s : Fin k → Bool) :
    IsDiffOp (maskWeight k s) (fun a => evalMask k s (φ a)) := by
  generalize he : maskWeight k s = m
  induction m using Nat.strong_induction_on generalizing s with
  | h m ih =>
    cases m with
    | zero =>
      intro a b
      simp only [fun c => eval_base k s (φ c) he, h.2.2.2.2]
    | succ m =>
      intro a
      have hc := comm_bound k m s (φ a) φ (fun t ht =>
        op_mono (by omega : maskWeight k t ≤ m) (ih _ (by omega) t rfl))
      simpa only [h.2.2.2.1, h.2.2.2.2] using hc

lemma der_zero {D : A → A} (h : IsDerivation D) : D 0 = 0 := by
  have e := h.1 0 0
  simp only [add_zero] at e
  linear_combination -e

lemma der_one {D : A → A} (h : IsDerivation D) : D 1 = 0 := by
  have e := h.2 1 1
  simp only [mul_one, one_mul] at e
  linear_combination -e

lemma der_sec (k : ℕ) (Ds : Fin k → A → A) (h : ∀ i, IsDerivation (Ds i)) :
    IsIterTangentSec k (derLift k Ds) := by
  induction k with
  | zero => exact ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  | succ k ih =>
    obtain ⟨hz, ho, ha, hm, hb⟩ := ih (fun i => Ds i.succ) (fun i => h i.succ)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [derLift, iterZero, der_zero (h 0), hz]
    · simp only [derLift, iterOne, der_one (h 0), hz, ho]
    · intro a b
      simp only [derLift, iterAdd, (h 0).1, ha]
    · intro a b
      simp only [derLift, iterMul, (h 0).2, ha, hm]
    · intro a
      simpa only [derLift, baseProj] using hb a

lemma der_eval (k : ℕ) (s : Fin k → Bool) (Ds : Fin k → A → A) (a : A) :
    evalMask k s (derLift k Ds a) = compMask k s Ds a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => simp only [evalMask, derLift, compMask, ih]

lemma der_pkg (k : ℕ) (Ds : Fin k → A → A) (h : ∀ i, IsDerivation (Ds i)) :
    IsIterTangentSec k (derLift k Ds) ∧
    (∀ s a, evalMask k s (derLift k Ds a) = compMask k s Ds a) ∧
    (∀ s, IsDiffOp (maskWeight k s) (compMask k s Ds)) := by
  refine ⟨der_sec k Ds h, fun s a => der_eval k s Ds a, fun s => ?_⟩
  simpa only [der_eval] using sec_ops k (derLift k Ds) (der_sec k Ds h) s

def convolution (f g : ℕ → A) (m : ℕ) : A := ∑ i ∈ Finset.range (m+1), f i * g (m-i)

def sd (f : ℕ → A) (m : ℕ) : A := ((m+1 : ℕ) : A) * f (m+1)

lemma sumNat_range (f : ℕ → A) (n : ℕ) : sumNat f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih => rw [sumNat, ih, Finset.sum_range_succ]

lemma sd_conv (f g : ℕ → A) (m : ℕ) :
    sd (convolution f g) m = convolution (sd f) g m + convolution f (sd g) m := by
  let F := fun i : ℕ => (i : A) * f i * g (m+1-i)
  let G := fun i : ℕ => ((m+1-i : ℕ) : A) * f i * g (m+1-i)
  have hF : convolution (sd f) g m = ∑ i ∈ Finset.range (m+1+1), F i := by
    rw [Finset.sum_range_succ']
    simp only [F, Nat.cast_zero, zero_mul, add_zero, convolution, sd, Nat.add_sub_add_right]
  have hG : convolution f (sd g) m = ∑ i ∈ Finset.range (m+1+1), G i := by
    rw [Finset.sum_range_succ]
    simp only [G, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero, convolution, sd]
    apply Finset.sum_congr rfl
    intro i hi
    have him := Finset.mem_range.mp hi
    have e : m+1-i = m-i+1 := by omega
    rw [e]
    ring
  rw [hF, hG, ← Finset.sum_add_distrib, sd, convolution, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have him := Finset.mem_range.mp hi
  have e : (m+1 : ℕ) = i + (m+1-i) := by omega
  have ec : ((m+1 : ℕ) : A) = (i : A) + ((m+1-i : ℕ) : A) :=
    (congrArg (fun n : ℕ => (n : A)) e).trans (Nat.cast_add _ _)
  change ((m+1 : ℕ) : A) * (f i * g (m+1-i)) = F i + G i
  rw [ec]
  dsimp only [F, G]
  ring

lemma dw_congr (k : ℕ) (f g : ℕ → A) (h : ∀ m ≤ k, f m = g m) : diagWeil k f = diagWeil k g := by
  induction k generalizing f g with
  | zero => exact h 0 le_rfl
  | succ k ih =>
    change (diagWeil k f, diagWeil k (sd f)) = (diagWeil k g, diagWeil k (sd g))
    exact Prod.ext (ih f g (fun m hm => h m (by omega)))
      (ih (sd f) (sd g) (fun m hm => congrArg (fun a : A => ((m+1 : ℕ) : A) * a) (h (m+1) (by omega))))

lemma dw_add (k : ℕ) (f g : ℕ → A) :
    diagWeil k (fun m => f m + g m) = iterAdd k (diagWeil k f) (diagWeil k g) := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    change (_, diagWeil k (sd (fun m => f m + g m))) =
      (iterAdd k (diagWeil k f) (diagWeil k g), iterAdd k (diagWeil k (sd f)) (diagWeil k (sd g)))
    refine Prod.ext (ih f g) ?_
    change diagWeil k (sd (fun m => f m + g m)) = iterAdd k (diagWeil k (sd f)) (diagWeil k (sd g))
    rw [← ih (sd f) (sd g)]
    apply dw_congr
    intro m hm
    simp [sd, mul_add]

lemma dw_zero (k : ℕ) : diagWeil k (fun _ => (0 : A)) = iterZero k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (diagWeil k (fun _ => (0 : A)), diagWeil k (sd (fun _ => (0 : A)))) = (iterZero k, iterZero k)
    refine Prod.ext ih (?_ : diagWeil k (sd (fun _ => (0 : A))) = iterZero k)
    rw [← ih]
    exact dw_congr k _ _ (by simp [sd])

lemma dw_one (k : ℕ) : diagWeil k (fun m => if m = 0 then (1 : A) else 0) = iterOne k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (diagWeil k _, diagWeil k (sd (fun m => if m = 0 then (1 : A) else 0))) = (iterOne k, iterZero k)
    refine Prod.ext ih (?_ : diagWeil k (sd (fun m => if m = 0 then (1 : A) else 0)) = iterZero k)
    rw [← dw_zero]
    exact dw_congr k _ _ (by simp [sd])

lemma dw_mul (k : ℕ) (f g : ℕ → A) :
    diagWeil k (convolution f g) = iterMul k (diagWeil k f) (diagWeil k g) := by
  induction k generalizing f g with
  | zero => simp [diagWeil, iterMul, convolution]
  | succ k ih =>
    change (diagWeil k (convolution f g), diagWeil k (sd (convolution f g))) =
      (iterMul k (diagWeil k f) (diagWeil k g),
        iterAdd k (iterMul k (diagWeil k f) (diagWeil k (sd g))) (iterMul k (diagWeil k (sd f)) (diagWeil k g)))
    refine Prod.ext (ih f g) ?_
    rw [← ih f (sd g), ← ih (sd f) g, ← dw_add]
    exact dw_congr k _ _ (fun m _ => (sd_conv f g m).trans (add_comm _ _))

lemma dw_base (k : ℕ) (f : ℕ → A) : baseProj k (diagWeil k f) = f 0 := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

lemma dw_eval (k : ℕ) (s : Fin k → Bool) (f : ℕ → A) :
    evalMask k s (diagWeil k f) = (natFact (maskWeight k s) : A) * f (maskWeight k s) := by
  induction k generalizing f with
  | zero => simp [evalMask, diagWeil, maskWeight, natFact]
  | succ k ih =>
    by_cases h : s 0 = true
    · simp only [evalMask, maskWeight, h, if_true, diagWeil, ih]
      rw [Nat.add_comm 1, natFact, Nat.cast_mul]
      ring
    · simp [evalMask, maskWeight, h, diagWeil, ih]

lemma hs_sec (k : ℕ) (H : ℕ → A → A) (h : IsHasseSchmidt k H) : IsIterTangentSec k (diagEmbed k H) := by
  rcases h with ⟨h0, hz, ho, ha, hm⟩
  unfold IsIterTangentSec diagEmbed
  refine ⟨?_, ?_, ?_, ?_, fun a => (dw_base k _).trans (h0 a)⟩
  · rw [← dw_zero]
    exact dw_congr k _ _ (fun m hmk => hz m hmk)
  · rw [← dw_one]
    apply dw_congr
    intro m hmk
    by_cases e : m = 0
    · subst m; simpa using h0 1
    · simp only [e, if_false]
      exact ho m (by omega) hmk
  · intro a b
    rw [← dw_add]
    exact dw_congr k _ _ (fun m hmk => ha m hmk a b)
  · intro a b
    rw [← dw_mul]
    exact dw_congr k _ _ (fun m hmk => (hm m hmk a b).trans (sumNat_range _ _))

lemma hs_ops (k : ℕ) (H : ℕ → A → A) (h : IsHasseSchmidt k H) (m : ℕ) (hm : m ≤ k) :
    IsDiffOp m (H m) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => intro a b; simp only [h.1]
    | succ m =>
      intro a
      have e (b : A) : H (m+1) (a*b) - a*H (m+1) b =
          ∑ i ∈ Finset.range (m+1), H (i+1) a * H (m-i) b := by
        rw [h.2.2.2.2 _ hm, sumNat_range, Finset.sum_range_succ']
        simp [h.1, Nat.add_sub_add_right]
      simp only [e]
      apply op_sum m (Finset.range (m+1)) (fun i b => H (i+1) a * H (m-i) b)
      intro i hi
      exact op_scale m _ (op_mono (by omega : m-i ≤ m) (ih _ (by omega) (by omega)))

lemma hs_second (H : ℕ → A → A) (h : IsHasseSchmidt 2 H) (a b : A) :
    H 2 (a*b) - a*H 2 b - H 2 a*b = H 1 a * H 1 b := by
  rw [h.2.2.2.2 2 le_rfl a b]
  simp only [sumNat, h.1]
  ring

lemma sec_second (φ : A → IterDual A 2) (h : IsIterTangentSec 2 φ) :
    let s01 : Fin 2 → Bool := fun i => i.1 == 1
    let s10 : Fin 2 → Bool := fun i => i.1 == 0
    let s11 : Fin 2 → Bool := fun _ => true
    ∀ a b : A,
      evalMask 2 s11 (φ (a * b)) - a * evalMask 2 s11 (φ b) - evalMask 2 s11 (φ a) * b =
        evalMask 2 s10 (φ a) * evalMask 2 s01 (φ b) +
        evalMask 2 s01 (φ a) * evalMask 2 s10 (φ b) := by
  dsimp only
  intro a b
  rw [h.2.2.2.1 a b]
  have ha : (φ a).1.1 = a := h.2.2.2.2 a
  have hb : (φ b).1.1 = b := h.2.2.2.2 b
  simp [evalMask, iterMul, iterAdd, ha, hb]
  ring

lemma coord_nohs (X Y : A) (ev0 : A → ℤ) (dX dY : A → A) (h : IsCoordDiffRing A X Y ev0 dX dY) :
    ¬ ∃ H : ℕ → A → A, IsHasseSchmidt 2 H ∧ ∀ a, H 2 a = dX (dX a) + dY (dY a) := by
  rintro ⟨H, hH, he⟩
  obtain ⟨e1, ea, em, _, _, hX, hY, XX, _, YX, _⟩ := h
  have hx : H 2 X = 0 := by rw [he, XX, YX, der_one hX, der_zero hY, add_zero]
  have hxx : H 2 (X*X) = (1+1 : A) := by
    rw [he, hX.2 X X, hY.2 X X, XX, YX]
    simp only [mul_one, one_mul, mul_zero, zero_mul, add_zero, der_zero hY, hX.1, XX]
  have e := hs_second H hH X X
  rw [hx, hxx, mul_zero, zero_mul, sub_zero, sub_zero] at e
  have ee := congrArg ev0 e
  rw [ea, e1, em] at ee
  generalize ez : ev0 (H 1 X) = z at ee
  have hz1 : z ≤ 1 := by
    by_contra! hn
    have hh : 0 ≤ (z-2)*(z+2) := mul_nonneg (by omega) (by omega)
    nlinarith
  have hz2 : -1 ≤ z := by
    by_contra! hn
    have hh : 0 ≤ (-z-2)*(-z+2) := mul_nonneg (by omega) (by omega)
    nlinarith
  interval_cases z <;> norm_num at ee

lemma coord_exists : ∃ (A : Type) (_ : CommRing A) (X Y : A) (ev0 : A → ℤ) (dX dY : A → A),
    IsCoordDiffRing A X Y ev0 dX dY := by
  let ev0 : MvPolynomial (Fin 2) ℤ →+* ℤ := MvPolynomial.eval (fun _ => 0)
  refine ⟨MvPolynomial (Fin 2) ℤ, inferInstance, MvPolynomial.X 0, MvPolynomial.X 1, ev0,
    MvPolynomial.pderiv 0, MvPolynomial.pderiv 1, ?_⟩
  refine ⟨ev0.map_one, ev0.map_add, ev0.map_mul, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [ev0]
  · simp [ev0]
  · refine ⟨fun a b => map_add (MvPolynomial.pderiv 0) a b, ?_⟩
    intro a b
    simp [Derivation.leibniz, mul_comm]
  · refine ⟨fun a b => map_add (MvPolynomial.pderiv 1) a b, ?_⟩
    intro a b
    simp [Derivation.leibniz, mul_comm]
  · simp
  · simp [MvPolynomial.pderiv_X]
  · simp [MvPolynomial.pderiv_X]
  · simp

end OMA.Mo468506Proof

open OMA.Mo468506Proof

theorem OMA.solution : type_of% @OMA.S_mo_468506.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, coord_exists⟩
  · intro A _ k φ h s
    exact sec_ops k φ h s
  · intro A _ k Ds h
    exact der_pkg k Ds h
  · intro A _ k H h
    exact ⟨hs_sec k H h, fun s a => dw_eval k s (fun m => H m a), hs_ops k H h⟩
  · intro A _ φ h
    exact sec_second φ h
  · intro A _ H h
    exact hs_second H h
  · intro A _ X Y ev0 dX dY h
    dsimp only
    refine ⟨?_, ?_, coord_nohs X Y ev0 dX dY h⟩
    · have px := (der_pkg 2 (fun _ => dX) (fun _ => h.2.2.2.2.2.1)).2.2 (fun _ => true)
      have py := (der_pkg 2 (fun _ => dY) (fun _ => h.2.2.2.2.2.2.1)).2.2 (fun _ => true)
      exact op_add 2 px py
    · intro a
      rw [der_eval, der_eval]
      rfl
