import OMAReductions.R_is_binval_the_hardest_linear_function_for_the_1_1_ea_witt_s_p_0039_R1

open BigOperators Finset
open OMA.S_is_binval_the_hardest_linear_function_for_the_1_1_ea_witt_s_p_0039

/-- Backward survival probability from starting state `x`. -/
private noncomputable def surv {n : ℕ} (f : (Fin n → Bool) → ℝ) (p : ℝ) :
    ℕ → (Fin n → Bool) → ℝ
  | 0, x => if x = fun _ => true then 0 else 1
  | t + 1, x => ∑ y, mutProb p x y * surv f p t (if f x ≤ f y then y else x)

private lemma law_surv_eq_tail {n : ℕ} (f : (Fin n → Bool) → ℝ) (p : ℝ) :
    ∀ t s, ∑ z, law f p s z * surv f p t z = tail f p (s + t)
  | 0, s => by
      simp only [surv, Nat.add_zero, tail, sum_filter]
      refine sum_congr rfl fun z _ => ?_
      by_cases hz : z = fun _ => true <;> simp [hz]
  | t + 1, s => by
      have ih := law_surv_eq_tail f p t (s + 1)
      rw [show s + (t + 1) = s + 1 + t by omega, ← ih]
      simp only [surv, law, mul_sum, sum_mul]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      by_cases hxy : f x ≤ f y <;>
        simp [hxy, mul_assoc]

private lemma tail_eq_sum_surv {n : ℕ} (f : (Fin n → Bool) → ℝ) (p : ℝ) (t : ℕ) :
    tail f p t = (1 / (2 : ℝ) ^ n) * ∑ x, surv f p t x := by
  have h := law_surv_eq_tail f p t 0
  simp only [Nat.zero_add, law] at h
  rw [← h, mul_sum]

private lemma linear_comp_perm {n : ℕ} (w : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (x : Fin n → Bool) :
    linear (w ∘ σ) (x ∘ σ) = linear w x := by
  unfold linear
  exact Equiv.sum_comp σ (fun i => if x i then w i else 0)

private lemma mutProb_comp_perm {n : ℕ} (p : ℝ) (σ : Equiv.Perm (Fin n))
    (x y : Fin n → Bool) :
    mutProb p (x ∘ σ) (y ∘ σ) = mutProb p x y := by
  unfold mutProb
  exact Equiv.prod_comp σ (fun i => if x i = y i then 1 - p else p)

private lemma surv_comp_perm {n : ℕ} (w : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (p : ℝ) :
    ∀ t (x : Fin n → Bool),
      surv (linear (w ∘ σ)) p t (x ∘ σ) = surv (linear w) p t x
  | 0, x => by
      simp only [surv]
      have hiff : (x ∘ σ = fun _ => true) ↔ (x = fun _ => true) := by
        constructor
        · intro h; funext i; simpa using congrFun h (σ.symm i)
        · intro h; funext i; simp [h]
      simp [hiff]
  | t + 1, x => by
      simp only [surv]
      let e : (Fin n → Bool) ≃ (Fin n → Bool) := Equiv.arrowCongr σ.symm (Equiv.refl Bool)
      have he : ∀ y, e y = y ∘ σ := fun _ => rfl
      rw [← Equiv.sum_comp e]
      refine sum_congr rfl fun y _ => ?_
      rw [he y, mutProb_comp_perm, linear_comp_perm, linear_comp_perm]
      congr 1
      split_ifs
      · exact surv_comp_perm w σ p t y
      · exact surv_comp_perm w σ p t x

private lemma tail_comp_perm {n : ℕ} (w : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (p : ℝ) (t : ℕ) :
    tail (linear (w ∘ σ)) p t = tail (linear w) p t := by
  rw [tail_eq_sum_surv, tail_eq_sum_surv]
  congr 1
  let e : (Fin n → Bool) ≃ (Fin n → Bool) := Equiv.arrowCongr σ.symm (Equiv.refl Bool)
  rw [← Equiv.sum_comp e]
  refine sum_congr rfl fun x _ => ?_
  exact surv_comp_perm w σ p t x

/-- Dimension 1: mutation flips the single bit with probability 1. -/
private lemma case_n1 (w : Fin 1 → ℝ) (hw : ∀ i, 0 < w i) (t : ℕ) :
    tail (linear w) (1 / (1 : ℕ)) t ≤ tail (binVal (n := 1)) (1 / (1 : ℕ)) t := by
  have heq : ∀ f : (Fin 1 → Bool) → ℝ, f (fun _ => false) < f (fun _ => true) →
      ∀ s, surv f 1 s = surv (binVal (n := 1)) 1 s := by
    intro f hf
    intro s
    induction s with
    | zero => rfl
    | succ s ih =>
        funext x
        have hx : x = (fun _ => true) ∨ x = (fun _ => false) := by
          by_cases h : x 0 = true
          · left; funext i; fin_cases i; exact h
          · right; funext i; fin_cases i; simpa using h
        have hbv : binVal (n := 1) (fun _ => false) < binVal (n := 1) (fun _ => true) := by
          simp [binVal, linear]
        simp only [surv, mutProb, Fin.prod_univ_one]
        rcases hx with rfl | rfl
        · refine sum_congr rfl fun y _ => ?_
          by_cases hy : y 0 = true
          · have : y = fun _ => true := by funext i; fin_cases i; exact hy
            subst y; simp [ih]
          · have : y = fun _ => false := by funext i; fin_cases i; simpa using hy
            subst y; simp [not_le.mpr hf, not_le.mpr hbv, ih]
        · refine sum_congr rfl fun y _ => ?_
          by_cases hy : y 0 = true
          · have : y = fun _ => true := by funext i; fin_cases i; exact hy
            subst y; simp [hf.le, hbv.le, ih]
          · have : y = fun _ => false := by funext i; fin_cases i; simpa using hy
            subst y; simp [ih]
  rw [tail_eq_sum_surv, tail_eq_sum_surv]
  have hlt : linear w (fun _ => false) < linear w (fun _ => true) := by
    simp [linear, hw 0]
  norm_num [heq (linear w) hlt t]

/-- Dimension 2: every offspring is uniform, so the tail is `(3/4)^(t+1)`. -/
private lemma case_n2 (w : Fin 2 → ℝ) (hw : ∀ i, 0 < w i) (t : ℕ) :
    tail (linear w) (1 / (2 : ℕ)) t ≤ tail (binVal (n := 2)) (1 / (2 : ℕ)) t := by
  have hsurv : ∀ (f : (Fin 2 → Bool) → ℝ),
      (∀ x, f x ≤ f (fun _ => true)) →
      (∀ x, x ≠ (fun _ => true) → f x < f (fun _ => true)) →
      ∀ s x, surv f (1 / 2) s x = if x = (fun _ => true) then 0 else (3 / 4 : ℝ) ^ s := by
    intro f hle hlt s
    induction s with
    | zero => intro x; rfl
    | succ s ih =>
        intro x
        simp only [surv]
        have hmut : ∀ y : Fin 2 → Bool, mutProb (1 / 2) x y = 1 / 4 := by
          intro y
          unfold mutProb
          rw [Fin.prod_univ_two]
          split_ifs <;> norm_num
        simp_rw [hmut, ← mul_sum, ih]
        by_cases hx : x = fun _ => true
        · subst hx
          have : ∀ y : Fin 2 → Bool,
              (if (if f (fun _ => true) ≤ f y then y else fun _ => true) = fun _ => true
               then (0 : ℝ) else (3 / 4 : ℝ) ^ s) = 0 := by
            intro y
            by_cases hy : y = fun _ => true
            · subst hy; simp
            · have : ¬ f (fun _ => true) ≤ f y := not_le.mpr (hlt y hy)
              simp [this]
          simp_rw [this]
          simp
        · have : ∀ y : Fin 2 → Bool,
              (if (if f x ≤ f y then y else x) = fun _ => true
               then (0 : ℝ) else (3 / 4 : ℝ) ^ s) =
              if y = fun _ => true then 0 else (3 / 4 : ℝ) ^ s := by
            intro y
            by_cases hy : y = fun _ => true
            · subst hy; simp [hle x]
            · split_ifs <;> simp_all
          simp_rw [this]
          have hcard : (Finset.univ.filter (fun y : Fin 2 → Bool => y ≠ fun _ => true)).card = 3 := by
            decide
          rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, hcard]
          simp [hx]; ring
  have hlin_le : ∀ x : Fin 2 → Bool, linear w x ≤ linear w (fun _ => true) := by
    intro x; unfold linear
    refine sum_le_sum fun i _ => ?_
    cases x i <;> simp [(hw i).le]
  have hlin_lt : ∀ x : Fin 2 → Bool, x ≠ (fun _ => true) → linear w x < linear w (fun _ => true) := by
    intro x hx
    unfold linear
    have hex : ∃ i : Fin 2, x i = false := by
      by_contra h; push Not at h; apply hx; funext i; simpa using h i
    obtain ⟨i, hi⟩ := hex
    refine sum_lt_sum (fun j _ => by cases x j <;> simp [(hw j).le])
      ⟨i, mem_univ i, by simp [hi, hw i]⟩
  have hbv_le : ∀ x : Fin 2 → Bool, binVal (n := 2) x ≤ binVal (n := 2) (fun _ => true) := by
    intro x; unfold binVal linear
    refine sum_le_sum fun i _ => ?_
    cases x i <;> simp [(by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (i : ℕ))]
  have hbv_lt : ∀ x : Fin 2 → Bool, x ≠ (fun _ => true) →
      binVal (n := 2) x < binVal (n := 2) (fun _ => true) := by
    intro x hx
    unfold binVal linear
    have hex : ∃ i : Fin 2, x i = false := by
      by_contra h; push Not at h; apply hx; funext i; simpa using h i
    obtain ⟨i, hi⟩ := hex
    refine sum_lt_sum (fun j _ => by cases x j <;> simp [(by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (j : ℕ))])
      ⟨i, mem_univ i, by simp [hi, (by positivity : (0 : ℝ) < (2 : ℝ) ^ (i : ℕ))]⟩
  rw [tail_eq_sum_surv, tail_eq_sum_surv]
  norm_num [hsurv (linear w) hlin_le hlin_lt t, hsurv (binVal (n := 2)) hbv_le hbv_lt t]

/-- Bitstring constructors for `Fin 3 → Bool`. -/
private def bs (b0 b1 b2 : Bool) : Fin 3 → Bool
  | ⟨0, _⟩ => b0
  | ⟨1, _⟩ => b1
  | ⟨2, _⟩ => b2

private lemma bs_true_eq : bs true true true = (fun _ => true) := by
  funext i; fin_cases i <;> rfl

private lemma bs_ne_all_true (b0 b1 b2 : Bool) (h : (b0, b1, b2) ≠ (true, true, true)) :
    bs b0 b1 b2 ≠ (fun _ => true) := by
  intro heq
  apply h
  have h0 := congrFun heq 0
  have h1 := congrFun heq 1
  have h2 := congrFun heq 2
  dsimp [bs] at h0 h1 h2
  simp [h0, h1, h2]

private lemma bs_eq_all_true_iff (b0 b1 b2 : Bool) :
    bs b0 b1 b2 = (fun _ => true) ↔ b0 = true ∧ b1 = true ∧ b2 = true := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact bs_true_eq

private lemma sum_fin3_bool {α : Type*} [AddCommMonoid α] (g : (Fin 3 → Bool) → α) :
    ∑ x : Fin 3 → Bool, g x =
      g (bs false false false) + g (bs true false false) +
      g (bs false true false) + g (bs true true false) +
      g (bs false false true) + g (bs true false true) +
      g (bs false true true) + g (bs true true true) := by
  let e : (Bool × Bool × Bool) ≃ (Fin 3 → Bool) :=
    { toFun := fun ⟨b0, b1, b2⟩ => bs b0 b1 b2
      invFun := fun x => (x 0, x 1, x 2)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun x => by funext i; fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e]
  simp only [e, Fintype.sum_prod_type, Fintype.sum_bool]
  ac_rfl

private lemma mut3 (b0 b1 b2 c0 c1 c2 : Bool) :
    mutProb (1 / 3 : ℝ) (bs b0 b1 b2) (bs c0 c1 c2) =
      (if b0 = c0 then 2 else 1) * (if b1 = c1 then 2 else 1) *
      (if b2 = c2 then 2 else 1) / 27 := by
  unfold mutProb
  rw [Fin.prod_univ_three]
  dsimp [bs]
  cases b0 <;> cases b1 <;> cases b2 <;> cases c0 <;> cases c1 <;> cases c2 <;> norm_num

private lemma lin3 (w : Fin 3 → ℝ) (b0 b1 b2 : Bool) :
    linear w (bs b0 b1 b2) =
      (if b0 then w 0 else 0) + (if b1 then w 1 else 0) + (if b2 then w 2 else 0) := by
  unfold linear
  rw [Fin.sum_univ_three]
  rfl

private lemma bv3 (b0 b1 b2 : Bool) :
    binVal (n := 3) (bs b0 b1 b2) =
      (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) := by
  unfold binVal
  rw [lin3]
  norm_num

/-- Key BinVal recurrence properties in dimension 3. -/
private lemma surv_bv3_props (t : ℕ) :
    let s := surv (binVal (n := 3)) (1 / 3) t
    s (bs true true true) = 0 ∧
    s (bs true false true) = (23 / 27 : ℝ) ^ t ∧
    s (bs false true true) = (23 / 27 : ℝ) ^ t ∧
    s (bs true false false) = s (bs false true false) ∧
    s (bs true true false) ≤ 2 * (23 / 27 : ℝ) ^ t ∧
    s (bs false false true) ≤ 2 * (23 / 27 : ℝ) ^ t ∧
    s (bs true true false) ≤ s (bs false false true) := by
  induction t with
  | zero =>
      dsimp [surv]
      refine ⟨by simp [bs_true_eq],
              by simp [bs_ne_all_true true false true (by decide)],
              by simp [bs_ne_all_true false true true (by decide)],
              by simp [bs_ne_all_true true false false (by decide),
                       bs_ne_all_true false true false (by decide)],
              by simp [bs_ne_all_true true true false (by decide)],
              by simp [bs_ne_all_true false false true (by decide)],
              by simp [bs_ne_all_true true true false (by decide),
                       bs_ne_all_true false false true (by decide)]⟩
  | succ t ih =>
      rcases ih with ⟨h7, h5, h6, h12, h3ub, h4ub, h34⟩
      have step : ∀ b0 b1 b2 : Bool,
          surv (binVal (n := 3)) (1 / 3) (t + 1) (bs b0 b1 b2) =
            ∑ y, mutProb (1 / 3) (bs b0 b1 b2) y *
              surv (binVal (n := 3)) (1 / 3) t
                (if binVal (n := 3) (bs b0 b1 b2) ≤ binVal (n := 3) y then y else bs b0 b1 b2) :=
        fun _ _ _ => rfl
      have e7 : surv (binVal (n := 3)) (1 / 3) (t + 1) (bs true true true) = 0 := by
        rw [step, sum_fin3_bool]
        simp only [mut3, bv3]
        norm_num [h7]
      have e5 : surv (binVal (n := 3)) (1 / 3) (t + 1) (bs true false true) = (23 / 27 : ℝ) ^ (t + 1) := by
        rw [step, sum_fin3_bool]
        simp only [mut3, bv3]
        norm_num [h7, h5, h6]; ring
      have e6 : surv (binVal (n := 3)) (1 / 3) (t + 1) (bs false true true) = (23 / 27 : ℝ) ^ (t + 1) := by
        rw [step, sum_fin3_bool]
        simp only [mut3, bv3]
        norm_num [h7, h5, h6]; ring
      have e1 : surv (binVal (n := 3)) (1 / 3) (t + 1) (bs true false false) =
          (14 * surv (binVal (n := 3)) (1 / 3) t (bs true false false) +
           4 * surv (binVal (n := 3)) (1 / 3) t (bs true true false) +
           2 * surv (binVal (n := 3)) (1 / 3) t (bs false false true) +
           5 * (23 / 27 : ℝ) ^ t) / 27 := by
        rw [step, sum_fin3_bool]
        simp only [mut3, bv3]
        norm_num [h7, h5, h6, h12]; ring
      have e2 : surv (binVal (n := 3)) (1 / 3) (t + 1) (bs false true false) =
          (14 * surv (binVal (n := 3)) (1 / 3) t (bs false true false) +
           4 * surv (binVal (n := 3)) (1 / 3) t (bs true true false) +
           2 * surv (binVal (n := 3)) (1 / 3) t (bs false false true) +
           5 * (23 / 27 : ℝ) ^ t) / 27 := by
        rw [step, sum_fin3_bool]
        simp only [mut3, bv3]
        norm_num [h7, h5, h6, h12]; ring
      have e3 : surv (binVal (n := 3)) (1 / 3) (t + 1) (bs true true false) =
          (18 * surv (binVal (n := 3)) (1 / 3) t (bs true true false) +
           surv (binVal (n := 3)) (1 / 3) t (bs false false true) +
           4 * (23 / 27 : ℝ) ^ t) / 27 := by
        rw [step, sum_fin3_bool]
        simp only [mut3, bv3]
        norm_num [h7, h5, h6]; ring
      have e4 : surv (binVal (n := 3)) (1 / 3) (t + 1) (bs false false true) =
          (17 * surv (binVal (n := 3)) (1 / 3) t (bs false false true) +
           8 * (23 / 27 : ℝ) ^ t) / 27 := by
        rw [step, sum_fin3_bool]
        simp only [mut3, bv3]
        norm_num [h7, h5, h6]; ring
      have hnn : (0 : ℝ) ≤ (23 / 27 : ℝ) ^ t := by positivity
      refine ⟨e7, e5, e6, by rw [e1, e2, h12], ?_, ?_, ?_⟩
      · rw [e3, pow_succ]; linarith
      · rw [e4, pow_succ]; linarith
      · rw [e3, e4]; linarith

/-- Hamming-weight-symmetric 3-state survival function (matches all `c < a + b`). -/
private noncomputable def om3 : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, 1 => 1
  | 0, 2 => 1
  | 0, _ => 0
  | t + 1, 0 => (8 * om3 t 0 + 12 * om3 t 1 + 6 * om3 t 2) / 27
  | t + 1, 1 => (16 * om3 t 1 + 9 * om3 t 2) / 27
  | t + 1, 2 => (23 * om3 t 2) / 27
  | _ + 1, _ => 0

private lemma om3_three : ∀ t, om3 t 3 = 0
  | 0 => rfl
  | _ + 1 => rfl

private lemma om3_mono : ∀ t, 0 ≤ om3 t 2 ∧ om3 t 2 ≤ om3 t 1 ∧ om3 t 1 ≤ om3 t 0
  | 0 => by simp only [om3]; norm_num
  | t + 1 => by
      obtain ⟨h2, h21, h10⟩ := om3_mono t
      simp only [om3]
      refine ⟨by linarith, by linarith, by linarith⟩

private def hw3 (x : Fin 3 → Bool) : ℕ :=
  (if x 0 then 1 else 0) + (if x 1 then 1 else 0) + (if x 2 then 1 else 0)

private lemma lin3_hw3_bounds {w : Fin 3 → ℝ} (hw0 : 0 < w 0) (h01 : w 0 ≤ w 1)
    (h12 : w 1 ≤ w 2) (x : Fin 3 → Bool) :
    (hw3 x = 0 → linear w x = 0) ∧
    (hw3 x = 1 → w 0 ≤ linear w x ∧ linear w x ≤ w 2) ∧
    (hw3 x = 2 → w 0 + w 1 ≤ linear w x ∧ linear w x ≤ w 1 + w 2) ∧
    (hw3 x = 3 → linear w x = w 0 + w 1 + w 2) := by
  have hx : x = bs (x 0) (x 1) (x 2) := by funext i; fin_cases i <;> rfl
  rw [hx]
  cases x 0 <;> cases x 1 <;> cases x 2 <;>
    simp [hw3, bs, lin3] <;>
    first | (constructor <;> linarith) | linarith

private lemma lin3_lt_of_hw3_lt {w : Fin 3 → ℝ} (hw0 : 0 < w 0) (h01 : w 0 ≤ w 1)
    (h12 : w 1 ≤ w 2) (hc : w 2 < w 0 + w 1) {x y : Fin 3 → Bool} (h : hw3 x < hw3 y) :
    linear w x < linear w y := by
  have hx_le : hw3 x ≤ 3 := by unfold hw3; split_ifs <;> omega
  have hy_le : hw3 y ≤ 3 := by unfold hw3; split_ifs <;> omega
  have bx := lin3_hw3_bounds hw0 h01 h12 x
  have by_ := lin3_hw3_bounds hw0 h01 h12 y
  have hxy : (hw3 x = 0 ∧ (hw3 y = 1 ∨ hw3 y = 2 ∨ hw3 y = 3)) ∨
             (hw3 x = 1 ∧ (hw3 y = 2 ∨ hw3 y = 3)) ∨
             (hw3 x = 2 ∧ hw3 y = 3) := by omega
  rcases hxy with ⟨h0, h1 | h2 | h3⟩ | ⟨h1, h2 | h3⟩ | ⟨h2, h3⟩
  · linarith [bx.1 h0, (by_.2.1 h1).1]
  · linarith [bx.1 h0, (by_.2.2.1 h2).1]
  · linarith [bx.1 h0, by_.2.2.2 h3]
  · linarith [(bx.2.1 h1).2, (by_.2.2.1 h2).1]
  · linarith [(bx.2.1 h1).2, by_.2.2.2 h3]
  · linarith [(bx.2.2.1 h2).2, by_.2.2.2 h3]

private lemma hw3_step_eq_max {w : Fin 3 → ℝ} (hw0 : 0 < w 0) (h01 : w 0 ≤ w 1)
    (h12 : w 1 ≤ w 2) (hc : w 2 < w 0 + w 1) (x y : Fin 3 → Bool) :
    hw3 (if linear w x ≤ linear w y then y else x) = max (hw3 x) (hw3 y) := by
  rcases lt_trichotomy (hw3 x) (hw3 y) with h | h | h
  · have hle : linear w x ≤ linear w y := (lin3_lt_of_hw3_lt hw0 h01 h12 hc h).le
    rw [if_pos hle, max_eq_right h.le]
  · split_ifs <;> simp [h]
  · have hnot : ¬ linear w x ≤ linear w y := not_le.mpr (lin3_lt_of_hw3_lt hw0 h01 h12 hc h)
    rw [if_neg hnot, max_eq_left h.le]

private lemma surv_eq_om3 {w : Fin 3 → ℝ} (hw0 : 0 < w 0) (h01 : w 0 ≤ w 1)
    (h12 : w 1 ≤ w 2) (hc : w 2 < w 0 + w 1) :
    ∀ t x, surv (linear w) (1 / 3) t x = om3 t (hw3 x)
  | 0, x => by
      have hx : x = bs (x 0) (x 1) (x 2) := by funext i; fin_cases i <;> rfl
      rw [hx]
      cases x 0 <;> cases x 1 <;> cases x 2 <;>
        simp [surv, om3, hw3, bs, bs_eq_all_true_iff]
  | t + 1, x => by
      have hx : x = bs (x 0) (x 1) (x 2) := by funext i; fin_cases i <;> rfl
      rw [hx]
      simp only [surv, sum_fin3_bool, mut3]
      simp_rw [surv_eq_om3 hw0 h01 h12 hc t, hw3_step_eq_max hw0 h01 h12 hc]
      cases x 0 <;> cases x 1 <;> cases x 2
      all_goals simp only [hw3, bs, Bool.false_eq_true, if_false, if_true]
      all_goals norm_num [om3_three]
      all_goals simp only [om3]
      all_goals ring

private lemma om3_le_bv3 : ∀ t x, om3 t (hw3 x) ≤ surv (binVal (n := 3)) (1 / 3) t x
  | 0, x => by
      have hx : x = bs (x 0) (x 1) (x 2) := by funext i; fin_cases i <;> rfl
      rw [hx]
      cases x 0 <;> cases x 1 <;> cases x 2 <;>
        simp [surv, om3, hw3, bs, bs_eq_all_true_iff]
  | t + 1, x => by
      have hx : x = bs (x 0) (x 1) (x 2) := by funext i; fin_cases i <;> rfl
      have ih : ∀ y, om3 t (hw3 y) ≤ surv (binVal (n := 3)) (1 / 3) t y :=
        om3_le_bv3 t
      rcases surv_bv3_props t with ⟨h7, h5, h6, h12, _, _, h34⟩
      obtain ⟨_, h21, _⟩ := om3_mono t
      have h5' : om3 t 2 ≤ (23 / 27 : ℝ) ^ t := by
        have h := ih (bs true false true)
        rw [show hw3 (bs true false true) = 2 by rfl, h5] at h
        exact h
      have h0' : om3 t 0 ≤ surv (binVal (n := 3)) (1 / 3) t (bs false false false) := by
        simpa [hw3, bs] using ih (bs false false false)
      have h1' : om3 t 1 ≤ surv (binVal (n := 3)) (1 / 3) t (bs true false false) := by
        simpa [hw3, bs] using ih (bs true false false)
      have h2' : om3 t 1 ≤ surv (binVal (n := 3)) (1 / 3) t (bs false true false) := by
        simpa [hw3, bs] using ih (bs false true false)
      have h3' : om3 t 2 ≤ surv (binVal (n := 3)) (1 / 3) t (bs true true false) := by
        simpa [hw3, bs] using ih (bs true true false)
      have h4' : om3 t 1 ≤ surv (binVal (n := 3)) (1 / 3) t (bs false false true) := by
        simpa [hw3, bs] using ih (bs false false true)
      rw [hx]
      simp only [surv, sum_fin3_bool, mut3, bv3]
      cases x 0 <;> cases x 1 <;> cases x 2 <;>
        (norm_num [hw3, bs, om3, h7, h5, h6, h12]; try linarith)

/-- Ordered dimension 3 case: `0 < w 0 ≤ w 1 ≤ w 2`. -/
private lemma case_n3_sorted {w : Fin 3 → ℝ} (hw0 : 0 < w 0) (h01 : w 0 ≤ w 1)
    (h12 : w 1 ≤ w 2) (t : ℕ) (x : Fin 3 → Bool) :
    surv (linear w) (1 / 3) t x ≤ surv (binVal (n := 3)) (1 / 3) t x := by
  by_cases hc : w 2 < w 0 + w 1
  · rw [surv_eq_om3 hw0 h01 h12 hc t x]
    exact om3_le_bv3 t x
  · push Not at hc
    induction t generalizing x with
    | zero => exact le_rfl
    | succ t ih =>
        have hx : x = bs (x 0) (x 1) (x 2) := by funext i; fin_cases i <;> rfl
        rcases surv_bv3_props t with ⟨_, hb5, hb6, hb12, _, _, h34⟩
        rw [hx]
        simp only [surv, sum_fin3_bool]
        have hstep_le : ∀ (b0 b1 b2 c0 c1 c2 : Bool),
            surv (linear w) (1 / 3) t
              (if linear w (bs b0 b1 b2) ≤ linear w (bs c0 c1 c2)
               then bs c0 c1 c2 else bs b0 b1 b2) ≤
            surv (binVal (n := 3)) (1 / 3) t
              (if binVal (n := 3) (bs b0 b1 b2) ≤ binVal (n := 3) (bs c0 c1 c2)
               then bs c0 c1 c2 else bs b0 b1 b2) := by
          intro b0 b1 b2 c0 c1 c2
          refine (ih _).trans ?_
          rw [lin3, lin3, bv3, bv3]
          cases b0 <;> cases b1 <;> cases b2 <;> cases c0 <;> cases c1 <;> cases c2 <;>
            (norm_num; try (split_ifs <;> first | exact le_rfl | exact h34 | exact hb12.le | linarith))
        have hterm : ∀ (b0 b1 b2 c0 c1 c2 : Bool),
            mutProb (1 / 3) (bs b0 b1 b2) (bs c0 c1 c2) *
              surv (linear w) (1 / 3) t
                (if linear w (bs b0 b1 b2) ≤ linear w (bs c0 c1 c2)
                 then bs c0 c1 c2 else bs b0 b1 b2) ≤
            mutProb (1 / 3) (bs b0 b1 b2) (bs c0 c1 c2) *
              surv (binVal (n := 3)) (1 / 3) t
                (if binVal (n := 3) (bs b0 b1 b2) ≤ binVal (n := 3) (bs c0 c1 c2)
                 then bs c0 c1 c2 else bs b0 b1 b2) := fun b0 b1 b2 c0 c1 c2 =>
          mul_le_mul_of_nonneg_left (hstep_le b0 b1 b2 c0 c1 c2) (by
            rw [mut3]; cases b0 <;> cases b1 <;> cases b2 <;>
              cases c0 <;> cases c1 <;> cases c2 <;> norm_num)
        repeat' apply add_le_add
        all_goals exact hterm _ _ _ _ _ _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5dfc339dcea0c21f1dbbb7929338923da412da9b/proofs/mo-161481.lean#L432-L474 (via LTS Wiki)
private lemma exists_sort_fin3 (u : Fin 3 → ℝ) :
    ∃ π : Equiv.Perm (Fin 3), u (π.symm 2) ≤ u (π.symm 1) ∧ u (π.symm 1) ≤ u (π.symm 0) := by
  by_cases h01 : u 1 ≤ u 0
  · by_cases h12 : u 2 ≤ u 1
    · exact ⟨1, h12, h01⟩
    · by_cases h02 : u 2 ≤ u 0
      · refine ⟨Equiv.swap 1 2, ?_, ?_⟩
        · have e2 : (Equiv.swap (1 : Fin 3) 2).symm 2 = 1 := by decide
          have e1 : (Equiv.swap (1 : Fin 3) 2).symm 1 = 2 := by decide
          rw [e2, e1]; linarith
        · have e1 : (Equiv.swap (1 : Fin 3) 2).symm 1 = 2 := by decide
          have e0 : (Equiv.swap (1 : Fin 3) 2).symm 0 = 0 := by decide
          rw [e1, e0]; exact h02
      · refine ⟨Equiv.swap 0 1 * Equiv.swap 1 2, ?_, ?_⟩
        · have e2 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2).symm 2 = 1 := by decide
          have e1 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2).symm 1 = 0 := by decide
          rw [e2, e1]; exact h01
        · have e1 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2).symm 1 = 0 := by decide
          have e0 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2).symm 0 = 2 := by decide
          rw [e1, e0]; linarith
  · by_cases h02 : u 2 ≤ u 0
    · refine ⟨Equiv.swap 0 1, ?_, ?_⟩
      · have e2 : (Equiv.swap (0 : Fin 3) 1).symm 2 = 2 := by decide
        have e1 : (Equiv.swap (0 : Fin 3) 1).symm 1 = 0 := by decide
        rw [e2, e1]; exact h02
      · have e1 : (Equiv.swap (0 : Fin 3) 1).symm 1 = 0 := by decide
        have e0 : (Equiv.swap (0 : Fin 3) 1).symm 0 = 1 := by decide
        rw [e1, e0]; linarith
    · by_cases h12 : u 2 ≤ u 1
      · refine ⟨Equiv.swap 1 2 * Equiv.swap 0 1, ?_, ?_⟩
        · have e2 : (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1).symm 2 = 0 := by decide
          have e1 : (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1).symm 1 = 2 := by decide
          rw [e2, e1]; linarith
        · have e1 : (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1).symm 1 = 2 := by decide
          have e0 : (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1).symm 0 = 1 := by decide
          rw [e1, e0]; exact h12
      · refine ⟨Equiv.swap 0 2, ?_, ?_⟩
        · have e2 : (Equiv.swap (0 : Fin 3) 2).symm 2 = 0 := by decide
          have e1 : (Equiv.swap (0 : Fin 3) 2).symm 1 = 1 := by decide
          rw [e2, e1]; linarith
        · have e1 : (Equiv.swap (0 : Fin 3) 2).symm 1 = 1 := by decide
          have e0 : (Equiv.swap (0 : Fin 3) 2).symm 0 = 2 := by decide
          rw [e1, e0]; linarith

/-- Dimension 3: sort the weights and apply `case_n3_sorted`. -/
private lemma case_n3 (w : Fin 3 → ℝ) (hw : ∀ i, 0 < w i) (t : ℕ) :
    tail (linear w) (1 / (3 : ℕ)) t ≤ tail (binVal (n := 3)) (1 / (3 : ℕ)) t := by
  obtain ⟨π, h21, h10⟩ := exists_sort_fin3 (fun i => -w i)
  let σ : Equiv.Perm (Fin 3) := π.symm
  have h01 : w (σ 0) ≤ w (σ 1) := by dsimp [σ]; linarith
  have h12 : w (σ 1) ≤ w (σ 2) := by dsimp [σ]; linarith
  rw [← tail_comp_perm w σ (1 / (3 : ℕ)) t, tail_eq_sum_surv, tail_eq_sum_surv]
  gcongr with x _
  have h := case_n3_sorted (w := w ∘ σ) (hw (σ 0)) h01 h12 t x
  simpa using h

theorem OMA.solution : OMA.R_is_binval_the_hardest_linear_function_for_the_1_1_ea_witt_s_p_0039_R1.H1 := by
  intro n w t hn1 hn3 hw
  interval_cases n
  · exact case_n1 w hw t
  · exact case_n2 w hw t
  · exact case_n3 w hw t
