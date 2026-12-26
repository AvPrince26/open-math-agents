import OMAReductions.R_oeis_a397150_R1_H3_R1

open OMA.S_oeis_a397150 Filter Set
open scoped Topology

private theorem longer : ∀ m, ∃ t : List ℕ, t ≠ [] ∧ block (m+1) = block m ++ t := by
  intro m
  unfold block
  rw [List.range'_1_concat, List.flatMap_append]
  refine ⟨_, ?_, rfl⟩
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [show 2 + m - 1 = m+1 by omega, List.range'_succ, List.flatMap_cons]
  simp [cfList, cfAux]

private theorem increasing : StrictMono (fun m => (block m).length) := by
  apply strictMono_nat_of_lt_succ
  intro m
  obtain ⟨t, ht, he⟩ := longer m
  simp only [he, List.length_append]
  exact Nat.lt_add_of_pos_right (List.length_pos_iff.mpr ht)

private theorem nextDigit (n : ℕ) : ∃ a : ℕ, 0 < a ∧ s (n+1) = s n ++ [a] := by
  have pos (f p q : ℕ) (h : q ≤ p) : ∀ a ∈ cfAux f p q, 0 < a := by
    induction f generalizing p q with
    | zero => simp [cfAux]
    | succ f ih =>
      by_cases hq : q = 0
      · simp [cfAux, hq]
      rw [cfAux, if_neg hq]
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact Nat.div_pos h (Nat.pos_of_ne_zero hq)
      exact ih q _ (Nat.mod_lt p (Nat.pos_of_ne_zero hq)).le a ha
  have h : n < (block (n+1+2)).length := by
    have := increasing.id_le (n+1+2)
    dsimp at this
    omega
  refine ⟨(block (n+1+2))[n], ?_, ?_⟩
  · have mem := List.getElem_mem h
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp mem
    obtain ⟨j, hj, hj'⟩ := List.mem_flatMap.mp hi
    obtain ⟨k, hk, rfl⟩ := List.mem_range'.mp hj
    exact pos _ i _ (by omega) _ hj'
  · unfold s
    rw [List.take_succ_eq_append_getElem h]
    congr 1
    obtain ⟨t, _, ht⟩ := longer (n+2)
    rw [show n+1+2 = n+2+1 by omega, ht, List.take_append_of_le_length]
    exact le_trans (by omega : n ≤ n+2) (increasing.id_le _)

private theorem nonnegEv (l : List ℕ) : 0 ≤ ev l := by
  induction l with
  | nil => simp [ev]
  | cons a t ih =>
    cases t with
    | nil => simp [ev]
    | cons b t =>
      rw [ev] <;> first | positivity | simp

private theorem evStep (a : ℕ) (l : List ℕ) :
    (ev (0 :: a :: l) : ℝ) = 1 / ((a : ℝ) + ev (0 :: l)) := by
  cases l <;> simp [ev]


private noncomputable def val (n : ℕ) (l : List ℕ) : ℝ := ev ((0 :: s n) ++ l)

-- Composing with one more reciprocal preserves unimodularity.
private theorem matrixRep (n : ℕ) : ∃ p r q d : ℤ,
    1 ≤ q ∧ 0 ≤ d ∧ (n : ℤ) + 1 ≤ q+d ∧ |p*d-r*q| = 1 ∧
    ∀ l, val n l = (p + (r : ℝ) * ev (0 :: l)) / (q + (d : ℝ) * ev (0 :: l)) := by
  induction n with
  | zero =>
    refine ⟨0, 1, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    simp [val, s]
  | succ n ih =>
    obtain ⟨p,r,q,d,hq,hd,hs,hdet,he⟩ := ih
    obtain ⟨a,ha,hsn⟩ := nextDigit n
    have mul : q ≤ q * a := le_mul_of_one_le_right (by omega) (by omega)
    refine ⟨p*a+r, p, q*a+d, q, by omega, by omega, by omega, ?_, ?_⟩
    · rw [show (p*a+r)*q-p*(q*a+d) = -(p*d-r*q) by ring, abs_neg, hdet]
    intro l
    have step : val (n+1) l = val n (a :: l) := by
      simp [val, hsn]
    rw [step, he, evStep]
    push_cast
    have ht : (0 : ℝ) ≤ ev (0 :: l) := by exact_mod_cast nonnegEv _
    have hq' : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have hd' : (0 : ℝ) ≤ d := by exact_mod_cast hd
    field_simp
    ring

private noncomputable def X (n : ℕ) : ℝ := ev (0 :: s n)
private theorem xval (n : ℕ) : X n = val n [] := by simp [X, val]
private noncomputable def Y (n : ℕ) := val n [1]

private theorem ends (n : ℕ) :
    ∃ p q d : ℤ, 1 ≤ q ∧ 0 ≤ d ∧ (n : ℤ) + 1 ≤ q+d ∧ X n = (p : ℝ) / q ∧
      |Y n - X n| = 1 / ((q : ℝ) * (q+d)) := by
  obtain ⟨p,r,q,d,hq,hd,hs,hdet,he⟩ := matrixRep n
  have hx : X n = (p : ℝ) / q := by simp [xval, he, ev]
  have hy : Y n = ((p : ℝ)+r) / (q+d) := by simp [Y, he, ev]
  refine ⟨p,q,d,hq,hd,hs,hx,?_⟩
  have hq' : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hd' : (0 : ℝ) ≤ d := by exact_mod_cast hd
  rw [abs_sub_comm, hx, hy, show (p : ℝ) / q - (p + (r : ℝ)) / (q+d) =
    (p*d-r*(q : ℝ)) / (q * ((q : ℝ)+d)) by field_simp; ring,
    abs_div, abs_of_pos (show (0 : ℝ) < q * ((q : ℝ)+d) by positivity)]
  congr 1
  exact_mod_cast hdet


private theorem width (n : ℕ) :
    0 < |Y n - X n| ∧ |Y n - X n| ≤ 1 / ((n : ℝ) + 1) := by
  obtain ⟨p,q,d,hq,hd,hs,_,hw⟩ := ends n
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hs' : (n : ℝ) + 1 ≤ q + (d : ℝ) := by exact_mod_cast hs
  have h : (0 : ℝ) < q + (d : ℝ) := by linarith
  rw [hw]
  exact ⟨by positivity, one_div_le_one_div_of_le (by positivity)
    (hs'.trans (le_mul_of_one_le_left h.le hq'))⟩

private theorem nextInside (n : ℕ) (l : List ℕ) :
    val (n+1) l ∈ uIcc (X n) (Y n) ∧ val (n+1) l ≠ X n := by
  obtain ⟨p,r,q,d,hq,hd,_,_,he⟩ := matrixRep n
  obtain ⟨a,ha,hsn⟩ := nextDigit n
  have hx : X n = (p : ℝ) / q := by simp [xval, he, ev]
  have hy : Y n = ((p : ℝ)+r) / (q+d) := by simp [Y, he, ev]
  let t : ℝ := ev (0 :: a :: l)
  have ht : 0 < t ∧ t ≤ 1 := by
    have hl : (0 : ℝ) ≤ ev (0 :: l) := by exact_mod_cast nonnegEv _
    have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
    unfold t
    rw [evStep]
    exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
      (by linarith) |>.trans (by norm_num)⟩
  have hq' : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hd' : (0 : ℝ) ≤ d := by exact_mod_cast hd
  let u := t * ((q : ℝ) + d) / (q + (d : ℝ)*t)
  have ht' := ht.1
  have hu : 0 < u := by unfold u; positivity
  have hu' : u ≤ 1 := by
    apply (div_le_one (by positivity : 0 < (q : ℝ) + d*t)).mpr
    nlinarith [ht.2]
  have step : val (n+1) l = val n (a :: l) := by simp [val, hsn]
  have diff : val (n+1) l - X n = (Y n - X n) * u := by
    rw [step, he, hx, hy]
    change ((p : ℝ) + r*t) / (q + d*t) - _ = _
    unfold u
    field_simp
    ring
  constructor
  · rw [mem_uIcc]
    rcases le_total (X n) (Y n) with h | h
    · left
      constructor <;> nlinarith
    · right
      constructor <;> nlinarith
  · exact sub_ne_zero.mp (diff ▸ (mul_ne_zero (abs_pos.mp (width n).1) hu.ne') :
      val (n+1) l - X n ≠ 0)


-- A rational in every interval would have to equal all sufficiently late convergents.
private theorem irrationalLimit (z : ℝ) (hz : ∀ n, z ∈ uIcc (X n) (Y n)) :
    Irrational z := by
  refine (irrational_iff_ne_rational z).mpr ?_
  intro a b hb heq
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have eq (n : ℕ) (hn : b.natAbs ≤ n) : z = X n := by
    obtain ⟨p,q,d,hq,_,hs,hx,hw⟩ := ends n
    have hq' : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have hbig : |(b : ℝ)| < q + (d : ℝ) := by
      exact_mod_cast (show |b| < q + d by rw [← Int.natCast_natAbs]; omega)
    have hd := (abs_nonneg _).trans_lt hbig
    have bound := abs_sub_left_of_mem_uIcc (hz n)
    rw [hw, hx, heq, div_sub_div _ _ hb' hq'.ne', abs_div, abs_mul,
      abs_of_pos hq'] at bound
    have hsmall : |(a : ℝ)*q-p*(b : ℝ)| < 1 := by
      have h := (div_le_div_iff₀ (mul_pos (abs_pos.mpr hb') hq')
        (mul_pos hq' hd)).mp bound
      apply lt_of_mul_lt_mul_right _ hd.le
      apply lt_of_mul_lt_mul_right _ hq'.le
      rw [mul_comm (b : ℝ) (p : ℝ)] at h
      linarith [mul_lt_mul_of_pos_right hbig hq']
    have det : a*q-p*b = 0 := by
      by_contra h
      have h' : (1 : ℝ) ≤ |(a : ℝ)*q-p*(b : ℝ)| := by
        exact_mod_cast Int.one_le_abs h
      exact h'.not_gt hsmall
    rw [heq, hx, div_eq_div_iff hb' hq'.ne']
    exact_mod_cast sub_eq_zero.mp det
  apply (nextInside b.natAbs []).2
  rw [← xval]
  exact
    ((eq (b.natAbs+1) (by omega)).symm.trans (eq b.natAbs le_rfl))

theorem OMA.solution : OMA.R_oeis_a397150_R1_H3_R1.H2 := by
  have nest (n : ℕ) : uIcc (X (n+1)) (Y (n+1)) ⊆ uIcc (X n) (Y n) :=
    uIcc_subset_uIcc (by rw [xval (n+1)]; exact (nextInside n []).1) (nextInside n [1]).1
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    _ nest (fun _ => nonempty_uIcc) isCompact_uIcc (fun _ => isCompact_uIcc.isClosed)
  have inside := mem_iInter.mp hz
  have small (n : ℕ) : |X n - Y n| ≤ 1 := by
    rw [abs_sub_comm]
    exact (width n).2.trans (div_le_self (by norm_num) (by simp))
  have h10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  refine ⟨increasing, ?_, ?_, z, irrationalLimit z inside, ?_, ?_⟩
  · apply monotone_nat_of_le_succ
    intro n
    change -Real.log |X n - Y n| / _ ≤ -Real.log |X (n+1) - Y (n+1)| / _
    rw [abs_sub_comm, abs_sub_comm (X (n+1))]
    exact div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log (width _).1
      (abs_sub_le_of_uIcc_subset_uIcc (nest n)))) h10.le
  · intro n
    exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos (abs_nonneg _) (small n))) h10.le
  · change Tendsto X atTop (𝓝 z)
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _)
      (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact (abs_sub_left_of_mem_uIcc (inside n)).trans (width n).2
  · intro n
    refine ⟨?_, small n, inside n⟩
    intro h
    have he : Y n = X n := by exact congrArg (fun r : ℚ => (r : ℝ)) h.symm
    exact (abs_pos.mp (width n).1) (sub_eq_zero.mpr he)

