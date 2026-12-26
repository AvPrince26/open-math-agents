import OMAReductions.R_oeis_a357082_R1_H3_R1_H2_R1

/-!
# Binary power-of-two infix preservation

For any `k`, `bin (2^k) = 1 :: replicate k 0`, while every positive `x < 2 * 2^k` has
`bin x = 1 :: tail` of length at most `k + 1`. An infix `bin (2^k)` in `w ++ bin x`
cannot straddle the boundary (index `w.length` would be both `0` and `1`), cannot lie
inside `w` by hypothesis, and if it lies inside `bin x` then length equality forces
`bin (2^k) = bin x`, hence `x = 2^k`.
-/

open OMA.S_oeis_a357082 List

private lemma bin_pow_two (k : ℕ) : bin (2 ^ k) = 1 :: List.replicate k 0 := by
  induction k with
  | zero =>
    unfold bin
    decide
  | succ k ih =>
    have hne : 2 ^ (k + 1) ≠ 0 := pow_ne_zero _ (by decide)
    have hpos : 0 < 2 ^ (k + 1) := Nat.pos_of_ne_zero hne
    have hmod : 2 ^ (k + 1) % 2 = 0 := by
      rw [pow_succ']
      omega
    have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by
      rw [pow_succ']
      omega
    have hk : 2 ^ k ≠ 0 := pow_ne_zero _ (by decide)
    unfold bin at ih ⊢
    rw [if_neg hne, Nat.digits_def' (by decide : 1 < 2) hpos, hmod, hdiv, reverse_cons]
    rw [if_neg hk] at ih
    rw [ih, cons_append, replicate_succ']

private lemma bin_head_one {x : ℕ} (hx : 0 < x) : ∃ t : List ℕ, bin x = 1 :: t := by
  unfold bin
  rw [if_neg hx.ne']
  have hne : Nat.digits 2 x ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hx.ne'
  have hrev_ne : (Nat.digits 2 x).reverse ≠ [] := by simpa using hne
  cases h : (Nat.digits 2 x).reverse with
  | nil => exact (hrev_ne h).elim
  | cons d t =>
    refine ⟨t, ?_⟩
    have hlast : (Nat.digits 2 x).getLast hne = d := by
      have := List.head_reverse (l := Nat.digits 2 x) hrev_ne
      simp [h] at this
      exact this.symm
    have hd_ne : d ≠ 0 := by
      rw [← hlast]
      exact Nat.getLast_digit_ne_zero 2 hx.ne'
    have hd_lt : d < 2 := by
      have hmem : d ∈ Nat.digits 2 x := by
        rw [← hlast]
        exact List.getLast_mem hne
      exact Nat.digits_lt_base (by decide : 1 < 2) hmem
    have hd1 : d = 1 := by omega
    rw [hd1]

private lemma bin_length_le {k x : ℕ} (hx : 0 < x) (hlt : x < 2 * 2 ^ k) :
    (bin x).length ≤ k + 1 := by
  unfold bin
  rw [if_neg hx.ne', length_reverse]
  by_contra h
  push Not at h
  have hpow := Nat.base_pow_length_digits_le 2 x (by decide : 1 < 2) hx.ne'
  have hle : 2 ^ (k + 2) ≤ 2 ^ (Nat.digits 2 x).length :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have h2 : 2 ^ (k + 2) = 2 * (2 * 2 ^ k) := by
    rw [pow_succ', pow_succ']
  omega

private lemma bin_inj {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (h : bin x = bin y) : x = y := by
  unfold bin at h
  rw [if_neg hx.ne', if_neg hy.ne'] at h
  have hdig : Nat.digits 2 x = Nat.digits 2 y := List.reverse_injective h
  have := congrArg (Nat.ofDigits 2) hdig
  rwa [Nat.ofDigits_digits, Nat.ofDigits_digits] at this

theorem OMA.solution : OMA.R_oeis_a357082_R1_H3_R1_H2_R1.H1 := by
  intro k w x hx hlt hne hw hinfix
  rcases hinfix with ⟨s, t, hst⟩
  have hpow : bin (2 ^ k) = 1 :: List.replicate k 0 := bin_pow_two k
  have hlen_p : (bin (2 ^ k)).length = k + 1 := by simp [hpow]
  have hlen_x : (bin x).length ≤ k + 1 := bin_length_le hx hlt
  obtain ⟨bx, hbx⟩ := bin_head_one hx
  by_cases h1 : s.length + (k + 1) ≤ w.length
  · apply hw
    refine ⟨s, (w.drop (s.length + (k + 1))), ?_⟩
    have htake : (s ++ bin (2 ^ k) ++ t).take (s.length + (k + 1)) =
        (w ++ bin x).take (s.length + (k + 1)) := congrArg (List.take (s.length + (k + 1))) hst
    have hlhs : (s ++ bin (2 ^ k) ++ t).take (s.length + (k + 1)) = s ++ bin (2 ^ k) := by
      rw [List.take_append_of_le_length (by simp [hlen_p]),
          List.take_of_length_le (by simp [hlen_p])]
    have hrhs : (w ++ bin x).take (s.length + (k + 1)) = w.take (s.length + (k + 1)) :=
      List.take_append_of_le_length h1
    rw [hlhs, hrhs] at htake
    rw [htake, List.take_append_drop]
  · by_cases h2 : w.length ≤ s.length
    · have hdrop : (s ++ bin (2 ^ k) ++ t).drop w.length = (w ++ bin x).drop w.length :=
        congrArg (List.drop w.length) hst
      rw [List.drop_left] at hdrop
      rw [List.append_assoc, List.drop_append_of_le_length h2] at hdrop
      have hlen_eq := congrArg List.length hdrop
      simp only [List.length_append, hlen_p] at hlen_eq
      have hs0 : (s.drop w.length).length = 0 := by omega
      have ht0 : t.length = 0 := by omega
      have hsnil : s.drop w.length = [] := List.eq_nil_of_length_eq_zero hs0
      have htnil : t = [] := List.eq_nil_of_length_eq_zero ht0
      rw [hsnil, htnil, List.nil_append, List.append_nil] at hdrop
      exact hne (bin_inj (pow_pos (by decide : 0 < 2) k) hx hdrop).symm
    · have hidx_lt : w.length < (w ++ bin x).length := by
        simp [hbx]
      have hget := congrArg (fun l : List ℕ => l[w.length]?) hst
      have hrhs : (w ++ bin x)[w.length]? = some 1 := by
        rw [List.getElem?_append_right (le_rfl), Nat.sub_self, hbx]
        rfl
      have hsw : s.length < w.length := by omega
      have hwl : w.length < (s ++ bin (2 ^ k)).length := by
        simp only [List.length_append, hlen_p]
        omega
      have hlhs : (s ++ bin (2 ^ k) ++ t)[w.length]? = some 0 := by
        rw [List.getElem?_append_left hwl, List.getElem?_append_right hsw.le, hpow]
        have hpos_d : 0 < w.length - s.length := by omega
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos_d.ne'
        rw [hm]
        simp only [List.getElem?_cons_succ]
        rw [List.getElem?_replicate]
        rw [if_pos (by omega)]
      rw [hlhs, hrhs] at hget
      exact absurd (Option.some.inj hget) (by decide)
