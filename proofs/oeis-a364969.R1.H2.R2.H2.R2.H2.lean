import OMAReductions.R_oeis_a364969_R1_H2_R2_H2_R2

/-!
# Rank Coverage for OEIS A364969 (`oeis-a364969.R1.H2.R2.H2.R2.H2`)

Proves `OMA.R_oeis_a364969_R1_H2_R2_H2_R2.H2`: for every odd `t ≥ 31` such that
all occurrences of `2` in `(31, t]` lie at even indices, every positive integer `z`
up to `7` (for `t < 73`) or up to `min ((pre t).count 1) ((pre t).count 2)` (for
`73 ≤ t`) appears at least twice in `pre t`.

Proof outline:
1. Compute `pre 31` and `pre 73` in bounded 10-step chunks, verifying that `1..7`
   each occur at least twice in `pre 31`, `1..10` each occur at least twice in
   `pre 73`, `(pre 31).count 1 = 7`, and `(pre 31).count 2 = 10`.
2. Show that for every odd index `n ≥ 3`, `2 ≤ a n`, because `a (n - 1) = a (a (n - 2))`
   already appeared at index `a (n - 2) < n - 1`. Thus `1` never occurs at an odd
   index `≥ 3`.
3. For `73 ≤ t` and `11 ≤ z ≤ min ((pre t).count 1) ((pre t).count 2)`, the first
   indices `m₁, m₂ ∈ (31, t]` where the counts of `1` and `2` reach `z` are both
   even (and hence `< t`) with `a m₁ = 1 ≠ 2 = a m₂`. Their odd successors
   `m₁ + 1 ≠ m₂ + 1` in `[1, t]` both evaluate to `z`, giving `2 ≤ (pre t).count z`.
-/

namespace A364969RankCover

open OMA.S_oeis_a364969
open OMA.R_oeis_a364969_R1_H2_R2

private def preStep (m : ℕ) (l : List ℕ) : List ℕ :=
  if m = 0 then [1]
  else if (m + 1) % 2 = 0 then l ++ [l.getD (l.getLastD 0 - 1) 0]
  else l ++ [l.count (l.getLastD 0)]

private def preRun : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, l => l
  | k + 1, m, l => preRun k (m + 1) (preStep m l)

private lemma preRun_eq (k m : ℕ) : preRun k m (pre m) = pre (m + k) := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    change preRun k (m + 1) (pre (m + 1)) = pre (m + (k + 1))
    rw [ih (m + 1)]
    congr 1
    omega

private lemma pre_10 : pre 10 = [1, 1, 2, 1, 3, 2, 2, 1, 4, 1] := by
  rw [show (10 : ℕ) = 0 + 10 from rfl, ← preRun_eq 10 0]
  decide

private lemma pre_20 :
    pre 20 = [1, 1, 2, 1, 3, 2, 2, 1, 4, 1, 5, 3, 2, 1, 6, 2, 5, 3, 3, 2] := by
  rw [show (20 : ℕ) = 10 + 10 from rfl, ← preRun_eq 10 10, pre_10]
  decide

private lemma pre_31 :
    pre 31 = [1, 1, 2, 1, 3, 2, 2, 1, 4, 1, 5, 3, 2, 1, 6, 2, 5, 3, 3, 2,
              6, 2, 7, 2, 8, 1, 7, 2, 9, 4, 2] := by
  rw [show (31 : ℕ) = 20 + 11 from rfl, ← preRun_eq 11 20, pre_20]
  decide

private lemma pre_42 :
    pre 42 = [1, 1, 2, 1, 3, 2, 2, 1, 4, 1, 5, 3, 2, 1, 6, 2, 5, 3, 3, 2,
              6, 2, 7, 2, 8, 1, 7, 2, 9, 4, 2, 1, 8, 1, 9, 4, 3, 2, 11, 5, 3, 2] := by
  rw [show (42 : ℕ) = 31 + 11 from rfl, ← preRun_eq 11 31, pre_31]
  decide

private lemma pre_53 :
    pre 53 = [1, 1, 2, 1, 3, 2, 2, 1, 4, 1, 5, 3, 2, 1, 6, 2, 5, 3, 3, 2,
              6, 2, 7, 2, 8, 1, 7, 2, 9, 4, 2, 1, 8, 1, 9, 4, 3, 2, 11, 5, 3, 2,
              12, 3, 7, 2, 13, 2, 14, 1, 10, 1, 11] := by
  rw [show (53 : ℕ) = 42 + 11 from rfl, ← preRun_eq 11 42, pre_42]
  decide

private lemma pre_63 :
    pre 63 = [1, 1, 2, 1, 3, 2, 2, 1, 4, 1, 5, 3, 2, 1, 6, 2, 5, 3, 3, 2,
              6, 2, 7, 2, 8, 1, 7, 2, 9, 4, 2, 1, 8, 1, 9, 4, 3, 2, 11, 5, 3, 2,
              12, 3, 7, 2, 13, 2, 14, 1, 10, 1, 11, 5, 4, 1, 12, 3, 8, 1, 13, 2, 15] := by
  rw [show (63 : ℕ) = 53 + 10 from rfl, ← preRun_eq 10 53, pre_53]
  decide

private lemma pre_73 :
    pre 73 = [1, 1, 2, 1, 3, 2, 2, 1, 4, 1, 5, 3, 2, 1, 6, 2, 5, 3, 3, 2,
              6, 2, 7, 2, 8, 1, 7, 2, 9, 4, 2, 1, 8, 1, 9, 4, 3, 2, 11, 5, 3, 2,
              12, 3, 7, 2, 13, 2, 14, 1, 10, 1, 11, 5, 4, 1, 12, 3, 8, 1, 13, 2, 15,
              6, 3, 2, 16, 2, 17, 5, 5, 3, 10] := by
  rw [show (73 : ℕ) = 63 + 10 from rfl, ← preRun_eq 10 63, pre_63]
  decide

private lemma count_mono (x : ℕ) : Monotone (fun m => (pre m).count x) := by
  apply monotone_nat_of_le_succ
  intro m
  change (pre m).count x ≤ (pre (m + 1)).count x
  rw [cnt_succ]
  omega

private lemma pre31_small (z : ℕ) (h1 : 1 ≤ z) (h7 : z ≤ 7) : 2 ≤ (pre 31).count z := by
  rw [pre_31]
  interval_cases z <;> decide

private lemma pre73_small (z : ℕ) (h1 : 1 ≤ z) (h10 : z ≤ 10) : 2 ≤ (pre 73).count z := by
  rw [pre_73]
  interval_cases z <;> decide

private lemma pre31_count_one : (pre 31).count 1 = 7 := by
  rw [pre_31]; decide

private lemma pre31_count_two : (pre 31).count 2 = 10 := by
  rw [pre_31]; decide

private lemma a_odd_ge_two {n : ℕ} (hn : 3 ≤ n) (hodd : n % 2 ≠ 0) : 2 ≤ a n := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 2 := ⟨n - 2, by omega⟩
  have hr1 : 1 ≤ r := by omega
  obtain ⟨hb1, hb2⟩ := bounds r hr1
  have heven : a (r + 1) = a (a r) := even_step hr1 (by omega) hb1 hb2
  have hodd_val : a (r + 2) = (pre (r + 1)).count (a (r + 1)) := odd_step (by omega) hodd
  rw [hodd_val, cnt_succ, if_pos rfl, heven]
  have hpos : 0 < (pre r).count (a (a r)) := List.count_pos_iff.mpr (mem_pre hb1 hb2)
  omega

private lemma exists_first_count_hit {v t z : ℕ}
    (hlo : (pre 31).count v < z) (hhi : z ≤ (pre t).count v) :
    ∃ m : ℕ, 31 < m ∧ m ≤ t ∧ a m = v ∧ (pre m).count v = z := by
  classical
  have hex : ∃ n, z ≤ (pre n).count v := ⟨t, hhi⟩
  let m := Nat.find hex
  have hm_ge : z ≤ (pre m).count v := Nat.find_spec hex
  have hm_le : m ≤ t := Nat.find_min' hex hhi
  have hm_gt : 31 < m := by
    by_contra hle
    have hle' : m ≤ 31 := by omega
    have hmon : (pre m).count v ≤ (pre 31).count v := count_mono v hle'
    omega
  obtain ⟨r, hr⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  have hr_lt : (pre r).count v < z :=
    Nat.lt_of_not_ge (Nat.find_min hex (show r < m by omega))
  have hm_succ : (pre m).count v = (pre r).count v + if a m = v then 1 else 0 := by
    rw [hr, cnt_succ]
  have ham : a m = v := by
    by_contra hne
    rw [if_neg hne] at hm_succ
    omega
  have hmeq : (pre m).count v = z := by
    rw [if_pos ham] at hm_succ
    omega
  exact ⟨m, hm_gt, hm_le, ham, hmeq⟩

private lemma count_ge_two_of_two_hits {t z i₁ i₂ : ℕ}
    (h1 : 1 ≤ i₁) (h2 : 1 ≤ i₂) (hi₁ : i₁ ≤ t) (hi₂ : i₂ ≤ t) (hne : i₁ ≠ i₂)
    (ha₁ : a i₁ = z) (ha₂ : a i₂ = z) : 2 ≤ (pre t).count z := by
  have ordered : ∀ {p q : ℕ}, 1 ≤ p → p < q → q ≤ t → a p = z → a q = z →
      2 ≤ (pre t).count z := by
    intro p q hp hpq hqt hap haq
    have hpos : 1 ≤ (pre p).count z := by
      have : 0 < (pre p).count (a p) := List.count_pos_iff.mpr (mem_pre hp le_rfl)
      rw [hap] at this; omega
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    have hpr : (pre p).count z ≤ (pre r).count z := count_mono z (by omega)
    have hq : 2 ≤ (pre (r + 1)).count z := by
      rw [cnt_succ, if_pos haq]
      omega
    exact hq.trans (count_mono z hqt)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ordered h1 hlt hi₂ ha₁ ha₂
  · exact ordered h2 hgt hi₁ ha₂ ha₁

end A364969RankCover

theorem OMA.solution : OMA.R_oeis_a364969_R1_H2_R2_H2_R2.H2 := by
  open A364969RankCover OMA.S_oeis_a364969 OMA.R_oeis_a364969_R1_H2_R2 in
  intro t ht31 htodd h2even z hz1 hzle
  by_cases ht73 : t < 73
  · rw [if_pos ht73] at hzle
    exact (pre31_small z hz1 hzle).trans (count_mono z ht31)
  · rw [if_neg ht73] at hzle
    have h73t : 73 ≤ t := by omega
    by_cases hz10 : z ≤ 10
    · exact (pre73_small z hz1 hz10).trans (count_mono z h73t)
    · have hz11 : 11 ≤ z := by omega
      have hz_c1 : z ≤ (pre t).count 1 := hzle.trans (min_le_left _ _)
      have hz_c2 : z ≤ (pre t).count 2 := hzle.trans (min_le_right _ _)
      obtain ⟨m₁, hm₁_gt, hm₁_le, ham₁, hcnt₁⟩ :=
        exists_first_count_hit (by rw [pre31_count_one]; omega) hz_c1
      obtain ⟨m₂, hm₂_gt, hm₂_le, ham₂, hcnt₂⟩ :=
        exists_first_count_hit (by rw [pre31_count_two]; omega) hz_c2
      have hm₁_even : m₁ % 2 = 0 := by
        by_contra hodd1
        have hge2 := a_odd_ge_two (by omega : 3 ≤ m₁) hodd1
        omega
      have hm₂_even : m₂ % 2 = 0 := h2even m₂ hm₂_gt hm₂_le ham₂
      have hm₁_lt : m₁ < t := lt_of_le_of_ne hm₁_le (fun h => by subst h; omega)
      have hm₂_lt : m₂ < t := lt_of_le_of_ne hm₂_le (fun h => by subst h; omega)
      have ha_s1 : a (m₁ + 1) = z := by
        rw [odd_step (by omega) (by omega), ham₁, hcnt₁]
      have ha_s2 : a (m₂ + 1) = z := by
        rw [odd_step (by omega) (by omega), ham₂, hcnt₂]
      have hne : m₁ + 1 ≠ m₂ + 1 := by
        intro heq
        have hm_eq : m₁ = m₂ := by omega
        rw [hm_eq, ham₂] at ham₁
        omega
      exact count_ge_two_of_two_hits (by omega) (by omega) (by omega) (by omega) hne ha_s1 ha_s2
