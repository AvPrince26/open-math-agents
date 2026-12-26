import OMAReductions.R_oeis_a347770_R1_H2_R1

namespace OMA.Proof_oeis_a347770_R1_H2_R1_H1

open OMA.S_oeis_a347770

private def sFast (m : ℕ) : ℕ :=
  ((List.range m).filter (fun d => m % d == 0)).sum

private lemma list_sum_toFinset : ∀ (l : List ℕ), l.Nodup → ∑ x ∈ l.toFinset, x = l.sum
  | [], _ => by simp
  | a :: as, h => by
    simp only [List.nodup_cons] at h
    simp only [List.toFinset_cons, List.sum_cons]
    rw [Finset.sum_insert (by simp [h.1]), list_sum_toFinset as h.2]

private lemma s_eq_sFast (m : ℕ) : s m = sFast m := by
  unfold s sFast
  have hset : Nat.properDivisors m = ((List.range m).filter (fun d => m % d == 0)).toFinset := by
    ext d
    simp only [Nat.mem_properDivisors, List.mem_toFinset, List.mem_filter, List.mem_range,
      beq_iff_eq, Nat.dvd_iff_mod_eq_zero]
    tauto
  have hnd : ((List.range m).filter (fun d => m % d == 0)).Nodup :=
    List.Nodup.filter _ List.nodup_range
  rw [hset, list_sum_toFinset _ hnd]

private lemma s_step {m v : ℕ} (h : sFast m = v) : s m = v := by
  rw [s_eq_sFast, h]

private lemma iter_fix {f : ℕ → ℕ} {a : ℕ} (ha : f a = a) : ∀ m : ℕ, f^[m] a = a
  | 0 => rfl
  | m + 1 => by rw [Function.iterate_succ_apply, ha, iter_fix ha m]

private lemma iter_reach_fix {n t a : ℕ} (h1 : s^[t] n = a) (h2 : s a = a)
    {k : ℕ} (hk : t ≤ k) : s^[k] n = a := by
  have hadd : k = (k - t) + t := by omega
  rw [hadd, Function.iterate_add_apply, h1, iter_fix h2]

private lemma no_cycle_of_fix {n t a : ℕ} (h1 : s^[t] n = a) (h2 : s a = a) (hne : a ≠ n)
    (hsmall : ∀ k : ℕ, 1 ≤ k → k < t → s^[k] n ≠ n)
    {k : ℕ} (hk : 1 ≤ k) (hcy : s^[k] n = n) : False := by
  by_cases hle : t ≤ k
  · exact hne ((iter_reach_fix h1 h2 hle).symm.trans hcy)
  · exact hsmall k hk (by omega) hcy

private lemma s_0 : s 0 = 0 := s_step (by decide)
private lemma s_1 : s 1 = 0 := s_step (by decide)
private lemma s_3 : s 3 = 1 := s_step (by decide)
private lemma s_4 : s 4 = 3 := s_step (by decide)
private lemma s_6 : s 6 = 6 := s_step (by decide)
private lemma s_7 : s 7 = 1 := s_step (by decide)
private lemma s_8 : s 8 = 7 := s_step (by decide)
private lemma s_9 : s 9 = 4 := s_step (by decide)
private lemma s_10 : s 10 = 8 := s_step (by decide)
private lemma s_11 : s 11 = 1 := s_step (by decide)
private lemma s_12 : s 12 = 16 := s_step (by decide)
private lemma s_14 : s 14 = 10 := s_step (by decide)
private lemma s_15 : s 15 = 9 := s_step (by decide)
private lemma s_16 : s 16 = 15 := s_step (by decide)
private lemma s_18 : s 18 = 21 := s_step (by decide)
private lemma s_21 : s 21 = 11 := s_step (by decide)
private lemma s_25 : s 25 = 6 := s_step (by decide)
private lemma s_40 : s 40 = 50 := s_step (by decide)
private lemma s_41 : s 41 = 1 := s_step (by decide)
private lemma s_43 : s 43 = 1 := s_step (by decide)
private lemma s_49 : s 49 = 8 := s_step (by decide)
private lemma s_50 : s 50 = 43 := s_step (by decide)
private lemma s_63 : s 63 = 41 := s_step (by decide)
private lemma s_64 : s 64 = 63 := s_step (by decide)
private lemma s_76 : s 76 = 64 := s_step (by decide)
private lemma s_81 : s 81 = 40 := s_step (by decide)
private lemma s_92 : s 92 = 76 := s_step (by decide)
private lemma s_121 : s 121 = 12 := s_step (by decide)
private lemma s_169 : s 169 = 14 := s_step (by decide)
private lemma s_178 : s 178 = 92 := s_step (by decide)
private lemma s_225 : s 225 = 178 := s_step (by decide)
private lemma s_289 : s 289 = 18 := s_step (by decide)

private lemma no_cy_1 {k : ℕ} (hk : 1 ≤ k) (hcy : s^[k] 1 = 1) : False :=
  no_cycle_of_fix (t := 1) (a := 0) (by simpa using s_1) s_0 (by decide)
    (by intro m hm1 hm2; omega) hk hcy

private lemma no_cy_9 {k : ℕ} (hk : 1 ≤ k) (hcy : s^[k] 9 = 9) : False :=
  no_cycle_of_fix (t := 4) (a := 0)
    (by change s (s (s (s 9))) = 0; rw [s_9, s_4, s_3, s_1]) s_0 (by decide)
    (by intro m hm1 hm2; interval_cases m
        · change s 9 ≠ 9; rw [s_9]; decide
        · change s (s 9) ≠ 9; rw [s_9, s_4]; decide
        · change s (s (s 9)) ≠ 9; rw [s_9, s_4, s_3]; decide) hk hcy

private lemma no_cy_25 {k : ℕ} (hk : 1 ≤ k) (hcy : s^[k] 25 = 25) : False :=
  no_cycle_of_fix (t := 1) (a := 6) (by simpa using s_25) s_6 (by decide)
    (by intro m hm1 hm2; omega) hk hcy

private lemma no_cy_49 {k : ℕ} (hk : 1 ≤ k) (hcy : s^[k] 49 = 49) : False :=
  no_cycle_of_fix (t := 4) (a := 0)
    (by change s (s (s (s 49))) = 0; rw [s_49, s_8, s_7, s_1]) s_0 (by decide)
    (by intro m hm1 hm2; interval_cases m
        · change s 49 ≠ 49; rw [s_49]; decide
        · change s (s 49) ≠ 49; rw [s_49, s_8]; decide
        · change s (s (s 49)) ≠ 49; rw [s_49, s_8, s_7]; decide) hk hcy

private lemma no_cy_81 {k : ℕ} (hk : 1 ≤ k) (hcy : s^[k] 81 = 81) : False :=
  no_cycle_of_fix (t := 5) (a := 0)
    (by change s (s (s (s (s 81)))) = 0; rw [s_81, s_40, s_50, s_43, s_1]) s_0 (by decide)
    (by intro m hm1 hm2; interval_cases m
        · change s 81 ≠ 81; rw [s_81]; decide
        · change s (s 81) ≠ 81; rw [s_81, s_40]; decide
        · change s (s (s 81)) ≠ 81; rw [s_81, s_40, s_50]; decide
        · change s (s (s (s 81))) ≠ 81; rw [s_81, s_40, s_50, s_43]; decide) hk hcy

private lemma no_cy_121 {k : ℕ} (hk : 1 ≤ k) (hcy : s^[k] 121 = 121) : False :=
  no_cycle_of_fix (t := 8) (a := 0)
    (by change s (s (s (s (s (s (s (s 121))))))) = 0; rw [s_121, s_12, s_16, s_15, s_9, s_4, s_3, s_1]) s_0
    (by decide)
    (by intro m hm1 hm2; interval_cases m
        · change s 121 ≠ 121; rw [s_121]; decide
        · change s (s 121) ≠ 121; rw [s_121, s_12]; decide
        · change s (s (s 121)) ≠ 121; rw [s_121, s_12, s_16]; decide
        · change s (s (s (s 121))) ≠ 121; rw [s_121, s_12, s_16, s_15]; decide
        · change s (s (s (s (s 121)))) ≠ 121; rw [s_121, s_12, s_16, s_15, s_9]; decide
        · change s (s (s (s (s (s 121))))) ≠ 121; rw [s_121, s_12, s_16, s_15, s_9, s_4]; decide
        · change s (s (s (s (s (s (s 121)))))) ≠ 121; rw [s_121, s_12, s_16, s_15, s_9, s_4, s_3]; decide)
    hk hcy

private lemma no_cy_169 {k : ℕ} (hk : 1 ≤ k) (hcy : s^[k] 169 = 169) : False :=
  no_cycle_of_fix (t := 6) (a := 0)
    (by change s (s (s (s (s (s 169))))) = 0; rw [s_169, s_14, s_10, s_8, s_7, s_1]) s_0 (by decide)
    (by intro m hm1 hm2; interval_cases m
        · change s 169 ≠ 169; rw [s_169]; decide
        · change s (s 169) ≠ 169; rw [s_169, s_14]; decide
        · change s (s (s 169)) ≠ 169; rw [s_169, s_14, s_10]; decide
        · change s (s (s (s 169))) ≠ 169; rw [s_169, s_14, s_10, s_8]; decide
        · change s (s (s (s (s 169)))) ≠ 169; rw [s_169, s_14, s_10, s_8, s_7]; decide) hk hcy

private lemma no_cy_225 {k : ℕ} (hk : 1 ≤ k) (hcy : s^[k] 225 = 225) : False :=
  no_cycle_of_fix (t := 8) (a := 0)
    (by change s (s (s (s (s (s (s (s 225))))))) = 0; rw [s_225, s_178, s_92, s_76, s_64, s_63, s_41, s_1]) s_0
    (by decide)
    (by intro m hm1 hm2; interval_cases m
        · change s 225 ≠ 225; rw [s_225]; decide
        · change s (s 225) ≠ 225; rw [s_225, s_178]; decide
        · change s (s (s 225)) ≠ 225; rw [s_225, s_178, s_92]; decide
        · change s (s (s (s 225))) ≠ 225; rw [s_225, s_178, s_92, s_76]; decide
        · change s (s (s (s (s 225)))) ≠ 225; rw [s_225, s_178, s_92, s_76, s_64]; decide
        · change s (s (s (s (s (s 225))))) ≠ 225; rw [s_225, s_178, s_92, s_76, s_64, s_63]; decide
        · change s (s (s (s (s (s (s 225)))))) ≠ 225; rw [s_225, s_178, s_92, s_76, s_64, s_63, s_41]; decide)
    hk hcy

private lemma no_cy_289 {k : ℕ} (hk : 1 ≤ k) (hcy : s^[k] 289 = 289) : False :=
  no_cycle_of_fix (t := 5) (a := 0)
    (by change s (s (s (s (s 289)))) = 0; rw [s_289, s_18, s_21, s_11, s_1]) s_0 (by decide)
    (by intro m hm1 hm2; interval_cases m
        · change s 289 ≠ 289; rw [s_289]; decide
        · change s (s 289) ≠ 289; rw [s_289, s_18]; decide
        · change s (s (s 289)) ≠ 289; rw [s_289, s_18, s_21]; decide
        · change s (s (s (s 289))) ≠ 289; rw [s_289, s_18, s_21, s_11]; decide) hk hcy

end OMA.Proof_oeis_a347770_R1_H2_R1_H1

open OMA.S_oeis_a347770 OMA.Proof_oeis_a347770_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a347770_R1_H2_R1.H1 := by
  intro n k j hle hk hcy _ hodd hsq
  rcases hsq with ⟨r, rfl⟩
  have hrm : r % 2 = 1 := by
    rcases hodd with ⟨m, hm⟩
    by_contra hr
    have hre : r % 2 = 0 := by omega
    have : (r * r) % 2 = 0 := by rw [Nat.mul_mod, hre]
    omega
  have hrle : r ≤ 17 := by nlinarith
  have hrpos : 1 ≤ r := by omega
  interval_cases r
  · exact (no_cy_1 hk (by simpa using hcy)).elim
  · omega
  · exact (no_cy_9 hk (by simpa using hcy)).elim
  · omega
  · exact (no_cy_25 hk (by simpa using hcy)).elim
  · omega
  · exact (no_cy_49 hk (by simpa using hcy)).elim
  · omega
  · exact (no_cy_81 hk (by simpa using hcy)).elim
  · omega
  · exact (no_cy_121 hk (by simpa using hcy)).elim
  · omega
  · exact (no_cy_169 hk (by simpa using hcy)).elim
  · omega
  · exact (no_cy_225 hk (by simpa using hcy)).elim
  · omega
  · exact (no_cy_289 hk (by simpa using hcy)).elim
