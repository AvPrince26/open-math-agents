import OMAReductions.R_mo_454107_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_454107_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

private noncomputable def laguerre (k : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * u ^ j / (Nat.factorial j : ℝ)

private lemma sum_range_Icc_swap (N : ℕ) (g : ℕ → ℕ → ℝ) :
    (∑ k ∈ Finset.range (N + 1), ∑ m ∈ Finset.Icc k N, g k m) =
      ∑ m ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (m + 1), g k m := by
  have hlhs : ∀ k ∈ Finset.range (N + 1),
      (∑ m ∈ Finset.Icc k N, g k m) =
        ∑ m ∈ Finset.range (N + 1), if k ≤ m then g k m else 0 := by
    intro k _
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext m
    simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
    omega
  have hrhs : ∀ m ∈ Finset.range (N + 1),
      (∑ k ∈ Finset.range (m + 1), g k m) =
        ∑ k ∈ Finset.range (N + 1), if k ≤ m then g k m else 0 := by
    intro m hm
    rw [Finset.mem_range] at hm
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext k
    simp only [Finset.mem_range, Finset.mem_filter]
    omega
  calc
    (∑ k ∈ Finset.range (N + 1), ∑ m ∈ Finset.Icc k N, g k m)
        = ∑ k ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N + 1), if k ≤ m then g k m else 0 :=
          Finset.sum_congr rfl hlhs
    _ = ∑ m ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1), if k ≤ m then g k m else 0 :=
          Finset.sum_comm
    _ = ∑ m ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (m + 1), g k m :=
          Finset.sum_congr rfl fun m hm => (hrhs m hm).symm

private lemma sum_Icc_choose_mul (s : ℝ) {m j : ℕ} (hjm : j ≤ m) :
    (∑ k ∈ Finset.Icc j m, s ^ k * (Nat.choose m k : ℝ) * (Nat.choose k j : ℝ)) =
      (Nat.choose m j : ℝ) * s ^ j * (s + 1) ^ (m - j) := by
  have hterm : ∀ k ∈ Finset.Icc j m,
      s ^ k * (Nat.choose m k : ℝ) * (Nat.choose k j : ℝ) =
        (Nat.choose m j : ℝ) * s ^ j * (s ^ (k - j) * (Nat.choose (m - j) (k - j) : ℝ)) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hjk : j ≤ k := hk.1
    have hch : (Nat.choose m k : ℝ) * (Nat.choose k j : ℝ) =
        (Nat.choose m j : ℝ) * (Nat.choose (m - j) (k - j) : ℝ) := by
      exact_mod_cast Nat.choose_mul hjk
    have hpow : s ^ k = s ^ j * s ^ (k - j) := by
      rw [← pow_add, Nat.add_sub_of_le hjk]
    calc
      s ^ k * (Nat.choose m k : ℝ) * (Nat.choose k j : ℝ)
          = s ^ k * ((Nat.choose m k : ℝ) * (Nat.choose k j : ℝ)) := by ring
      _ = (s ^ j * s ^ (k - j)) * ((Nat.choose m j : ℝ) * (Nat.choose (m - j) (k - j) : ℝ)) := by
            rw [hpow, hch]
      _ = (Nat.choose m j : ℝ) * s ^ j * (s ^ (k - j) * (Nat.choose (m - j) (k - j) : ℝ)) := by
            ring
  have hreindex :
      (∑ k ∈ Finset.Icc j m, s ^ (k - j) * (Nat.choose (m - j) (k - j) : ℝ)) =
        ∑ r ∈ Finset.range (m - j + 1), s ^ r * (Nat.choose (m - j) r : ℝ) := by
    symm
    refine Finset.sum_bij (fun r _ => j + r) ?_ ?_ ?_ ?_
    · intro r hr
      rw [Finset.mem_range] at hr
      rw [Finset.mem_Icc]
      omega
    · intro r1 _ r2 _ h
      omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      refine ⟨k - j, ?_, by omega⟩
      rw [Finset.mem_range]
      omega
    · intro r _
      simp
  have hbinom :
      (∑ r ∈ Finset.range (m - j + 1), s ^ r * (Nat.choose (m - j) r : ℝ)) =
        (s + 1) ^ (m - j) := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp
  calc
    (∑ k ∈ Finset.Icc j m, s ^ k * (Nat.choose m k : ℝ) * (Nat.choose k j : ℝ))
        = ∑ k ∈ Finset.Icc j m,
            (Nat.choose m j : ℝ) * s ^ j * (s ^ (k - j) * (Nat.choose (m - j) (k - j) : ℝ)) :=
          Finset.sum_congr rfl hterm
    _ = (Nat.choose m j : ℝ) * s ^ j *
          ∑ k ∈ Finset.Icc j m, s ^ (k - j) * (Nat.choose (m - j) (k - j) : ℝ) := by
          rw [← Finset.mul_sum]
    _ = (Nat.choose m j : ℝ) * s ^ j *
          ∑ r ∈ Finset.range (m - j + 1), s ^ r * (Nat.choose (m - j) r : ℝ) := by
          rw [hreindex]
    _ = (Nat.choose m j : ℝ) * s ^ j * (s + 1) ^ (m - j) := by
          rw [hbinom]

private lemma sum_pow_choose_laguerre (s : ℝ) (m : ℕ) (u : ℝ) :
    (∑ k ∈ Finset.range (m + 1), s ^ k * (Nat.choose m k : ℝ) * laguerre k u) =
      ∑ j ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ j * (Nat.choose m j : ℝ) * s ^ j * (s + 1) ^ (m - j) *
          u ^ j / (Nat.factorial j : ℝ) := by
  have hexpand :
      (∑ k ∈ Finset.range (m + 1), s ^ k * (Nat.choose m k : ℝ) * laguerre k u) =
        ∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (k + 1),
          s ^ k * (Nat.choose m k : ℝ) *
            ((-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * u ^ j / (Nat.factorial j : ℝ)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold laguerre
    rw [Finset.mul_sum]
  rw [hexpand]
  rw [← sum_range_Icc_swap m
    (fun j k => s ^ k * (Nat.choose m k : ℝ) *
      ((-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * u ^ j / (Nat.factorial j : ℝ)))]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hfactor :
      (∑ k ∈ Finset.Icc j m,
        s ^ k * (Nat.choose m k : ℝ) *
          ((-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * u ^ j / (Nat.factorial j : ℝ))) =
        ((-1 : ℝ) ^ j * u ^ j / (Nat.factorial j : ℝ)) *
          ∑ k ∈ Finset.Icc j m, s ^ k * (Nat.choose m k : ℝ) * (Nat.choose k j : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hfactor, sum_Icc_choose_mul s hjm]
  ring

private lemma sum_alt_choose_laguerre (m : ℕ) (u : ℝ) :
    (∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * laguerre k u) =
      u ^ m / (Nat.factorial m : ℝ) := by
  rw [sum_pow_choose_laguerre (-1 : ℝ) m u]
  rw [Finset.sum_eq_single m]
  · have hneg : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
      rw [← mul_pow]
      norm_num
    simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one]
    rw [hneg, one_mul]
  · intro j hj hne
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub : m - j ≠ 0 := by omega
    have hzero : ((-1 : ℝ) + 1) ^ (m - j) = 0 := by
      rw [neg_add_cancel, zero_pow hsub]
    rw [hzero]
    ring
  · intro hm
    exact False.elim (hm (Finset.mem_range.mpr (Nat.lt_succ_self m)))

private lemma sum_choose_laguerre (m : ℕ) (u : ℝ) :
    (∑ k ∈ Finset.range (m + 1), (1 : ℝ) ^ k * (Nat.choose m k : ℝ) * laguerre k u) =
      (2 : ℝ) ^ m * laguerre m (u / 2) := by
  rw [sum_pow_choose_laguerre (1 : ℝ) m u]
  unfold laguerre
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hpow2 : (2 : ℝ) ^ (m - j) * u ^ j = (2 : ℝ) ^ m * (u / 2) ^ j := by
    have h2j : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
    have hsplit : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - j) * (2 : ℝ) ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hjm]
    rw [div_pow, hsplit]
    field_simp [h2j]
  have h11 : ((1 : ℝ) + 1) = (2 : ℝ) := by norm_num
  rw [one_pow, h11]
  calc
    (-1 : ℝ) ^ j * (Nat.choose m j : ℝ) * 1 * (2 : ℝ) ^ (m - j) * u ^ j / (Nat.factorial j : ℝ)
        = (-1 : ℝ) ^ j * (Nat.choose m j : ℝ) * ((2 : ℝ) ^ (m - j) * u ^ j) / (Nat.factorial j : ℝ) := by ring
    _ = (-1 : ℝ) ^ j * (Nat.choose m j : ℝ) * ((2 : ℝ) ^ m * (u / 2) ^ j) / (Nat.factorial j : ℝ) := by
          rw [hpow2]
    _ = (2 : ℝ) ^ m * ((-1 : ℝ) ^ j * (Nat.choose m j : ℝ) * (u / 2) ^ j / (Nat.factorial j : ℝ)) := by ring

end OMA.P_mo_454107_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_454107_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro N p u
  dsimp only
  let c : ℕ → ℝ := fun k =>
    (-1 : ℝ) ^ k * ∑ m ∈ Finset.Icc k N, (Nat.factorial m : ℝ) * (Nat.choose m k : ℝ) * p m
  change
    (∑ k ∈ Finset.range (N + 1), c k * OMA.P_mo_454107_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.laguerre k u) =
      (∑ m ∈ Finset.range (N + 1), p m * u ^ m) ∧
    (∑ k ∈ Finset.range (N + 1),
      (-1 : ℝ) ^ k * c k * OMA.P_mo_454107_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.laguerre k u) =
      ∑ m ∈ Finset.range (N + 1),
        p m * (Nat.factorial m : ℝ) * (2 : ℝ) ^ m *
          OMA.P_mo_454107_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.laguerre m (u / 2)
  constructor
  · have hrew :
        (∑ k ∈ Finset.range (N + 1),
          c k * OMA.P_mo_454107_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.laguerre k u) =
          ∑ k ∈ Finset.range (N + 1), ∑ m ∈ Finset.Icc k N,
            p m * (Nat.factorial m : ℝ) *
              ((-1 : ℝ) ^ k * (Nat.choose m k : ℝ) *
                OMA.P_mo_454107_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.laguerre k u) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [c]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    rw [hrew, OMA.P_mo_454107_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.sum_range_Icc_swap]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.mul_sum, OMA.P_mo_454107_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.sum_alt_choose_laguerre]
    have hfac : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp [hfac]
  · have hrew :
        (∑ k ∈ Finset.range (N + 1),
          (-1 : ℝ) ^ k * c k * OMA.P_mo_454107_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.laguerre k u) =
          ∑ k ∈ Finset.range (N + 1), ∑ m ∈ Finset.Icc k N,
            p m * (Nat.factorial m : ℝ) *
              ((1 : ℝ) ^ k * (Nat.choose m k : ℝ) *
                OMA.P_mo_454107_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.laguerre k u) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [c]
      have hneg : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = (1 : ℝ) ^ k := by
        rw [← mul_pow]
        norm_num
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      calc
        (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * ((Nat.factorial m : ℝ) * (Nat.choose m k : ℝ) * p m)) *
            OMA.P_mo_454107_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.laguerre k u
            = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) *
                (p m * (Nat.factorial m : ℝ) * (Nat.choose m k : ℝ) *
                  OMA.P_mo_454107_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.laguerre k u) := by ring
        _ = (1 : ℝ) ^ k *
              (p m * (Nat.factorial m : ℝ) * (Nat.choose m k : ℝ) *
                OMA.P_mo_454107_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.laguerre k u) := by rw [hneg]
        _ = p m * (Nat.factorial m : ℝ) *
              ((1 : ℝ) ^ k * (Nat.choose m k : ℝ) *
                OMA.P_mo_454107_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.laguerre k u) := by ring
    rw [hrew, OMA.P_mo_454107_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.sum_range_Icc_swap]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.mul_sum, OMA.P_mo_454107_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.sum_choose_laguerre]
    ring
