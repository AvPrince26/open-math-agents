import OMAReductions.R_Erdos357_erdos_357_variants_monotone_parts_i_R1_H1_R1

/-!
# A long run with simultaneous bounds on all backward offsets

The endpoint maximizes twice the density denominator times the rank minus
the value. Its comparison with the final term supplies the scale bound,
and comparison with every earlier term supplies a uniform slope bound.
-/
-- Credit: @ihor-sokoliuk

open Finset

theorem OMA.solution : OMA.R_Erdos357_erdos_357_variants_monotone_parts_i_R1_H1_R1.H2 := by
  intro n k A R hA hden a hr ha
  have hk : 0 < k := Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at hden; omega)
  have rank (i : ℕ) (hi : i < k) : (i : ℤ) + 1 ≤ a ⟨i, hi⟩ := by
    induction i with
    | zero => simpa using (hr (Set.mem_range_self (⟨0, hi⟩ : Fin k))).1
    | succ i ih =>
      have hi' : i < k := by omega
      have hlt := ha (show (⟨i, hi'⟩ : Fin k) < ⟨i+1, hi⟩ from Nat.lt_succ_self i)
      have := ih hi'
      omega
  let M := 2*A
  let score (i : Fin k) := (M : ℤ) * ((i.val : ℤ) + 1) - a i
  let last : Fin k := ⟨k-1, by omega⟩
  obtain ⟨r, _, hmax⟩ := exists_max_image univ score ⟨last, mem_univ _⟩
  have hlast : (n : ℤ) < score last := by
    have hval : (last.val : ℤ) + 1 = k := by dsimp only [last]; omega
    have hle := (hr (Set.mem_range_self last)).2
    have hd : (n : ℤ) < (A : ℤ) * k := by exact_mod_cast hden
    unfold score
    rw [hval]
    dsimp only [M]
    push_cast
    linarith
  let b := (a r).toNat
  have hb : a r = (b : ℤ) := by
    have := (hr (Set.mem_range_self r)).1
    dsimp only [b]
    omega
  have hscore : n + b < M * (r.val+1) := by
    have hs := hlast.trans_le (hmax last (mem_univ _))
    unfold score at hs
    rw [hb] at hs
    exact_mod_cast (show (n : ℤ) + b < (M : ℤ) * ((r.val : ℤ)+1) by linarith)
  have hrb : r.val + 1 ≤ b := by
    have hh : (r.val : ℤ) + 1 ≤ a r := rank r.val r.isLt
    rw [hb] at hh
    exact_mod_cast hh
  have hscale : n < M * b :=
    lt_of_le_of_lt (Nat.le_add_right n b) (hscore.trans_le (Nat.mul_le_mul_left M hrb))
  have hb0 : 0 < b := by omega
  let D := M * (R+1)
  have hmd : M ≤ D := Nat.le_mul_of_pos_right M (by omega)
  have hd : 0 < D := by dsimp only [M] at hmd; omega
  let l := (b-1)/D
  have hlo : D*l < b := lt_of_le_of_lt (Nat.mul_div_le (b-1) D) (by omega)
  have hup : b ≤ D*(l+1) := by
    have ht := Nat.lt_mul_div_succ (b-1) hd
    change b-1 < D*(l+1) at ht
    omega
  have hlr : l ≤ r.val := by
    by_contra! hh
    have hle := Nat.mul_le_mul hmd (show r.val+1 ≤ l from hh)
    omega
  let e : Fin (l+1) ↪ Fin k :=
    ⟨fun j => ⟨r.val - j.val, by omega⟩, by
      intro i j he
      have h : r.val - i.val = r.val - j.val := congrArg Fin.val he
      exact Fin.ext (by omega)⟩
  have he0 : e 0 = r := Fin.ext (Nat.sub_zero _)
  have he (j) : (e j).val + j.val = r.val := Nat.sub_add_cancel (by omega)
  refine ⟨b, l, e, hscale, hlo, hup, fun j => by rw [he0]; exact he j, by rw [he0, hb], ?_⟩
  intro j
  have hs := hmax (e j) (mem_univ _)
  unfold score at hs
  rw [hb] at hs
  have he' : ((e j).val : ℤ) + j.val = r.val := by exact_mod_cast he j
  change (b : ℤ) - a (e j) ≤ (M : ℤ) * (j.val : ℤ)
  rw [← he'] at hs
  linarith
