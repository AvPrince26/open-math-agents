import OMAStatements.S_mo_491694
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Tactic

open OMA.S_mo_491694
namespace OMA491694

def ratVal (x : QFrac) : ℚ := (x.num : ℚ) / x.den

def val (x : QFrac) : AddCircle (1 : ℚ) := (ratVal x : ℚ)

lemma ratDen (x : QFrac) : (ratVal x).den = qOrder x := by
  have h : (x.den : ℤ) ≠ 0 := by exact_mod_cast x.den_pos.ne'
  rw [ratVal, ← Rat.mkRat_eq_div, Rat.mkRat_eq_divInt, Rat.den_divInt, if_neg h]
  simp [qOrder, Int.gcd, Nat.gcd_comm]

lemma orderVal (x : QFrac) : addOrderOf (val x) = qOrder x := by
  let : Fact (0 < (1 : ℚ)) := ⟨by norm_num⟩
  rw [← ratDen]
  have h := AddCircle.addOrderOf_coe_rat (p := (1 : ℚ)) (q := ratVal x)
  simpa [val] using h

@[simp] lemma valZero : val qZero = 0 := by
  simp [val, ratVal, qZero]

lemma modEq (x y : QFrac) : qModZEq x y ↔ val x = val y := by
  rw [← sub_eq_zero]
  change qModZEq x y ↔ ((ratVal x : AddCircle (1 : ℚ)) - (ratVal y : AddCircle (1 : ℚ))) = 0
  rw [← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  unfold qModZEq ratVal
  simp only [zsmul_eq_mul, mul_one]
  have hx : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_pos.ne'
  have hy : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_pos.ne'
  constructor <;> rintro ⟨k, hk⟩ <;> refine ⟨k, ?_⟩
  · field_simp
    have h : (x.num : ℚ) * y.den - (y.num : ℚ) * x.den = (k : ℚ) * (x.den * (y.den : ℚ)) := by
      exact_mod_cast hk
    linear_combination -h
  · field_simp at hk
    have h : (x.num : ℚ) * y.den - (y.num : ℚ) * x.den = (k : ℚ) * (x.den * (y.den : ℚ)) := by
      linear_combination -hk
    exact_mod_cast h

lemma valSmul (r : ℕ) (x : QFrac) : val (qSmul r x) = r • val x := by
  change (ratVal (qSmul r x) : AddCircle (1 : ℚ)) = r • (ratVal x : AddCircle (1 : ℚ))
  rw [← AddCircle.coe_nsmul]
  congr 1
  simp [ratVal, qSmul, nsmul_eq_mul, mul_div_assoc]

lemma valAdd (x y : QFrac) : val (qAdd x y) = val x + val y := by
  change (ratVal (qAdd x y) : AddCircle (1 : ℚ)) = (ratVal x : AddCircle (1 : ℚ)) + (ratVal y : AddCircle (1 : ℚ))
  rw [← AddCircle.coe_add]
  congr 1
  have hx : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_pos.ne'
  have hy : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_pos.ne'
  push_cast [ratVal, qAdd]
  field_simp

lemma pos (x : QFrac) : 0 < qOrder x := ratDen x ▸ (ratVal x).pos

lemma one : part1_qmodz_order_characterization := by
  refine ⟨pos, ?_, ?_⟩
  · intro x r
    rw [modEq, valZero, valSmul, ← orderVal, addOrderOf_dvd_iff_nsmul_eq_zero]
  · intro x y h
    rw [← orderVal x, ← orderVal y, (modEq x y).mp h]

lemma lcmDvd (s : List ℕ) (f : ℕ → ℕ) (r : ℕ) :
    listLcm s f ∣ r ↔ ∀ v ∈ s, f v ∣ r := by
  induction s with
  | nil => simp [listLcm]
  | cons v s ih => simp [listLcm, Nat.lcm_dvd_iff, ih]

lemma locOne (a : GlobalBrauerClass) {v : ℕ} (h : v ∉ a.supp) : localIndex a v = 1 := by
  have he : val (a.inv v) = 0 := by simpa using (modEq _ _).mp (a.unramified_outside v h)
  simp [localIndex, ← orderVal, he]

lemma globalDvd (a : GlobalBrauerClass) (r : ℕ) :
    globalIndex a ∣ r ↔ ∀ v, localIndex a v ∣ r := by
  rw [globalIndex, lcmDvd]
  refine ⟨fun h v => ?_, fun h v _ => h v⟩
  by_cases hv : v ∈ a.supp
  · exact h v hv
  · simp [locOne a hv]

lemma two : part2_hasse_principle_sb_r := by
  refine ⟨globalDvd, ?_, ?_⟩
  · intro a h
    have hd : ¬ globalIndex a ∣ 2 := fun h' => (not_le_of_gt h) (Nat.le_of_dvd (by decide) h')
    have hn : ¬ ∀ v, localIndex a v ∣ 2 := mt (globalDvd a 2).mpr hd
    obtain ⟨v, hv⟩ := not_forall.mp hn
    refine ⟨v, hv, ?_⟩
    have hp : 0 < localIndex a v := pos (a.inv v)
    by_contra! hh
    interval_cases localIndex a v <;> norm_num at hv
  · intro a h
    have hd : ¬ globalIndex a ∣ 1 := fun h' => (not_le_of_gt h) (Nat.le_of_dvd (by decide) h')
    have hn : ¬ ∀ v, localIndex a v ∣ 1 := mt (globalDvd a 1).mpr hd
    obtain ⟨v, hv⟩ := not_forall.mp hn
    refine ⟨v, hv, ?_⟩
    have hp : 0 < localIndex a v := pos (a.inv v)
    by_contra! hh
    interval_cases localIndex a v; norm_num at hv

def sampleInv (v : ℕ) : QFrac :=
  if v = 0 ∨ v = 1 then ⟨1, 2, by decide⟩
  else if v = 2 then ⟨1, 3, by decide⟩
  else if v = 3 then ⟨-1, 3, by decide⟩
  else qZero

def sample : GlobalBrauerClass where
  inv := sampleInv
  supp := [0,1,2,3]
  supp_nodup := by decide
  unramified_outside := by
    intro v h
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    simp [sampleInv, h.1, h.2.1, h.2.2.1, h.2.2.2, modEq]
  reciprocity := by
    refine ⟨1, ?_⟩
    decide

lemma three : part3_index6_all_local_lt_4 := by
  refine ⟨sample, by decide, by change ¬ globalIndex sample ∣ 2; decide, ?_⟩
  intro v
  by_cases h : v ∈ sample.supp
  · change v ∈ [0,1,2,3] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide
  · rw [locOne sample h]
    decide

lemma valSum (s : List ℕ) (f : ℕ → QFrac) (hs : s.Nodup) :
    val (sumQFrac s f) = ∑ v ∈ s.toFinset, val (f v) := by
  induction s with
  | nil => simp [sumQFrac]
  | cons u s ih =>
    rw [List.nodup_cons] at hs
    rw [sumQFrac, valAdd, ih hs.2, List.toFinset_cons, Finset.sum_insert]
    simpa using hs.1

lemma twoOf (a : GlobalBrauerClass) (p m : ℕ) (hp : ¬ p ∣ m)
    (hg : ¬ globalIndex a ∣ m) (hcase : ∀ v, localIndex a v = p ∨ localIndex a v ∣ m) :
    ∃ u w, u ∈ a.supp ∧ w ∈ a.supp ∧ u ≠ w ∧ localIndex a u = p ∧ localIndex a w = p := by
  have hex : ∃ u ∈ a.supp, localIndex a u = p := by
    by_contra! h
    apply hg
    rw [globalIndex, lcmDvd]
    exact fun v hv => (hcase v).resolve_left (h v hv)
  obtain ⟨u, hu, hi⟩ := hex
  let s := a.supp.toFinset
  let f := fun v => m • val (a.inv v)
  have hf (v : ℕ) : f v = 0 ↔ localIndex a v ∣ m := by
    change m • val (a.inv v) = 0 ↔ qOrder (a.inv v) ∣ m
    rw [← orderVal, addOrderOf_dvd_iff_nsmul_eq_zero]
  have hsum : ∑ v ∈ s, f v = 0 := by
    have hz := (modEq _ _).mp a.reciprocity
    rw [valZero, valSum _ _ a.supp_nodup] at hz
    change ∑ v ∈ a.supp.toFinset, m • val (a.inv v) = 0
    rw [← Finset.smul_sum, hz, smul_zero]
  have hs : u ∈ s := List.mem_toFinset.mpr hu
  have hw : ∃ w ∈ s.erase u, localIndex a w = p := by
    by_contra! h
    have hz : ∑ v ∈ s.erase u, f v = 0 :=
      Finset.sum_eq_zero fun v hv => (hf v).mpr ((hcase v).resolve_left (h v hv))
    have hh := Finset.sum_erase_add s f hs
    rw [hz, zero_add, hsum] at hh
    exact hp (hi ▸ (hf u).mp hh)
  obtain ⟨w, hw, hwi⟩ := hw
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hw
  exact ⟨u, w, hu, List.mem_toFinset.mp hmem, Ne.symm hne, hi, hwi⟩

lemma four : part4_min_four_ramified_places := by
  intro a hg hl
  have hpos (v : ℕ) : 0 < localIndex a v := pos (a.inv v)
  have h2 : ∀ v, localIndex a v = 2 ∨ localIndex a v ∣ 3 := by
    intro v
    have := hpos v
    have := hl v
    interval_cases localIndex a v <;> decide
  have h3 : ∀ v, localIndex a v = 3 ∨ localIndex a v ∣ 2 := by
    intro v
    have := hpos v
    have := hl v
    interval_cases localIndex a v <;> decide
  have hu := twoOf a 2 3 (by decide) (by rw [hg]; decide) h2
  have hw := twoOf a 3 2 (by decide) (by rw [hg]; decide) h3
  refine ⟨hu, hw, ?_⟩
  obtain ⟨u1, u2, hu1, hu2, hune, hi1, hi2⟩ := hu
  obtain ⟨w1, w2, hw1, hw2, hwne, hj1, hj2⟩ := hw
  have cross {u w : ℕ} (hi : localIndex a u = 2) (hj : localIndex a w = 3) : u ≠ w := by
    intro h
    rw [h, hj] at hi
    omega
  have hsub : ({u1,u2,w1,w2} : Finset ℕ) ⊆ a.supp.toFinset := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> simpa
  have hcard : ({u1,u2,w1,w2} : Finset ℕ).card = 4 := by
    simp [Finset.card_insert_of_notMem, hune, hwne,
      cross hi1 hj1, cross hi1 hj2, cross hi2 hj1, cross hi2 hj2]
  rw [← List.toFinset_card_of_nodup a.supp_nodup, ← hcard]
  exact Finset.card_le_card hsub

end OMA491694

theorem OMA.solution : type_of% @OMA.S_mo_491694.main := by
  exact ⟨OMA491694.one, OMA491694.two, OMA491694.three, OMA491694.four⟩