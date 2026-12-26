import OMAReductions.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open Set Topology
open scoped BigOperators Classical

namespace OMA.P_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H4_R1_H2_R1_H3

private abbrev topBdry {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) :
    Fin (m + 2 * k' + extra + k') :=
  if h0 : i.val = 0 then ⟨u.val, by omega⟩
  else if hk : i.val = k' + 1 then ⟨v.val, by omega⟩
  else ⟨m + (i.val - 1), by omega⟩

private abbrev botBdry {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) :
    Fin (m + 2 * k' + extra + k') :=
  if h0 : i.val = 0 then ⟨u.val, by omega⟩
  else if hk : i.val = k' + 1 then ⟨v.val, by omega⟩
  else ⟨m + k' + (i.val - 1), by omega⟩

private abbrev polyVert {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) :
    Fin (m + 2 * k' + extra + k') :=
  if h0 : i.val = 0 then ⟨u.val, by omega⟩
  else if hk : i.val = k' + 1 then ⟨v.val, by omega⟩
  else ⟨m + 2 * k' + extra + (i.val - 1), by omega⟩

private abbrev incM (m k' extra : ℕ) : Fin ((m + 2 * k' + extra + k')) ↪ Fin ((m + 2 * k' + extra + k') + 3) :=
  Fin.castLEEmb (Nat.le_add_right _ 3)

private abbrev cu₀ {m k' extra : ℕ} (u : Fin m) : Fin ((m + 2 * k' + extra + k') + 3) := ⟨u.val, by omega⟩
private abbrev cv₀ {m k' extra : ℕ} (v : Fin m) : Fin ((m + 2 * k' + extra + k') + 3) := ⟨v.val, by omega⟩
private abbrev cL₀ {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) : Fin ((m + 2 * k' + extra + k') + 3) :=
  incM m k' extra (topBdry (extra := extra) u v i)
private abbrev cR₀ {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) : Fin ((m + 2 * k' + extra + k') + 3) :=
  incM m k' extra (botBdry (extra := extra) u v i)
private abbrev cQ₀ {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) : Fin ((m + 2 * k' + extra + k') + 3) :=
  incM m k' extra (polyVert (extra := extra) u v i)

private abbrev cTopA₀ {m k' extra : ℕ} (u v : Fin m) (i : Fin k') : Finset (Fin ((m + 2 * k' + extra + k') + 3)) :=
  {cQ₀ (extra := extra) u v ⟨i.val, by omega⟩, cQ₀ (extra := extra) u v ⟨i.val + 1, by omega⟩,
   cL₀ (extra := extra) u v ⟨i.val + 1, by omega⟩}
private abbrev cTopB₀ {m k' extra : ℕ} (u v : Fin m) (i : Fin k') : Finset (Fin ((m + 2 * k' + extra + k') + 3)) :=
  {cQ₀ (extra := extra) u v ⟨i.val + 1, by omega⟩, cL₀ (extra := extra) u v ⟨i.val + 2, by omega⟩,
   cL₀ (extra := extra) u v ⟨i.val + 1, by omega⟩}
private abbrev cBotC₀ {m k' extra : ℕ} (u v : Fin m) (i : Fin k') : Finset (Fin ((m + 2 * k' + extra + k') + 3)) :=
  {cQ₀ (extra := extra) u v ⟨i.val + 1, by omega⟩, cQ₀ (extra := extra) u v ⟨i.val, by omega⟩,
   cR₀ (extra := extra) u v ⟨i.val + 1, by omega⟩}
private abbrev cBotD₀ {m k' extra : ℕ} (u v : Fin m) (i : Fin k') : Finset (Fin ((m + 2 * k' + extra + k') + 3)) :=
  {cQ₀ (extra := extra) u v ⟨i.val + 1, by omega⟩, cR₀ (extra := extra) u v ⟨i.val + 1, by omega⟩,
   cR₀ (extra := extra) u v ⟨i.val + 2, by omega⟩}

private def cTinTop {m k' extra : ℕ} (u v : Fin m) : Finset (Finset (Fin ((m + 2 * k' + extra + k') + 3))) :=
  (Finset.univ.image (cTopA₀ (extra := extra) u v)) ∪ (Finset.univ.image (cTopB₀ (extra := extra) u v))
private def cTinBot {m k' extra : ℕ} (u v : Fin m) : Finset (Finset (Fin ((m + 2 * k' + extra + k') + 3))) :=
  (Finset.univ.image (cBotC₀ (extra := extra) u v)) ∪ (Finset.univ.image (cBotD₀ (extra := extra) u v))
private def cTin {m k' extra : ℕ} (u v : Fin m) : Finset (Finset (Fin ((m + 2 * k' + extra + k') + 3))) :=
  cTinTop (extra := extra) u v ∪ cTinBot (extra := extra) u v

private abbrev cTopC (m k' extra : ℕ) : Fin ((m + 2 * k' + extra + 5)) := ⟨(m + 2 * k' + extra) + 3, by omega⟩
private abbrev cBotC (m k' extra : ℕ) : Fin ((m + 2 * k' + extra + 5)) := ⟨(m + 2 * k' + extra) + 4, by omega⟩
private abbrev cu_n {m k' extra : ℕ} (u : Fin m) : Fin ((m + 2 * k' + extra + 5)) := ⟨u.val, by omega⟩
private abbrev cv_n {m k' extra : ℕ} (v : Fin m) : Fin ((m + 2 * k' + extra + 5)) := ⟨v.val, by omega⟩
private abbrev cL_n {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) : Fin ((m + 2 * k' + extra + 5)) :=
  if i.val = 0 then cu_n (k' := k') (extra := extra) u else if i.val = k' + 1 then cv_n (k' := k') (extra := extra) v else ⟨m + (i.val - 1), by omega⟩
private abbrev cR_n {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) : Fin ((m + 2 * k' + extra + 5)) :=
  if i.val = 0 then cu_n (k' := k') (extra := extra) u else if i.val = k' + 1 then cv_n (k' := k') (extra := extra) v else ⟨m + k' + (i.val - 1), by omega⟩
private def cRemap {m k' extra : ℕ} (u : Fin m) (w : Fin ((m + 2 * k' + extra + k') + 3)) : Fin ((m + 2 * k' + extra + 5)) :=
  if h1 : w.val < (m + 2 * k' + extra) then ⟨w.val, by omega⟩
  else if h2 : (m + 2 * k' + extra + k') ≤ w.val then ⟨(m + 2 * k' + extra) + (w.val - (m + 2 * k' + extra + k')), by have := w.isLt; omega⟩
  else cu_n (k' := k') (extra := extra) u

private def cUnmap {m k' extra : ℕ} (u : Fin m) (z : Fin ((m + 2 * k' + extra + 5))) : Fin ((m + 2 * k' + extra + k') + 3) :=
  if h1 : z.val < (m + 2 * k' + extra) then ⟨z.val, by omega⟩
  else if h2 : z.val < (m + 2 * k' + extra) + 3 then ⟨(m + 2 * k' + extra + k') + (z.val - (m + 2 * k' + extra)), by omega⟩
  else cu₀ (k' := k') (extra := extra) u

private def cTtop_n {m k' extra : ℕ} (u v : Fin m) : Finset (Finset (Fin ((m + 2 * k' + extra + 5)))) :=
  insert ({cTopC m k' extra, cu_n (k' := k') (extra := extra) u, cv_n (k' := k') (extra := extra) v} : Finset _)
    (Finset.univ.image fun i : Fin (k' + 1) =>
      ({cTopC m k' extra, cL_n (extra := extra) u v ⟨i.val, by omega⟩, cL_n (extra := extra) u v ⟨i.val + 1, by omega⟩} : Finset _))

private def cTbot_n {m k' extra : ℕ} (u v : Fin m) : Finset (Finset (Fin ((m + 2 * k' + extra + 5)))) :=
  insert ({cBotC m k' extra, cu_n (k' := k') (extra := extra) u, cv_n (k' := k') (extra := extra) v} : Finset _)
    (Finset.univ.image fun i : Fin (k' + 1) =>
      ({cBotC m k' extra, cR_n (extra := extra) u v ⟨i.val, by omega⟩, cR_n (extra := extra) u v ⟨i.val + 1, by omega⟩} : Finset _))

private def RealSet {ι : Type*} [Fintype ι] (F : Finset (Finset ι)) : Set (ι → ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ (∑ v, x v = 1) ∧ ∃ t ∈ F, ∀ v, x v ≠ 0 → v ∈ t}

private abbrev OldN (m k extra : ℕ) := (m + 2 * k + extra + k) + 3
private abbrev NewN (m k extra : ℕ) := (m + 2 * k + extra + 5)

private abbrev retainedOld {m k extra : ℕ} (w : Fin (OldN m k extra)) : Prop :=
  w.val < (m + 2 * k + extra) ∨ (m + 2 * k + extra + k) ≤ w.val

private abbrev retainedNew {m k extra : ℕ} (z : Fin (NewN m k extra)) : Prop :=
  z.val < (m + 2 * k + extra) + 3

private abbrev liftWeights {m k extra : ℕ} (u : Fin m) (x : Fin (NewN m k extra) → ℝ)
    (w : Fin (OldN m k extra)) : ℝ :=
  if retainedOld w then x (cRemap (k' := k) (extra := extra) u w) else 0

private abbrev dropWeights {m k extra : ℕ} (u : Fin m) (y : Fin (OldN m k extra) → ℝ)
    (z : Fin (NewN m k extra)) : ℝ :=
  if retainedNew z then y (cUnmap (k' := k) (extra := extra) u z) else 0
private abbrev newStrip {m k extra : ℕ} (u v : Fin m) :=
  cTtop_n (k' := k) (extra := extra) u v ∪ cTbot_n (k' := k) (extra := extra) u v

private abbrev newBoundary {m k extra : ℕ} (u v : Fin m)
    (x : Fin (NewN m k extra) → ℝ) : Prop :=
  (∀ z, ¬ retainedNew z → x z = 0) ∧
  (x (cu_n (k' := k) (extra := extra) u) = 0 ∨
    x (cv_n (k' := k) (extra := extra) v) = 0)

private noncomputable def boundaryVertex {m k : ℕ} (u v : Fin m) (i : ℕ) :
    ℝ × ℝ :=
  if i = u.val then (0, 0)
  else if i = v.val then ((k : ℝ) + 1, 0)
  else if m ≤ i ∧ i < m + k then ((i - m + 1 : ℕ), 1)
  else if m + k ≤ i ∧ i < m + 2 * k then ((i - (m + k) + 1 : ℕ), -1)
  else (0, 0)

private noncomputable def oldVertex {m k extra : ℕ} (u v : Fin m)
    (w : Fin (OldN m k extra)) : ℝ × ℝ :=
  if m + 2 * k + extra ≤ w.val ∧ w.val < m + 2 * k + extra + k then
    ((w.val - (m + 2 * k + extra) + 1 : ℕ), 0)
  else boundaryVertex (k := k) u v w.val

private noncomputable def newVertex {m k extra : ℕ} (u v : Fin m)
    (z : Fin (NewN m k extra)) : ℝ × ℝ :=
  if z = cTopC m k extra then (((k : ℝ) + 1) / 2, 1 / 2)
  else if z = cBotC m k extra then (((k : ℝ) + 1) / 2, -1 / 2)
  else boundaryVertex (k := k) u v z.val

private noncomputable def moment {ι : Type*} [Fintype ι] (p : ι → ℝ × ℝ)
    (x : ι → ℝ) : ℝ × ℝ :=
  (∑ i, x i * (p i).1, ∑ i, x i * (p i).2)

-- The straight edges of the outer boundary have identical affine coordinates.
private def BoundaryData : Prop :=
  ∀ {m k extra : ℕ}, 1 ≤ k → ∀ {u v : Fin m}, u ≠ v →
    let S := RealSet (cTin (k' := k) (extra := extra) u v)
    let R := RealSet (newStrip (k := k) (extra := extra) u v)
    let A := moment (oldVertex (k := k) (extra := extra) u v)
    let B := moment (newVertex (k := k) (extra := extra) u v)
    (∀ x ∈ R, newBoundary u v x → liftWeights u x ∈ S ∧ A (liftWeights u x) = B x) ∧
    (∀ y ∈ S, (∀ w, ¬ retainedOld w → y w = 0) →
      dropWeights u y ∈ R ∧ B (dropWeights u y) = A y)

private lemma cUnmap_cRemap {m k' extra : ℕ} (u : Fin m) (w : Fin ((m + 2 * k' + extra + k') + 3))
    (hw : w.val < (m + 2 * k' + extra) ∨ (m + 2 * k' + extra + k') ≤ w.val) :
    cUnmap (k' := k') (extra := extra) u (cRemap (k' := k') (extra := extra) u w) = w := by
  rcases hw with h1 | h2
  · have hr : cRemap (k' := k') (extra := extra) u w = ⟨w.val, by omega⟩ := by
      dsimp only [cRemap]; rw [dif_pos h1]
    rw [hr]; apply Fin.ext; dsimp only [cUnmap]; rw [dif_pos h1]
  · have h1 : ¬ w.val < (m + 2 * k' + extra) := by omega
    have hr : cRemap (k' := k') (extra := extra) u w =
        ⟨(m + 2 * k' + extra) + (w.val - (m + 2 * k' + extra + k')), by have := w.isLt; omega⟩ := by
      dsimp only [cRemap]; rw [dif_neg h1, dif_pos h2]
    rw [hr]; apply Fin.ext; dsimp only [cUnmap]
    rw [dif_neg (by omega), dif_pos (by have := w.isLt; omega)]; dsimp; omega

private lemma cRemap_cUnmap {m k' extra : ℕ} (u : Fin m) (z : Fin ((m + 2 * k' + extra + 5)))
    (hz : z.val < (m + 2 * k' + extra) + 3) :
    cRemap (k' := k') (extra := extra) u (cUnmap (k' := k') (extra := extra) u z) = z := by
  by_cases h1 : z.val < (m + 2 * k' + extra)
  · have hu : cUnmap (k' := k') (extra := extra) u z = ⟨z.val, by omega⟩ := by
      dsimp only [cUnmap]; rw [dif_pos h1]
    rw [hu]; apply Fin.ext; dsimp only [cRemap]; rw [dif_pos h1]
  · have hu : cUnmap (k' := k') (extra := extra) u z =
        ⟨(m + 2 * k' + extra + k') + (z.val - (m + 2 * k' + extra)), by omega⟩ := by
      dsimp only [cUnmap]; rw [dif_neg h1, dif_pos hz]
    rw [hu]; apply Fin.ext; dsimp only [cRemap]
    rw [dif_neg (by omega), dif_pos (by omega)]; dsimp; omega
private theorem two_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℝ) {a b : ι} (hab : a ≠ b)
    (h : ∀ i, i ≠ a → i ≠ b → f i = 0) :
    ∑ i, f i = f a + f b := by
  calc
    ∑ i, f i = ∑ i ∈ ({a, b} : Finset ι), f i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      exact h i hi.1 hi.2
    _ = f a + f b := by simp [hab]

private theorem two_moment {ι : Type*} [Fintype ι] (p : ι → ℝ × ℝ) (x : ι → ℝ)
    {a b : ι} (hab : a ≠ b) (h : ∀ i, i ≠ a → i ≠ b → x i = 0) :
    moment p x =
      (x a * (p a).1 + x b * (p b).1, x a * (p a).2 + x b * (p b).2) := by
  classical
  unfold moment
  congr 1
  all_goals exact two_sum _ hab fun i ha hb => by rw [h i ha hb, zero_mul]

private theorem q_value {m k extra : ℕ} (u v : Fin m) (i : Fin (k + 2)) :
    (cQ₀ (k' := k) (extra := extra) u v i).val =
      if i.val = 0 then u.val else if i.val = k + 1 then v.val
      else m + 2 * k + extra + (i.val - 1) := by
  by_cases h0 : i.val = 0
  · simp [cQ₀, incM, polyVert, h0]
  · by_cases h1 : i.val = k + 1 <;> simp [cQ₀, incM, polyVert, h0, h1]

private abbrev oldPath {m k extra : ℕ} (side : Bool) (u v : Fin m)
    (i : Fin (k + 2)) : Fin (OldN m k extra) :=
  if side then cL₀ (extra := extra) u v i else cR₀ (extra := extra) u v i

private abbrev newPath {m k extra : ℕ} (side : Bool) (u v : Fin m)
    (i : Fin (k + 2)) : Fin (NewN m k extra) :=
  if side then cL_n (extra := extra) u v i else cR_n (extra := extra) u v i

private theorem oldPath_value {m k extra : ℕ} (side : Bool) (u v : Fin m) (i : Fin (k + 2)) :
    (oldPath (k := k) (extra := extra) side u v i).val =
      if i.val = 0 then u.val else if i.val = k + 1 then v.val
      else m + (if side then 0 else k) + (i.val - 1) := by
  cases side <;> by_cases h0 : i.val = 0 <;> by_cases h1 : i.val = k + 1 <;>
    simp [oldPath, cL₀, cR₀, incM, topBdry, botBdry, h0, h1]

private theorem newPath_value {m k extra : ℕ} (side : Bool) (u v : Fin m) (i : Fin (k + 2)) :
    (newPath (k := k) (extra := extra) side u v i).val =
      (oldPath (k := k) (extra := extra) side u v i).val := by
  cases side <;> by_cases h0 : i.val = 0 <;> by_cases h1 : i.val = k + 1 <;>
    simp [oldPath_value, newPath, cL_n, cR_n, h0, h1]

private theorem path_lt {m k extra : ℕ} (side : Bool) (u v : Fin m) (i : Fin (k + 2)) :
    (oldPath (k := k) (extra := extra) side u v i).val < m + 2 * k + extra := by
  rw [oldPath_value]
  have hi := i.isLt
  have hu := u.isLt
  have hv := v.isLt
  cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> omega

private theorem ne_path_pair {m k extra : ℕ} (hk : 1 ≤ k) (side : Bool)
    (u v : Fin m) (i : Fin (k + 1)) :
    oldPath (k := k) (extra := extra) side u v ⟨i.val, by omega⟩ ≠
      oldPath (k := k) (extra := extra) side u v ⟨i.val + 1, by omega⟩ := by
  intro h
  have hi := i.isLt
  have hu := u.isLt
  have hv := v.isLt
  have e := congrArg Fin.val h
  rw [oldPath_value, oldPath_value] at e
  dsimp only at e
  split_ifs at e <;> omega

private theorem q_internal_zero {m k extra : ℕ} {u v : Fin m}
    (x : Fin (OldN m k extra) → ℝ) (hx : ∀ w, ¬ retainedOld w → x w = 0)
    {i : Fin (k + 2)} (h₀ : i.val ≠ 0) (h₁ : i.val ≠ k + 1) :
    x (cQ₀ (extra := extra) u v i) = 0 := by
  apply hx
  change ¬ ((cQ₀ (extra := extra) u v i).val < _ ∨ _ ≤ (cQ₀ (extra := extra) u v i).val)
  rw [q_value, if_neg h₀, if_neg h₁]
  have hi := i.isLt
  omega

set_option maxHeartbeats 800000 in
private theorem support_old {m k extra : ℕ} {u v : Fin m}
    {x : Fin (OldN m k extra) → ℝ}
    (hx : x ∈ RealSet (cTin (k' := k) (extra := extra) u v))
    (hr : ∀ w, ¬ retainedOld w → x w = 0) :
    ∃ (side : Bool) (i : Fin (k + 1)), ∀ w, x w ≠ 0 →
      w = oldPath (k := k) (extra := extra) side u v ⟨i.val, by omega⟩ ∨
      w = oldPath (k := k) (extra := extra) side u v ⟨i.val + 1, by omega⟩ := by
  obtain ⟨_, _, f, hf, hs⟩ := hx
  have a (side : Bool) (i : Fin k)
      (hst : ∀ w, x w ≠ 0 →
        w = cQ₀ (extra := extra) u v (⟨i.val, by omega⟩ : Fin (k + 2)) ∨
        w = cQ₀ (extra := extra) u v (⟨i.val + 1, by omega⟩ : Fin (k + 2)) ∨
        w = oldPath (k := k) (extra := extra) side u v ⟨i.val + 1, by omega⟩) :
      ∀ w, x w ≠ 0 → w = oldPath (k := k) (extra := extra) side u v ⟨i.val, by omega⟩ ∨
        w = oldPath (k := k) (extra := extra) side u v ⟨i.val + 1, by omega⟩ := by
    intro w hw
    have hi := i.isLt
    rcases hst w hw with h | h | h
    · left
      rw [h]
      by_cases h0 : i.val = 0
      · exact Fin.ext (by rw [q_value, oldPath_value]; simp [h0])
      · exfalso
        exact hw (h.symm ▸ q_internal_zero x hr h0 (by dsimp; omega))
    · exfalso
      exact hw (h.symm ▸ q_internal_zero x hr (by simp) (by dsimp; omega))
    · exact Or.inr h
  have b (side : Bool) (i : Fin k)
      (hst : ∀ w, x w ≠ 0 →
        w = cQ₀ (extra := extra) u v (⟨i.val + 1, by omega⟩ : Fin (k + 2)) ∨
        w = oldPath (k := k) (extra := extra) side u v ⟨i.val + 1, by omega⟩ ∨
        w = oldPath (k := k) (extra := extra) side u v ⟨i.val + 2, by omega⟩) :
      ∀ w, x w ≠ 0 → w = oldPath (k := k) (extra := extra) side u v ⟨i.val + 1, by omega⟩ ∨
        w = oldPath (k := k) (extra := extra) side u v ⟨i.val + 2, by omega⟩ := by
    intro w hw
    have hi := i.isLt
    rcases hst w hw with h | h | h
    · exact (hw (h.symm ▸ q_internal_zero x hr (by simp) (by dsimp; omega))).elim
    · exact Or.inl h
    · exact Or.inr h
  simp only [cTin, cTinTop, cTinBot, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and] at hf
  rcases hf with (⟨i,rfl⟩ | ⟨i,rfl⟩) | (⟨i,rfl⟩ | ⟨i,rfl⟩)
  all_goals have hi := i.isLt
  · exact ⟨true, ⟨i.val, by omega⟩, a true i fun w hw => by
      simpa only [cTopA₀, oldPath, if_true, Finset.mem_insert, Finset.mem_singleton] using hs w hw⟩
  · exact ⟨true, ⟨i.val + 1, by omega⟩, b true i fun w hw => by
      apply (or_congr Iff.rfl or_comm).mp
      simpa only [cTopB₀, oldPath, if_true, Finset.mem_insert, Finset.mem_singleton] using hs w hw⟩
  · exact ⟨false, ⟨i.val, by omega⟩, a false i fun w hw => by
      have h := hs w hw
      simp only [cBotC₀, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)⟩
  · exact ⟨false, ⟨i.val + 1, by omega⟩, b false i fun w hw => by
      simpa only [cBotD₀, oldPath, Bool.false_eq_true, if_false, Finset.mem_insert, Finset.mem_singleton] using hs w hw⟩

private theorem support_new {m k extra : ℕ} {u v : Fin m}
    {x : Fin (NewN m k extra) → ℝ}
    (hx : x ∈ RealSet (newStrip (k := k) (extra := extra) u v))
    (hr : newBoundary u v x) :
    ∃ (side : Bool) (i : Fin (k + 1)), ∀ z, x z ≠ 0 →
      z = newPath (k := k) (extra := extra) side u v ⟨i.val, by omega⟩ ∨
      z = newPath (k := k) (extra := extra) side u v ⟨i.val + 1, by omega⟩ := by
  obtain ⟨_, _, f, hf, hs⟩ := hx
  have ht : x (cTopC m k extra) = 0 := hr.1 _ (by change ¬ (_ + 3 < _ + 3); omega)
  have hb : x (cBotC m k extra) = 0 := hr.1 _ (by change ¬ (_ + 4 < _ + 3); omega)
  have centerCase (c : Fin (NewN m k extra)) (hc : x c = 0)
      (hst : ∀ z, x z ≠ 0 → z = c ∨ z = cu_n u ∨ z = cv_n v) :
      ∃ (side : Bool) (i : Fin (k + 1)), ∀ z, x z ≠ 0 →
        z = newPath (k := k) (extra := extra) side u v ⟨i.val, by omega⟩ ∨
        z = newPath (k := k) (extra := extra) side u v ⟨i.val + 1, by omega⟩ := by
    rcases hr.2 with hu | hv
    · refine ⟨true, ⟨k, by omega⟩, fun z hz => Or.inr ?_⟩
      have he : z = cv_n v := ((hst z hz).resolve_left (fun h => hz (h.symm ▸ hc))).resolve_left
        (fun h => hz (h.symm ▸ hu))
      exact he.trans (Fin.ext (by
        simp [newPath_value, oldPath_value])).symm
    · refine ⟨true, ⟨0, by omega⟩, fun z hz => Or.inl ?_⟩
      have he : z = cu_n u := ((hst z hz).resolve_left (fun h => hz (h.symm ▸ hc))).resolve_right
        (fun h => hz (h.symm ▸ hv))
      exact he.trans (Fin.ext (by simp [newPath_value, oldPath_value])).symm
  simp only [newStrip, cTtop_n, cTbot_n, Finset.mem_union, Finset.mem_insert,
    Finset.mem_image, Finset.mem_univ, true_and] at hf
  rcases hf with (rfl | ⟨i,rfl⟩) | (rfl | ⟨i,rfl⟩)
  · exact centerCase _ ht fun z hz => by simpa using hs z hz
  · refine ⟨true, i, fun z hz => ?_⟩
    have h := hs z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    exact h.resolve_left (fun e => hz (e.symm ▸ ht))
  · exact centerCase _ hb fun z hz => by simpa using hs z hz
  · refine ⟨false, i, fun z hz => ?_⟩
    have h := hs z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    exact h.resolve_left (fun e => hz (e.symm ▸ hb))

private theorem old_edge {m k extra : ℕ} (hk : 1 ≤ k) (side : Bool) (u v : Fin m)
    (i : Fin (k + 1)) :
    ∃ f ∈ cTin (k' := k) (extra := extra) u v,
      oldPath (k := k) (extra := extra) side u v ⟨i.val, by omega⟩ ∈ f ∧
      oldPath (k := k) (extra := extra) side u v ⟨i.val + 1, by omega⟩ ∈ f := by
  have hi := i.isLt
  by_cases h0 : i.val = 0
  · let j : Fin k := ⟨i.val, by omega⟩
    have hq : cQ₀ (extra := extra) u v (⟨i.val, by omega⟩ : Fin (k + 2)) =
        oldPath (k := k) (extra := extra) side u v ⟨i.val, by omega⟩ :=
      Fin.ext (by rw [q_value, oldPath_value]; simp [h0])
    rw [← hq]
    cases side
    · refine ⟨cBotC₀ (extra := extra) u v j, ?_, ?_, ?_⟩
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · refine ⟨cTopA₀ (extra := extra) u v j, ?_, ?_, ?_⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  · let j : Fin k := ⟨i.val - 1, by omega⟩
    have hj₁ : j.val + 1 = i.val := by dsimp [j]; omega
    have hj₂ : j.val + 2 = i.val + 1 := by dsimp [j]; omega
    have he₁ : (⟨j.val + 1, by omega⟩ : Fin (k + 2)) = ⟨i.val, by omega⟩ := Fin.ext hj₁
    have he₂ : (⟨j.val + 2, by omega⟩ : Fin (k + 2)) = ⟨i.val + 1, by omega⟩ := Fin.ext hj₂
    rw [← he₁, ← he₂]
    cases side
    · refine ⟨cBotD₀ (extra := extra) u v j, ?_, ?_, ?_⟩
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · refine ⟨cTopB₀ (extra := extra) u v j, ?_, ?_, ?_⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

private theorem new_edge {m k extra : ℕ} (side : Bool) (u v : Fin m)
    (i : Fin (k + 1)) :
    ∃ f ∈ newStrip (k := k) (extra := extra) u v,
      newPath (k := k) (extra := extra) side u v ⟨i.val, by omega⟩ ∈ f ∧
      newPath (k := k) (extra := extra) side u v ⟨i.val + 1, by omega⟩ ∈ f := by
  cases side
  · refine ⟨_, Finset.mem_union_right _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))), ?_, ?_⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  · refine ⟨_, Finset.mem_union_left _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))), ?_, ?_⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

private theorem path_lift_drop {m k extra : ℕ} (side : Bool) (u v : Fin m) (i : Fin (k + 2)) :
    let w := oldPath (k := k) (extra := extra) side u v i
    let z := newPath (k := k) (extra := extra) side u v i
    retainedOld w ∧ retainedNew z ∧ cRemap u w = z ∧ cUnmap u z = w ∧
      oldVertex u v w = newVertex u v z := by
  intro w z
  have hw : w.val < m + 2 * k + extra := path_lt side u v i
  have he : z.val = w.val := newPath_value side u v i
  have hz : z.val < m + 2 * k + extra := by omega
  have hzt : z ≠ cTopC m k extra := by
    intro h
    have hh := congrArg Fin.val h
    change z.val = m + 2 * k + extra + 3 at hh
    omega
  have hzb : z ≠ cBotC m k extra := by
    intro h
    have hh := congrArg Fin.val h
    change z.val = m + 2 * k + extra + 4 at hh
    omega
  refine ⟨Or.inl hw, by change z.val < _ + 3; omega, ?_, ?_, ?_⟩
  · exact Fin.ext (by simp [cRemap, hw, he])
  · exact Fin.ext (by simp only [cUnmap, he, dif_pos hw])
  · simp [oldVertex, newVertex, he, hzt, hzb,
      show ¬ (m + 2 * k + extra ≤ w.val ∧ w.val < m + 2 * k + extra + k) by omega]

private theorem transfer_edge {ι κ : Type*} [Fintype ι] [Fintype κ]
    {f : Finset κ} {F : Finset (Finset κ)} (hf : f ∈ F)
    {a b : ι} {a' b' : κ} (hab : a ≠ b) (hab' : a' ≠ b')
    (ha' : a' ∈ f) (hb' : b' ∈ f) (p : ι → ℝ × ℝ) (p' : κ → ℝ × ℝ)
    (hpa : p' a' = p a) (hpb : p' b' = p b)
    (x : ι → ℝ) (y : κ → ℝ) (hn : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1)
    (hz : ∀ i, i ≠ a → i ≠ b → x i = 0)
    (hyz : ∀ j, j ≠ a' → j ≠ b' → y j = 0)
    (hya : y a' = x a) (hyb : y b' = x b) :
    y ∈ RealSet F ∧ moment p' y = moment p x := by
  classical
  constructor
  · refine ⟨fun j => ?_, ?_, f, hf, ?_⟩
    · by_cases ha : j = a'
      · rw [ha, hya]; exact hn _
      by_cases hb : j = b'
      · rw [hb, hyb]; exact hn _
      rw [hyz j ha hb]
    · rwa [two_sum _ hab' hyz, hya, hyb, ← two_sum _ hab hz]
    · intro j hj
      by_cases ha : j = a'
      · exact ha.symm ▸ ha'
      by_cases hb : j = b'
      · exact hb.symm ▸ hb'
      exact (hj (hyz j ha hb)).elim
  · rw [two_moment _ _ hab' hyz, two_moment _ _ hab hz, hya, hyb, hpa, hpb]

theorem boundary_coordinates : BoundaryData := by
  intro m k extra hk u v huv
  dsimp only
  constructor
  · intro x hx hr
    obtain ⟨side, i, hi⟩ := support_new hx hr
    have hi' := i.isLt
    let a := oldPath (k := k) (extra := extra) side u v ⟨i.val, by omega⟩
    let b := oldPath (k := k) (extra := extra) side u v ⟨i.val + 1, by omega⟩
    let a' := newPath (k := k) (extra := extra) side u v ⟨i.val, by omega⟩
    let b' := newPath (k := k) (extra := extra) side u v ⟨i.val + 1, by omega⟩
    have hab : a ≠ b := ne_path_pair hk side u v i
    obtain ⟨ha, ha', har, has, hap⟩ := path_lift_drop (extra := extra) side u v (⟨i.val, by omega⟩ : Fin (k + 2))
    obtain ⟨hb, hb', hbr, hbs, hbp⟩ := path_lift_drop (extra := extra) side u v (⟨i.val+1, by omega⟩ : Fin (k + 2))
    have hab' : a' ≠ b' := fun e => hab (has.symm.trans ((congrArg (cUnmap u) e).trans hbs))
    obtain ⟨f, hf, hfa, hfb⟩ := old_edge (extra := extra) hk side u v i
    apply transfer_edge hf hab' hab hfa hfb _ _ hap hbp x (liftWeights u x) hx.1 hx.2.1
    · intro z hza hzb
      by_contra hn
      exact (hi z hn).elim hza hzb
    · intro w hwa hwb
      unfold liftWeights
      split_ifs with hw
      · by_contra hn
        rcases hi _ hn with h | h
        · exact hwa ((cUnmap_cRemap u w hw).symm.trans ((congrArg (cUnmap u) h).trans has))
        · exact hwb ((cUnmap_cRemap u w hw).symm.trans ((congrArg (cUnmap u) h).trans hbs))
      · rfl
    · exact (if_pos ha).trans (congrArg x har)
    · exact (if_pos hb).trans (congrArg x hbr)
  · intro y hy hr
    obtain ⟨side, i, hi⟩ := support_old hy hr
    have hi' := i.isLt
    let a := oldPath (k := k) (extra := extra) side u v ⟨i.val, by omega⟩
    let b := oldPath (k := k) (extra := extra) side u v ⟨i.val + 1, by omega⟩
    let a' := newPath (k := k) (extra := extra) side u v ⟨i.val, by omega⟩
    let b' := newPath (k := k) (extra := extra) side u v ⟨i.val + 1, by omega⟩
    have hab : a ≠ b := ne_path_pair hk side u v i
    obtain ⟨ha, ha', har, has, hap⟩ := path_lift_drop (extra := extra) side u v (⟨i.val, by omega⟩ : Fin (k + 2))
    obtain ⟨hb, hb', hbr, hbs, hbp⟩ := path_lift_drop (extra := extra) side u v (⟨i.val+1, by omega⟩ : Fin (k + 2))
    have hab' : a' ≠ b' := fun e => hab (has.symm.trans ((congrArg (cUnmap u) e).trans hbs))
    obtain ⟨f, hf, hfa, hfb⟩ := new_edge (extra := extra) side u v i
    apply transfer_edge hf hab hab' hfa hfb _ _ hap.symm hbp.symm y (dropWeights u y) hy.1 hy.2.1
    · intro w hwa hwb
      by_contra hn
      exact (hi w hn).elim hwa hwb
    · intro z hza hzb
      unfold dropWeights
      split_ifs with hz
      · by_contra hn
        rcases hi _ hn with h | h
        · exact hza ((cRemap_cUnmap u z hz).symm.trans ((congrArg (cRemap u) h).trans har))
        · exact hzb ((cRemap_cUnmap u z hz).symm.trans ((congrArg (cRemap u) h).trans hbr))
      · rfl
    · exact (if_pos ha').trans (congrArg y has)
    · exact (if_pos hb').trans (congrArg y hbs)

end OMA.P_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H4_R1_H2_R1_H3

theorem OMA.solution : OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H4_R1_H2_R1.H3 :=
  OMA.P_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H4_R1_H2_R1_H3.boundary_coordinates
