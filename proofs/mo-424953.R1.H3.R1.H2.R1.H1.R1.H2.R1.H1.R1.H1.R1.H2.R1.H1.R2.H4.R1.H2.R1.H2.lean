import OMAReductions.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open Set Topology
open scoped BigOperators Classical

namespace OMA.P_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H4_R1_H2_R1_H2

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

private theorem realClosed {ι : Type*} [Fintype ι] (F : Finset (Finset ι)) :
    IsClosed (RealSet F) := by
  have h : RealSet F = stdSimplex ℝ ι ∩
      ⋃ t ∈ (F : Set (Finset ι)), ⋂ (v : ι) (_ : v ∉ t), {x : ι → ℝ | x v = 0} := by
    ext x
    simp only [RealSet, stdSimplex, mem_setOf_eq, mem_inter_iff, mem_iUnion, mem_iInter,
      Finset.mem_coe]
    constructor
    · rintro ⟨h0, h1, t, ht, hs⟩
      exact ⟨⟨h0, h1⟩, t, ht, fun v hv => by by_contra hn; exact hv (hs v hn)⟩
    · rintro ⟨⟨h0, h1⟩, t, ht, hs⟩
      exact ⟨h0, h1, t, ht, fun v hv => by by_contra hn; exact hv (hs v hn)⟩
  rw [h]
  exact (isClosed_stdSimplex (𝕜 := ℝ) (ι := ι)).inter
    (F.finite_toSet.isClosed_biUnion fun t _ =>
      isClosed_iInter fun v => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply v) continuous_const)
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

private abbrev onArc {m k extra : ℕ} (u v : Fin m) (t : Set.Icc (0 : ℝ) 1)
    (x : Fin (NewN m k extra) → ℝ) : Prop :=
  x (cu_n (k' := k) (extra := extra) u) = 1 - t.1 ∧
  x (cv_n (k' := k) (extra := extra) v) = t.1 ∧
  ∀ z, z ≠ cu_n (k' := k) (extra := extra) u →
    z ≠ cv_n (k' := k) (extra := extra) v → x z = 0

private noncomputable abbrev oldArc {m k extra : ℕ} (u v : Fin m) (t : Set.Icc (0 : ℝ) 1)
    (w : Fin (OldN m k extra)) : ℝ :=
  let s : ℝ := t.1 * ((k + 1 : ℕ) : ℝ)
  let j : ℕ := min k ⌊s⌋₊
  let r : ℝ := s - (j : ℝ)
  if w = cQ₀ (k' := k) (extra := extra) u v ⟨j, by omega⟩ then 1 - r
  else if w = cQ₀ (k' := k) (extra := extra) u v ⟨j + 1, by omega⟩ then r else 0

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

private def NewChartData : Prop :=
  ∀ {m k extra : ℕ}, 1 ≤ k → ∀ {u v : Fin m}, u ≠ v →
    InjOn (moment (newVertex (k := k) (extra := extra) u v))
      (RealSet (newStrip (k := k) (extra := extra) u v))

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


private theorem endpoint_new {m k extra : ℕ} {u v : Fin m} (huv : u ≠ v) :
    newVertex (k := k) (extra := extra) u v (cu_n u) = (0, 0) ∧
    newVertex (k := k) (extra := extra) u v (cv_n v) = ((k : ℝ) + 1, 0) := by
  have hne : v.val ≠ u.val := fun h => huv (Fin.ext h.symm)
  have h (a : Fin m) : cu_n (k' := k) (extra := extra) a ≠ cTopC m k extra ∧
      cu_n (k' := k) (extra := extra) a ≠ cBotC m k extra := by
    have ha := a.isLt
    constructor <;> intro e <;> have he := congrArg Fin.val e <;>
      change a.val = _ at he <;> dsimp at he <;> omega
  exact ⟨by simp [newVertex, (h u).1, (h u).2, boundaryVertex],
    by simpa only using (show newVertex (k := k) (extra := extra) u v (cu_n v) = _ by
      simp [newVertex, (h v).1, (h v).2, boundaryVertex, hne])⟩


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


private noncomputable def topSlack (k : ℕ) (p : ℝ × ℝ) (i : Fin 4) : ℝ :=
  ![p.2, 1 - p.2, p.1 - p.2, (k : ℝ) + 1 - p.1 - p.2] i

private def topCell (k : ℕ) : Set (ℝ × ℝ) := {p | ∀ i, 0 ≤ topSlack k p i}

private def topEdge (k : ℕ) : Set (ℝ × ℝ) :=
  {p | p ∈ topCell k ∧ ∃ i, topSlack k p i = 0}

private noncomputable def topCenter (k : ℕ) : ℝ × ℝ := (((k : ℝ) + 1) / 2, 1 / 2)

private theorem slack_center_pos {k : ℕ} (hk : 1 ≤ k) (i : Fin 4) :
    0 < topSlack k (topCenter k) i := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  fin_cases i <;> simp [topSlack, topCenter] <;> linarith

private theorem slack_bary (k : ℕ) (p q : ℝ × ℝ) (r : ℝ) (i : Fin 4) :
    topSlack k (r • p + (1 - r) • q) i =
      r * topSlack k p i + (1 - r) * topSlack k q i := by
  rcases p with ⟨px, py⟩
  rcases q with ⟨qx, qy⟩
  fin_cases i <;> simp [topSlack, smul_eq_mul] <;> ring

private theorem slack_inj (k : ℕ) {p q : ℝ × ℝ}
    (h : ∀ i, topSlack k p i = topSlack k q i) : p = q := by
  have hy : p.2 = q.2 := h 0
  have hx : p.1 - p.2 = q.1 - q.2 := h 2
  exact Prod.ext (by linarith) hy

private theorem ray_to_boundary {k : ℕ} (hk : 1 ≤ k) {p : ℝ × ℝ} (hp : p ∈ topCell k) :
    p = topCenter k ∨ ∃ (r : ℝ) (q : ℝ × ℝ), 0 ≤ r ∧ r < 1 ∧ q ∈ topEdge k ∧
      p = r • topCenter k + (1 - r) • q := by
  let c := topCenter k
  let u : Fin 4 → ℝ := fun i => topSlack k p i / topSlack k c i
  let S := Finset.univ.image u
  have hS : S.Nonempty := ⟨u 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  let r := S.min' hS
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (S.min'_mem hS)
  have hle (i : Fin 4) : r ≤ u i :=
    S.min'_le _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have ha (i : Fin 4) : r * topSlack k c i ≤ topSlack k p i :=
    (le_div_iff₀ (slack_center_pos hk i)).mp (hle i)
  have he : r * topSlack k c j = topSlack k p j :=
    ((div_eq_iff (ne_of_gt (slack_center_pos hk j))).mp hj).symm
  have hr : 0 ≤ r := by
    change 0 ≤ S.min' hS
    rw [← hj]
    exact div_nonneg (hp j) (slack_center_pos hk j).le
  have hr' : r ≤ 1 := by
    have h₀ := ha 0
    have h₁ := ha 1
    change r * (1 / 2) ≤ p.2 at h₀
    change r * (1 - 1 / 2) ≤ 1 - p.2 at h₁
    linarith
  by_cases hr1 : r = 1
  · left
    apply slack_inj k
    intro i
    have hi : 0 ≤ topSlack k p i - topSlack k c i := by have := ha i; rw [hr1, one_mul] at this; linarith
    have h₀ := ha 0
    have h₁ := ha 1
    have h₂ := ha 2
    have h₃ := ha 3
    rw [hr1, one_mul] at h₀ h₁ h₂ h₃
    have hy : p.2 = c.2 := by
      change c.2 ≤ p.2 at h₀
      change 1 - c.2 ≤ 1 - p.2 at h₁
      linarith
    have hx : p.1 = c.1 := by
      change c.1 - c.2 ≤ p.1 - p.2 at h₂
      change (k : ℝ) + 1 - c.1 - c.2 ≤ (k : ℝ) + 1 - p.1 - p.2 at h₃
      linarith
    exact congrArg (fun z => topSlack k z i) (Prod.ext hx hy)
  · have hpos : 0 < 1 - r := sub_pos.mpr (lt_of_le_of_ne hr' hr1)
    let q : ℝ × ℝ := ((p.1 - r*c.1)/(1-r), (p.2 - r*c.2)/(1-r))
    have hq : p = r • c + (1-r) • q := by
      apply Prod.ext <;> dsimp [q, smul_eq_mul] <;> field_simp <;> ring
    have hsl (i : Fin 4) : (1-r) * topSlack k q i =
        topSlack k p i - r * topSlack k c i := by
      conv_rhs => lhs; rw [hq, slack_bary]
      ring
    refine Or.inr ⟨r, q, hr, lt_of_le_of_ne hr' hr1, ⟨?_, ⟨j, ?_⟩⟩, hq⟩
    · intro i
      apply nonneg_of_mul_nonneg_right _ hpos
      rw [hsl]
      exact sub_nonneg.mpr (ha i)
    · exact (mul_eq_zero.mp (by rw [hsl, he, sub_self])).resolve_left (ne_of_gt hpos)

private theorem ray_coefficient {k : ℕ} (hk : 1 ≤ k) {p q : ℝ × ℝ} {r : ℝ}
    (hq : q ∈ topEdge k) (hr : r ≤ 1)
    (hp : p = r • topCenter k + (1-r) • q) :
    IsLeast (Set.range (fun i => topSlack k p i / topSlack k (topCenter k) i)) r := by
  obtain ⟨hq, j, hj⟩ := hq
  constructor
  · refine ⟨j, (div_eq_iff (ne_of_gt (slack_center_pos hk j))).mpr ?_⟩
    rw [hp, slack_bary, hj, mul_zero, add_zero]
  · rintro a ⟨i, rfl⟩
    apply (le_div_iff₀ (slack_center_pos hk i)).mpr
    rw [hp, slack_bary]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hr) (hq i))

private theorem ray_unique {k : ℕ} (hk : 1 ≤ k) {p q q' : ℝ × ℝ} {r r' : ℝ}
    (hq : q ∈ topEdge k) (hq' : q' ∈ topEdge k)
    (hr : r < 1) (hr' : r' < 1)
    (hp : p = r • topCenter k + (1-r) • q)
    (hp' : p = r' • topCenter k + (1-r') • q') :
    r = r' ∧ q = q' := by
  have he := (ray_coefficient hk hq hr.le hp).unique (ray_coefficient hk hq' hr'.le hp')
  subst r'
  have h := hp.symm.trans hp'
  have hfac : 1 - r ≠ 0 := ne_of_gt (sub_pos.mpr hr)
  refine ⟨rfl, Prod.ext ?_ ?_⟩
  · have hc := congrArg Prod.fst h
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hc
    exact mul_left_cancel₀ hfac (by linarith)
  · have hc := congrArg Prod.snd h
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hc
    exact mul_left_cancel₀ hfac (by linarith)

private noncomputable def pathPoint {k : ℕ} (i : Fin (k + 2)) : ℝ × ℝ :=
  ((i.val : ℝ), if i.val = 0 ∨ i.val = k + 1 then 0 else 1)

private noncomputable def orient (side : Bool) (p : ℝ × ℝ) : ℝ × ℝ :=
  if side then p else (p.1, -p.2)

private noncomputable def centerIndex (m k extra : ℕ) (side : Bool) : Fin (NewN m k extra) :=
  if side then cTopC m k extra else cBotC m k extra

private theorem orient_blend (b : Bool) (p q : ℝ × ℝ) (r s : ℝ) :
    orient b (r • p + s • q) = r • orient b p + s • orient b q := by
  cases b <;> ext <;> simp [orient, smul_eq_mul] <;> ring

private theorem endpoints_path {k : ℕ} (hk : 1 ≤ k) :
    pathPoint (⟨0, by omega⟩ : Fin (k + 2)) = (0, 0) ∧
    pathPoint (⟨1, by omega⟩ : Fin (k + 2)) = (1, 1) ∧
    pathPoint (⟨k, by omega⟩ : Fin (k + 2)) = ((k : ℝ), 1) ∧
    pathPoint (⟨k + 1, by omega⟩ : Fin (k + 2)) = ((k : ℝ) + 1, 0) := by
  have h1 : 1 ≠ k + 1 := by omega
  have hk₀ : k ≠ 0 := by omega
  simp [pathPoint, h1, hk₀]


private theorem center_position {m k extra : ℕ} (side : Bool) (u v : Fin m) :
    newVertex u v (centerIndex m k extra side) = orient side (topCenter k) := by
  have h : cBotC m k extra ≠ cTopC m k extra := by
    intro e
    have he := congrArg Fin.val e
    change m + 2*k + extra + 4 = m + 2*k + extra + 3 at he
    omega
  cases side <;> norm_num [centerIndex, newVertex, orient, topCenter, h, neg_div]

private theorem new_path_position {m k extra : ℕ} (side : Bool) {u v : Fin m}
    (huv : u ≠ v) (i : Fin (k + 2)) :
    newVertex u v (newPath (extra := extra) side u v i) = orient side (pathPoint i) := by
  let z := newPath (extra := extra) side u v i
  change newVertex u v z = _
  have hz : z.val < m + 2*k + extra := by
    rw [newPath_value]; exact path_lt side u v i
  have hzt : z ≠ cTopC m k extra := by
    intro h
    have hh := congrArg Fin.val h
    change z.val = m + 2*k + extra + 3 at hh
    omega
  have hzb : z ≠ cBotC m k extra := by
    intro h
    have hh := congrArg Fin.val h
    change z.val = m + 2*k + extra + 4 at hh
    omega
  have hvu : v.val ≠ u.val := fun h => huv (Fin.ext h.symm)
  unfold newVertex
  rw [if_neg hzt, if_neg hzb]
  change boundaryVertex (k := k) u v (newPath (extra := extra) side u v i).val = _
  rw [newPath_value, oldPath_value]
  have hi := i.isLt
  have hu := u.isLt
  have hv := v.isLt
  by_cases h0 : i.val = 0
  · rw [if_pos h0]
    cases side <;> simp [pathPoint, boundaryVertex, orient, h0]
  · rw [if_neg h0]
    by_cases h1 : i.val = k + 1
    · rw [if_pos h1]
      cases side <;> simp [pathPoint, boundaryVertex, orient, h1, hvu]
    · rw [if_neg h1]
      cases side
      · let z := m + k + (i.val - 1)
        have hzu : z ≠ u.val := by dsimp [z]; omega
        have hzv : z ≠ v.val := by dsimp [z]; omega
        have hno : ¬ (m ≤ z ∧ z < m + k) := by dsimp [z]; omega
        have hyes : m + k ≤ z ∧ z < m + 2*k := by dsimp [z]; omega
        have hsub : z - (m + k) + 1 = i.val := by dsimp [z]; omega
        change boundaryVertex (k := k) u v z = _
        simp only [boundaryVertex, if_neg hzu, if_neg hzv, if_neg hno, if_pos hyes, hsub]
        simp [orient, pathPoint, h0, h1]
      · let z := m + (i.val - 1)
        have hzu : z ≠ u.val := by dsimp [z]; omega
        have hzv : z ≠ v.val := by dsimp [z]; omega
        have hyes : m ≤ z ∧ z < m + k := by dsimp [z]; omega
        have hsub : z - m + 1 = i.val := by dsimp [z]; omega
        change boundaryVertex (k := k) u v z = _
        simp only [boundaryVertex, if_neg hzu, if_neg hzv, if_pos hyes, hsub]
        simp [orient, pathPoint, h0, h1]


private noncomputable def mix (a b t : ℝ) : ℝ := (1 - t) * a + t * b

private theorem mix_interval {a b t : ℝ} (hab : a ≤ b) (ht : t ∈ Icc (0 : ℝ) 1) :
    a ≤ mix a b t ∧ mix a b t ≤ b := by
  unfold mix
  exact ⟨by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr hab)],
    by nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hab)]⟩

private theorem mix_right {a b t : ℝ} (h : mix a b t = b) : a = b ∨ t = 1 := by
  have e : (1 - t) * (a - b) = 0 := by unfold mix at h; linarith
  rcases mul_eq_zero.mp e with ht | ha
  · right; linarith
  · left; linarith

private theorem mix_left {a b t : ℝ} (h : mix a b t = a) : a = b ∨ t = 0 := by
  have e : t * (b - a) = 0 := by unfold mix at h; linarith
  rcases mul_eq_zero.mp e with ht | ha
  · exact Or.inr ht
  · left; linarith

private theorem mix_eq_of_monotone {ι : Type*}
    {xs : ℕ → ℝ} {ws : ℕ → ι → ℝ} (hm : Monotone xs)
    (hw : ∀ m n, xs m = xs n → ws m = ws n)
    {i j : ℕ} {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (he : mix (xs i) (xs (i + 1)) s = mix (xs j) (xs (j + 1)) t) :
    ∀ w, mix (ws i w) (ws (i + 1) w) s = mix (ws j w) (ws (j + 1) w) t := by
  have step {i j : ℕ} {s t : ℝ} (hij : i < j)
      (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
      (he : mix (xs i) (xs (i + 1)) s = mix (xs j) (xs (j + 1)) t) (w : ι) :
      mix (ws i w) (ws (i + 1) w) s = mix (ws j w) (ws (j + 1) w) t := by
    have h₁ := (mix_interval (hm (Nat.le_succ i)) hs).2
    have h₂ := (mix_interval (hm (Nat.le_succ j)) ht).1
    have h₃ := hm (Nat.succ_le_of_lt hij)
    have he₁ : mix (xs i) (xs (i + 1)) s = xs (i + 1) := by linarith
    have he₂ : mix (xs j) (xs (j + 1)) t = xs j := by linarith
    have hem : xs (i + 1) = xs j := by linarith
    have hmid : ws (i + 1) w = ws j w := congrFun (hw (i + 1) j hem) w
    have hs' : mix (ws i w) (ws (i + 1) w) s = ws (i + 1) w := by
      rcases mix_right he₁ with heq | rfl
      · unfold mix; rw [hw i (i + 1) heq]; ring
      · simp [mix]
    have ht' : mix (ws j w) (ws (j + 1) w) t = ws j w := by
      rcases mix_left he₂ with heq | rfl
      · unfold mix; rw [← hw j (j + 1) heq]; ring
      · simp [mix]
    exact hs'.trans (hmid.trans ht'.symm)
  intro w
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact step hij hs ht he w
  · have hh : (s - t) * (xs (i + 1) - xs i) = 0 := by unfold mix at he; linarith
    rcases mul_eq_zero.mp hh with hst | hxx
    · rw [sub_eq_zero.mp hst]
    · have h : xs i = xs (i + 1) := by linarith
      unfold mix
      rw [hw i (i + 1) h]
      ring
  · exact (step hji ht hs he.symm w).symm

private noncomputable def pointWeight {ι : Type*} [DecidableEq ι] (a : ι) (v : ι) : ℝ :=
  if v = a then 1 else 0

private theorem extract_three {ι : Type*} [Fintype ι] (p : ι → ℝ × ℝ)
    {x : ι → ℝ} {c a b : ι} (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b)
    (hs : ∑ i, x i = 1)
    (hx : ∀ i, x i ≠ 0 → i = c ∨ i = a ∨ i = b) :
    x c + x a + x b = 1 ∧
    moment p x = x c • p c + x a • p a + x b • p b := by
  classical
  have sum_three (f : ι → ℝ) (hf : ∀ i, i ≠ c → i ≠ a → i ≠ b → f i = 0) :
      ∑ i, f i = f c + f a + f b := by
    calc
      ∑ i, f i = ∑ i ∈ ({c,a,b} : Finset ι), f i := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        exact hf i hi.1 hi.2.1 hi.2.2
      _ = f c + f a + f b := by simp [hca, hcb, hab, add_assoc]
  have hz (i : ι) (hc : i ≠ c) (ha : i ≠ a) (hb : i ≠ b) : x i = 0 := by
    by_contra h
    exact ((hx i h).resolve_left hc).elim ha hb
  constructor
  · rwa [← sum_three _ hz]
  · apply Prod.ext
    · simp only [moment, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      exact sum_three _ fun i hc ha hb => by rw [hz i hc ha hb, zero_mul]
    · simp only [moment, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      exact sum_three _ fun i hc ha hb => by rw [hz i hc ha hb, zero_mul]

private theorem normalize_three {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ × ℝ) {x : ι → ℝ} {c a b : ι}
    (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b) (hn : ∀ i, 0 ≤ x i)
    (hs : ∑ i, x i = 1)
    (hx : ∀ i, x i ≠ 0 → i = c ∨ i = a ∨ i = b) :
    ∃ r t : ℝ, r ∈ Icc (0 : ℝ) 1 ∧ t ∈ Icc (0 : ℝ) 1 ∧
      (∀ i, x i = r * pointWeight c i +
        (1-r) * ((1-t) * pointWeight a i + t * pointWeight b i)) ∧
      moment p x = r • p c + (1-r) • ((1-t) • p a + t • p b) := by
  obtain ⟨h, hm⟩ := extract_three p hca hcb hab hs hx
  let r := x c
  have hr : r ∈ Icc (0 : ℝ) 1 :=
    ⟨hn c, by dsimp [r]; linarith [hn a, hn b]⟩
  have hz (i : ι) (hc : i ≠ c) (ha : i ≠ a) (hb : i ≠ b) : x i = 0 := by
    by_contra h
    exact ((hx i h).resolve_left hc).elim ha hb
  have assemble (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
      (ha : x a = (1-r)*(1-t)) (hb : x b = (1-r)*t) :
      ∃ t : ℝ, t ∈ Icc (0 : ℝ) 1 ∧
        (∀ i, x i = r * pointWeight c i +
          (1-r) * ((1-t) * pointWeight a i + t * pointWeight b i)) ∧
        moment p x = r • p c + (1-r) • ((1-t) • p a + t • p b) := by
    refine ⟨t, ht, ?_, ?_⟩
    · intro i
      by_cases hc : i = c
      · rw [hc]
        simp [pointWeight, hca, hcb, r]
      by_cases ha' : i = a
      · rw [ha', ha]
        simp [pointWeight, hca.symm, hab]
      by_cases hb' : i = b
      · rw [hb', hb]
        simp [pointWeight, hcb.symm, hab.symm]
      rw [hz i hc ha' hb']
      simp [pointWeight, hc, ha', hb']
    · rw [hm, ha, hb, smul_add, smul_smul, smul_smul, add_assoc]
  refine ⟨r, ?_⟩
  by_cases he : r = 1
  · obtain ⟨t, ht, hc, hp⟩ := assemble 0 (by norm_num)
      (by rw [he]; dsimp [r] at he; nlinarith [hn a, hn b])
      (by rw [he]; dsimp [r] at he; nlinarith [hn a, hn b])
    exact ⟨t, hr, ht, hc, hp⟩
  · have hp : 0 < 1-r := sub_pos.mpr (lt_of_le_of_ne hr.2 he)
    let t := x b / (1-r)
    have ht : t ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (hn b) hp.le, (div_le_one₀ hp).mpr (by dsimp [r]; linarith [hn a])⟩
    have hb : x b = (1-r)*t := by dsimp only [t]; field_simp [ne_of_gt hp]
    have ha : x a = (1-r)*(1-t) := by
      dsimp [r] at hb ⊢
      nlinarith
    obtain ⟨t, ht, hc, hp⟩ := assemble t ht ha hb
    exact ⟨t, hr, ht, hc, hp⟩

private theorem path_mix_unique {ι : Type*} (w : ℕ → ι → ℝ)
    {i j : ℕ} {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1)
    (h : (i : ℝ) + t = (j : ℝ) + s) :
    ∀ v, mix (w i v) (w (i + 1) v) t = mix (w j v) (w (j + 1) v) s := by
  have hm : Monotone (fun n : ℕ => (n : ℝ)) := fun _ _ hn => Nat.cast_le.mpr hn
  have he : mix (i : ℝ) ((i + 1 : ℕ) : ℝ) t = mix (j : ℝ) ((j + 1 : ℕ) : ℝ) s := by
    unfold mix
    push_cast
    linarith
  exact mix_eq_of_monotone hm (fun _ _ h => congrArg w (Nat.cast_injective h)) ht hs he

private abbrev Tag (k : ℕ) := Option (Fin (k + 1))

private noncomputable def qPair {k : ℕ} (tag : Tag k) : (ℝ × ℝ) × (ℝ × ℝ) :=
  match tag with
  | none => ((0, 0), ((k : ℝ) + 1, 0))
  | some i => (pathPoint (⟨i.val, by omega⟩ : Fin (k + 2)),
      pathPoint (⟨i.val + 1, by omega⟩ : Fin (k + 2)))

private noncomputable def vPair {m k extra : ℕ} (side : Bool) (u v : Fin m) (tag : Tag k) :
    Fin (NewN m k extra) × Fin (NewN m k extra) :=
  match tag with
  | none => (cu_n u, cv_n v)
  | some i => (newPath (extra := extra) side u v ⟨i.val, by omega⟩,
      newPath (extra := extra) side u v ⟨i.val + 1, by omega⟩)

private noncomputable def codePoint {k : ℕ} (tag : Tag k) (t : ℝ) : ℝ × ℝ :=
  (1-t) • (qPair tag).1 + t • (qPair tag).2

private noncomputable def codeWeight {m k extra : ℕ} (side : Bool) (u v : Fin m)
    (tag : Tag k) (t : ℝ) (w : Fin (NewN m k extra)) : ℝ :=
  mix (pointWeight (vPair side u v tag).1 w) (pointWeight (vPair side u v tag).2 w) t

private theorem path_in_cell {k : ℕ} (hk : 1 ≤ k) (i : Fin (k + 2)) :
    pathPoint i ∈ topCell k := by
  have hi := i.isLt
  by_cases h0 : i.val = 0
  · have e : i = ⟨0, by omega⟩ := Fin.ext h0
    rw [e, (endpoints_path hk).1]
    intro j
    fin_cases j <;> simp [topSlack] <;> positivity
  by_cases h1 : i.val = k + 1
  · have e : i = ⟨k+1, by omega⟩ := Fin.ext h1
    rw [e, (endpoints_path hk).2.2.2]
    intro j
    fin_cases j <;> simp [topSlack] <;> positivity
  have hil : (1 : ℝ) ≤ i.val := by exact_mod_cast (show 1 ≤ i.val by omega)
  have hiu : (i.val : ℝ) ≤ k := by exact_mod_cast (show i.val ≤ k by omega)
  intro j
  fin_cases j <;> simp [topSlack, pathPoint, h0, h1] <;> first | linarith | omega

private theorem qPair_in_cell {k : ℕ} (hk : 1 ≤ k) (tag : Tag k) :
    (qPair tag).1 ∈ topCell k ∧ (qPair tag).2 ∈ topCell k ∧
      ∃ i, topSlack k (qPair tag).1 i = 0 ∧ topSlack k (qPair tag).2 i = 0 := by
  rcases endpoints_path hk with ⟨eu, el, er, ev⟩
  cases tag with
  | none =>
    refine ⟨?_, ?_, 0, rfl, rfl⟩
    · change (0, 0) ∈ topCell k
      rw [← eu]
      exact path_in_cell hk _
    · change ((k : ℝ) + 1, 0) ∈ topCell k
      rw [← ev]
      exact path_in_cell hk _
  | some j =>
    have hj := j.isLt
    refine ⟨path_in_cell hk _, path_in_cell hk _, ?_⟩
    by_cases h0 : j.val = 0
    · refine ⟨2, ?_, ?_⟩
      · change topSlack k (pathPoint (⟨j.val, by omega⟩ : Fin (k+2))) 2 = 0
        rw [show (⟨j.val, by omega⟩ : Fin (k+2)) = ⟨0, by omega⟩ from Fin.ext h0, eu]
        change (0 : ℝ) - 0 = 0
        ring
      · change topSlack k (pathPoint (⟨j.val+1, by omega⟩ : Fin (k+2))) 2 = 0
        rw [show (⟨j.val+1, by omega⟩ : Fin (k+2)) = ⟨1, by omega⟩ from
          Fin.ext (by change j.val + 1 = 1; omega), el]
        change (1 : ℝ) - 1 = 0
        ring
    by_cases hk' : j.val = k
    · refine ⟨3, ?_, ?_⟩
      · change topSlack k (pathPoint (⟨j.val, by omega⟩ : Fin (k+2))) 3 = 0
        rw [show (⟨j.val, by omega⟩ : Fin (k+2)) = ⟨k, by omega⟩ from Fin.ext hk', er]
        change (k : ℝ) + 1 - k - 1 = 0
        ring
      · change topSlack k (pathPoint (⟨j.val+1, by omega⟩ : Fin (k+2))) 3 = 0
        rw [show (⟨j.val+1, by omega⟩ : Fin (k+2)) = ⟨k+1, by omega⟩ from
          Fin.ext (by change j.val + 1 = k + 1; omega), ev]
        change (k : ℝ) + 1 - ((k : ℝ) + 1) - 0 = 0
        ring
    · have h1 : j.val ≠ k + 1 := by omega
      refine ⟨1, ?_, ?_⟩
      · simp [qPair, topSlack, pathPoint, h0, h1]
      · simp [qPair, topSlack, pathPoint, hk']

private theorem code_in_edge {k : ℕ} (hk : 1 ≤ k) (tag : Tag k) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : codePoint tag t ∈ topEdge k := by
  obtain ⟨ha, hb, i, hia, hib⟩ := qPair_in_cell hk tag
  have hf (j : Fin 4) : topSlack k (codePoint tag t) j =
      (1-t) * topSlack k (qPair tag).1 j + t * topSlack k (qPair tag).2 j := by
    simpa only [codePoint, show 1 - (1-t) = t by ring] using
      slack_bary k (qPair tag).1 (qPair tag).2 (1-t) j
  refine ⟨fun j => ?_, i, ?_⟩
  · rw [hf]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (ha j)) (mul_nonneg ht.1 (hb j))
  · rw [hf, hia, hib]
    ring

private theorem qPair_vertex {m k extra : ℕ} (side : Bool) {u v : Fin m} (huv : u ≠ v)
    (tag : Tag k) :
    newVertex u v (vPair (extra := extra) side u v tag).1 = orient side (qPair tag).1 ∧
    newVertex u v (vPair (extra := extra) side u v tag).2 = orient side (qPair tag).2 := by
  cases tag with
  | none =>
    have h := endpoint_new (k := k) (extra := extra) huv
    cases side <;> simpa [orient, vPair, qPair] using h
  | some i =>
    exact ⟨new_path_position side huv _, new_path_position side huv _⟩

private theorem fan_face_code {m k extra : ℕ} {u v : Fin m}
    {f : Finset (Fin (NewN m k extra))}
    (hf : f ∈ newStrip (k := k) (extra := extra) u v) :
    ∃ (side : Bool) (tag : Tag k), f = {centerIndex m k extra side,
      (vPair side u v tag).1, (vPair side u v tag).2} := by
  simp only [newStrip, cTtop_n, cTbot_n, Finset.mem_union, Finset.mem_insert,
    Finset.mem_image, Finset.mem_univ, true_and] at hf
  rcases hf with (rfl | ⟨i, rfl⟩) | (rfl | ⟨i, rfl⟩)
  · exact ⟨true, none, rfl⟩
  · exact ⟨true, some i, rfl⟩
  · exact ⟨false, none, rfl⟩
  · exact ⟨false, some i, rfl⟩

private theorem face_decode {m k extra : ℕ} (hk : 1 ≤ k) {u v : Fin m} (huv : u ≠ v)
    {x : Fin (NewN m k extra) → ℝ}
    (hx : x ∈ RealSet (newStrip (k := k) (extra := extra) u v)) :
    ∃ (side : Bool) (tag : Tag k) (r t : ℝ), r ∈ Icc (0 : ℝ) 1 ∧ t ∈ Icc (0 : ℝ) 1 ∧
      (∀ i, x i = r * pointWeight (centerIndex m k extra side) i +
        (1-r) * codeWeight side u v tag t i) ∧
      moment (newVertex u v) x = orient side (r • topCenter k + (1-r) • codePoint tag t) := by
  obtain ⟨hx₀, hx₁, f, hf, hs⟩ := hx
  obtain ⟨side, tag, rfl⟩ := fan_face_code (k := k) (extra := extra) hf
  let c := centerIndex m k extra side
  let a := (vPair (extra := extra) side u v tag).1
  let b := (vPair (extra := extra) side u v tag).2
  have hca : c ≠ a := by
    intro e
    have he := congrArg Fin.val e
    have hlt : a.val < m + 2*k + extra := by
      cases tag with
      | none => change u.val < _; have := u.isLt; omega
      | some i => dsimp only [a, vPair]; rw [newPath_value]; exact path_lt side u v _
    cases side <;> simp [c, centerIndex] at he <;> omega
  have hcb : c ≠ b := by
    intro e
    have he := congrArg Fin.val e
    have hlt : b.val < m + 2*k + extra := by
      cases tag with
      | none => change v.val < _; have := v.isLt; omega
      | some i => dsimp only [b, vPair]; rw [newPath_value]; exact path_lt side u v _
    cases side <;> simp [c, centerIndex] at he <;> omega
  have hab : a ≠ b := by
    intro e
    have h := congrArg Fin.val e
    cases tag with
    | none => exact huv (Fin.ext h)
    | some i =>
      dsimp only [a,b,vPair] at h
      rw [newPath_value, newPath_value] at h
      exact ne_path_pair (extra := extra) hk side u v i (Fin.ext h)
  obtain ⟨r,t,hr,ht,hw,hp⟩ := normalize_three (newVertex u v) hca hcb hab hx₀ hx₁
    (fun i hi => by simpa only [Finset.mem_insert, Finset.mem_singleton] using hs i hi)
  have hc := center_position (extra := extra) (k := k) side u v
  obtain ⟨ha,hb⟩ := qPair_vertex (extra := extra) side huv tag
  refine ⟨side,tag,r,t,hr,ht,hw,?_⟩
  rw [hp, hc, ha, hb, codePoint, orient_blend, orient_blend]

private theorem path_zero_vertex {m k extra : ℕ} (side : Bool) (u v : Fin m)
    (i : Fin (k + 2)) (hi : (pathPoint i).2 = 0) :
    newPath (extra := extra) side u v i = cu_n u ∨ newPath (extra := extra) side u v i = cv_n v := by
  by_cases h0 : i.val = 0
  · exact Or.inl (Fin.ext (by rw [newPath_value, oldPath_value, if_pos h0]))
  · by_cases h1 : i.val = k + 1
    · exact Or.inr (Fin.ext (by rw [newPath_value, oldPath_value, if_neg h0, if_pos h1]))
    · simp [pathPoint, h0, h1] at hi

private theorem code_axis_support {m k extra : ℕ} (hk : 1 ≤ k) (side : Bool) (u v : Fin m)
    (tag : Tag k) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hy : (codePoint tag t).2 = 0) :
    ∀ i, i ≠ cu_n (k' := k) (extra := extra) u →
      i ≠ cv_n (k' := k) (extra := extra) v → codeWeight side u v tag t i = 0 := by
  let a := (vPair (extra := extra) side u v tag).1
  let b := (vPair (extra := extra) side u v tag).2
  have posA : 0 ≤ (qPair tag).1.2 := (qPair_in_cell hk tag).1 0
  have posB : 0 ≤ (qPair tag).2.2 := (qPair_in_cell hk tag).2.1 0
  change (1-t) * (qPair tag).1.2 + t * (qPair tag).2.2 = 0 at hy
  have hA : (1-t) * (qPair tag).1.2 = 0 := by
    linarith [mul_nonneg (sub_nonneg.mpr ht.2) posA, mul_nonneg ht.1 posB]
  have hB : t * (qPair tag).2.2 = 0 := by
    linarith [mul_nonneg (sub_nonneg.mpr ht.2) posA, mul_nonneg ht.1 posB]
  have ha : (qPair tag).1.2 = 0 → a = cu_n u ∨ a = cv_n v := by
    cases tag
    · exact fun _ => Or.inl rfl
    · exact path_zero_vertex side u v _
  have hb : (qPair tag).2.2 = 0 → b = cu_n u ∨ b = cv_n v := by
    cases tag
    · exact fun _ => Or.inr rfl
    · exact path_zero_vertex side u v _
  intro i hui hvi
  change (1-t) * pointWeight a i + t * pointWeight b i = 0
  have hAz : (1-t) * pointWeight a i = 0 := by
    rcases mul_eq_zero.mp hA with he | he
    · rw [he, zero_mul]
    · have hia : i ≠ a :=
        fun e => (ha he).elim (fun h => hui (e.trans h)) (fun h => hvi (e.trans h))
      simp [pointWeight, hia]
  have hBz : t * pointWeight b i = 0 := by
    rcases mul_eq_zero.mp hB with he | he
    · rw [he, zero_mul]
    · have hib : i ≠ b :=
        fun e => (hb he).elim (fun h => hui (e.trans h)) (fun h => hvi (e.trans h))
      simp [pointWeight, hib]
  rw [hAz, hBz, add_zero]


private theorem code_sum {m k extra : ℕ} (side : Bool) (u v : Fin m)
    (tag : Tag k) (t : ℝ) :
    ∑ i, codeWeight (extra := extra) side u v tag t i = 1 := by
  simp [codeWeight, mix, pointWeight, Finset.sum_add_distrib, mul_ite,
    Finset.sum_ite_eq', mul_zero]

private theorem code_moment {m k extra : ℕ} (side : Bool) {u v : Fin m} (huv : u ≠ v)
    (tag : Tag k) (t : ℝ) :
    moment (newVertex (extra := extra) u v) (codeWeight side u v tag t) =
      orient side (codePoint tag t) := by
  obtain ⟨ha,hb⟩ := qPair_vertex (extra := extra) side huv tag
  rw [codePoint, orient_blend, ← ha, ← hb]
  apply Prod.ext
  all_goals simp [moment, codeWeight, mix, pointWeight,
    Finset.sum_add_distrib, add_mul, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq', smul_eq_mul]

private theorem code_axis_unique {m k extra : ℕ} (hk : 1 ≤ k) {u v : Fin m} (huv : u ≠ v)
    {side side' : Bool} {tag tag' : Tag k} {t t' : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (h : (codePoint tag t).1 = (codePoint tag' t').1)
    (hy : (codePoint tag t).2 = 0) (hy' : (codePoint tag' t').2 = 0) :
    codeWeight (extra := extra) side u v tag t = codeWeight side' u v tag' t' := by
  let a := cu_n (k' := k) (extra := extra) u
  let b := cv_n (k' := k) (extra := extra) v
  let x := codeWeight (extra := extra) side u v tag t
  let y := codeWeight (extra := extra) side' u v tag' t'
  have hab : a ≠ b := fun h => huv (Fin.ext (congrArg (fun z : Fin (NewN m k extra) => z.val) h))
  have hx := code_axis_support (extra := extra) hk side u v tag ht hy
  have hy := code_axis_support (extra := extra) hk side' u v tag' ht' hy'
  have hs := code_sum (extra := extra) side u v tag t
  have hs' := code_sum (extra := extra) side' u v tag' t'
  have hm := congrArg Prod.fst (code_moment (extra := extra) side huv tag t)
  have hm' := congrArg Prod.fst (code_moment (extra := extra) side' huv tag' t')
  have ho (side : Bool) (p : ℝ × ℝ) : (orient side p).1 = p.1 := by cases side <;> rfl
  rw [ho, ← h] at hm'
  rw [ho] at hm
  have hmk : (moment (newVertex u v) x).1 = (moment (newVertex u v) y).1 := hm.trans hm'.symm
  rw [two_moment _ _ hab hx, two_moment _ _ hab hy,
    (endpoint_new (k := k) (extra := extra) huv).1,
    (endpoint_new (k := k) (extra := extra) huv).2] at hmk
  change x a * 0 + x b * ((k : ℝ)+1) = y a * 0 + y b * ((k : ℝ)+1) at hmk
  have hb : x b = y b := mul_right_cancel₀ (by positivity : (k : ℝ) + 1 ≠ 0) (by simpa using hmk)
  rw [two_sum _ hab hx] at hs
  rw [two_sum _ hab hy] at hs'
  have ha : x a = y a := by change x a + x b = 1 at hs; change y a + y b = 1 at hs'; linarith
  funext i
  by_cases hia : i = a
  · exact hia.symm ▸ ha
  by_cases hib : i = b
  · exact hib.symm ▸ hb
  exact (hx i hia hib).trans (hy i hia hib).symm

private theorem code_on_side_unique {m k extra : ℕ} (hk : 1 ≤ k) {u v : Fin m} (huv : u ≠ v)
    (side : Bool) {tag tag' : Tag k} {t t' : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (h : codePoint tag t = codePoint tag' t') :
    codeWeight (extra := extra) side u v tag t = codeWeight side u v tag' t' := by
  have hx := congrArg Prod.fst h
  by_cases ha : (codePoint tag t).2 = 0
  · exact code_axis_unique hk huv ht ht' hx ha (by rwa [← h])
  cases tag with
  | none => exfalso; apply ha; simp [codePoint, qPair, smul_eq_mul]
  | some i =>
    cases tag' with
    | none => exfalso; apply ha; rw [h]; simp [codePoint, qPair, smul_eq_mul]
    | some j =>
      let W (n : ℕ) (z : Fin (NewN m k extra)) :=
        if hn : n < k + 2 then pointWeight (newPath (extra := extra) side u v ⟨n, hn⟩) z else 0
      have hi := i.isLt
      have hj := j.isLt
      have hx' : (i.val : ℝ) + t = (j.val : ℝ) + t' := by
        simp [codePoint, qPair, pathPoint, smul_eq_mul] at hx
        linarith
      funext z
      have hh := path_mix_unique W ht ht' hx' z
      simpa [W, codeWeight, vPair, show i.val < k+2 by omega, show i.val+1 < k+2 by omega,
        show j.val < k+2 by omega, show j.val+1 < k+2 by omega] using hh

private theorem fan_injective {m k extra : ℕ} (hk : 1 ≤ k) {u v : Fin m} (huv : u ≠ v) :
    InjOn (moment (newVertex (k := k) (extra := extra) u v))
      (RealSet (newStrip (k := k) (extra := extra) u v)) := by
  intro x hx y hy hxy
  obtain ⟨s, tag, r, t, hr, ht, hX, hP⟩ := face_decode hk huv hx
  obtain ⟨s', tag', r', t', hr', ht', hY, hP'⟩ := face_decode hk huv hy
  let P := r • topCenter k + (1-r) • codePoint tag t
  let P' := r' • topCenter k + (1-r') • codePoint tag' t'
  have he : orient s P = orient s' P' := hP.symm.trans (hxy.trans hP')
  have hc := code_in_edge hk tag ht
  have hc' := code_in_edge hk tag' ht'
  by_cases hs : s = s'
  · subst s'
    have hpp : P = P' := by
      cases s
      · have h₁ := congrArg Prod.fst he
        have h₂ := congrArg Prod.snd he
        change P.1 = P'.1 at h₁
        change -P.2 = -P'.2 at h₂
        exact Prod.ext h₁ (neg_injective h₂)
      · exact he
    have hrr := (ray_coefficient hk hc hr.2 (rfl : P = _)).unique
      (ray_coefficient hk hc' hr'.2 hpp)
    have hrr' : r = r' := hrr
    by_cases h1 : r = 1
    · funext i
      rw [hX, hY, ← hrr', h1]
      simp
    · have h1' : r' < 1 := by rw [← hrr']; exact lt_of_le_of_ne hr.2 h1
      have hqq := (ray_unique hk hc hc' (lt_of_le_of_ne hr.2 h1) h1' (rfl : P = _) hpp).2
      have hscale := code_on_side_unique (extra := extra) hk huv s ht ht' hqq
      funext i
      rw [hX, hY, hscale, hrr']
  · have hPpos : 0 ≤ P.2 :=
      add_nonneg (mul_nonneg hr.1 (by norm_num [topCenter]))
        (mul_nonneg (sub_nonneg.mpr hr.2) (hc.1 0))
    have hPpos' : 0 ≤ P'.2 :=
      add_nonneg (mul_nonneg hr'.1 (by norm_num [topCenter]))
        (mul_nonneg (sub_nonneg.mpr hr'.2) (hc'.1 0))
    have hhe := congrArg Prod.snd he
    have hzero : P.2 + P'.2 = 0 := by
      cases s <;> cases s' <;> simp [orient] at hs hhe ⊢ <;> linarith
    have hp : P.2 = 0 := by linarith
    have hp' : P'.2 = 0 := by linarith
    have hd : 0 ≤ (1-r) * (codePoint tag t).2 :=
      mul_nonneg (sub_nonneg.mpr hr.2) (hc.1 0)
    have hd' : 0 ≤ (1-r') * (codePoint tag' t').2 :=
      mul_nonneg (sub_nonneg.mpr hr'.2) (hc'.1 0)
    change r * (1/2) + (1-r) * (codePoint tag t).2 = 0 at hp
    change r' * (1/2) + (1-r') * (codePoint tag' t').2 = 0 at hp'
    have hr0 : r = 0 := by linarith [hr.1]
    have hr0' : r' = 0 := by linarith [hr'.1]
    have hpy : (codePoint tag t).2 = 0 := by simpa [hr0] using hp
    have hpy' : (codePoint tag' t').2 = 0 := by simpa [hr0'] using hp'
    have ho (side : Bool) (p : ℝ × ℝ) : (orient side p).1 = p.1 := by cases side <;> rfl
    have hpx := congrArg Prod.fst he
    rw [ho, ho] at hpx
    have hpx' : (codePoint tag t).1 = (codePoint tag' t').1 := by
      simpa [P, P', hr0, hr0'] using hpx
    have hcode := code_axis_unique (extra := extra) (side := s) (side' := s') hk huv ht ht' hpx' hpy hpy'
    funext i
    rw [hX, hY, hr0, hr0']
    simp [hcode]

private theorem fan_uniqueness : NewChartData := by
  intro m k extra hk u v huv
  exact fan_injective (extra := extra) hk huv

end OMA.P_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H4_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H4_R1_H2_R1.H2 :=
  OMA.P_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H4_R1_H2_R1_H2.fan_uniqueness
