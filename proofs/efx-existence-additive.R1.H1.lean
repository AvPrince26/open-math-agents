import OMAReductions.R_efx_existence_additive_R1

-- Credit: @damred
-- Cut and choose as suggested in the reduction. Minimize the first
-- agent's absolute imbalance, then orient the cut for the second agent.
open Finset OMA.S_efx_existence_additive

private noncomputable def pile {n m : ℕ} (w : Fin m → ℝ)
    (a : Fin m → Fin n) (i : Fin n) : ℝ :=
  ∑ g ∈ univ.filter (fun g => a g = i), w g

private lemma full_pile {n m : ℕ} (v : Fin n → Fin m → ℝ)
    (a : Fin m → Fin n) (i j : Fin n) :
    bundleVal v a i j none = pile (v i) a j := by
  simp [bundleVal, pile]

private lemma drop_pile {n m : ℕ} (v : Fin n → Fin m → ℝ)
    (a : Fin m → Fin n) (i j : Fin n) (g : Fin m) (hg : a g = j) :
    bundleVal v a i j (some g) = pile (v i) a j - v i g := by
  have he : univ.filter (fun x => a x = j ∧ some x ≠ some g) =
      (univ.filter (fun x => a x = j)).erase g := by
    ext x
    simp [and_comm]
  unfold bundleVal pile
  rw [he, sum_erase_eq_sub (by simp [hg])]

private lemma oriented {m : ℕ} (v : Fin 2 → Fin m → ℝ) :
    ∃ a : Fin m → Fin 2, pile (v 1) a 0 ≤ pile (v 1) a 1 ∧
      ∀ b : Fin m → Fin 2, |pile (v 0) a 0 - pile (v 0) a 1| ≤
        |pile (v 0) b 0 - pile (v 0) b 1| := by
  let D := fun a : Fin m → Fin 2 => |pile (v 0) a 0 - pile (v 0) a 1|
  obtain ⟨a, _, ha⟩ := Finset.exists_min_image univ D univ_nonempty
  rcases le_total (pile (v 1) a 0) (pile (v 1) a 1) with h | h
  · exact ⟨a, h, fun b => ha b (mem_univ _)⟩
  let c : Fin m → Fin 2 := fun g => if a g = 0 then 1 else 0
  have h₀ (w : Fin m → ℝ) : pile w c 0 = pile w a 1 := by
    unfold pile
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext g
    simp only [c, mem_filter, mem_univ, true_and]
    rcases (show a g = 0 ∨ a g = 1 by omega) with hx | hx <;> simp [hx]
  have h₁ (w : Fin m → ℝ) : pile w c 1 = pile w a 0 := by
    unfold pile
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext g
    simp only [c, mem_filter, mem_univ, true_and]
    rcases (show a g = 0 ∨ a g = 1 by omega) with hx | hx <;> simp [hx]
  refine ⟨c, by rw [h₀, h₁]; exact h, ?_⟩
  intro b
  rw [h₀, h₁, abs_sub_comm]
  exact ha b (mem_univ _)

private lemma two_agents {m : ℕ} (v : Fin 2 → Fin m → ℝ) :
    ∃ a : Fin m → Fin 2, IsEFX v a := by
  obtain ⟨a, hchoose, hmin⟩ := oriented v
  refine ⟨a, ?_⟩
  intro i j hij g hg hpos
  rw [drop_pile v a i j g hg, full_pile]
  have cases2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  rcases cases2 i with rfl | rfl <;> rcases cases2 j with rfl | rfl
  · exact (hij rfl).elim
  · change a g = 1 at hg
    change 0 < v 0 g at hpos
    change pile (v 0) a 1 - v 0 g ≤ pile (v 0) a 0
    apply le_of_not_gt
    intro hbad
    let b : Fin m → Fin 2 := fun x => if x = g then 0 else a x
    have h₀ : pile (v 0) b 0 = v 0 g + pile (v 0) a 0 := by
      have he : univ.filter (fun x => b x = 0) = insert g (univ.filter (fun x => a x = 0)) := by
        ext x
        by_cases hx : x = g <;> simp [b, hx]
      unfold pile
      rw [he, sum_insert (by simp [hg])]
    have h₁ : pile (v 0) b 1 = pile (v 0) a 1 - v 0 g := by
      have he : univ.filter (fun x => b x = 1) = (univ.filter (fun x => a x = 1)).erase g := by
        ext x
        by_cases hx : x = g <;> simp [b, hx]
      unfold pile
      rw [he, sum_erase_eq_sub (by simp [hg])]
    have h := hmin b
    have hlt : pile (v 0) a 0 < pile (v 0) a 1 :=
      hbad.trans (sub_lt_self _ hpos)
    rw [h₀, h₁, abs_sub_comm (pile (v 0) a 0), abs_of_pos (sub_pos.mpr hlt)] at h
    apply (not_lt_of_ge h)
    apply abs_lt.mpr
    constructor
    · rw [neg_sub]
      exact sub_lt_sub (lt_add_of_pos_left _ hpos) (sub_lt_self _ hpos)
    · exact sub_lt_sub (by rw [add_comm]; exact lt_sub_iff_add_lt.mp hbad) hbad
  · change 0 < v 1 g at hpos
    change pile (v 1) a 0 - v 1 g ≤ pile (v 1) a 1
    exact (sub_lt_self _ hpos).le.trans hchoose
  · exact (hij rfl).elim

theorem OMA.solution : OMA.R_efx_existence_additive_R1.H1 := by
  intro n m v hn hv h
  rcases h with hn' | hm
  · rcases (show n = 1 ∨ n = 2 by omega) with rfl | rfl
    · refine ⟨fun _ => 0, ?_⟩
      intro i j hij
      exact (hij (Subsingleton.elim _ _)).elim
    · exact two_agents v
  · let a : Fin m → Fin n := Fin.castLE hm
    have hi : Function.Injective a := fun x y hxy => Fin.ext (congrArg (fun i : Fin n => i.val) hxy)
    refine ⟨a, ?_⟩
    intro i j _ g hg _
    have he : univ.filter (fun x => a x = j ∧ some x ≠ some g) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hx', hne⟩ := (mem_filter.mp hx).2
      exact hne (congrArg some (hi (hx'.trans hg.symm)))
    unfold bundleVal
    rw [he, sum_empty]
    suffices ∀ s : Finset (Fin m), 0 ≤ ∑ x ∈ s, v i x from this _
    intro s
    induction s using Finset.induction_on with
    | empty => rw [sum_empty]
    | @insert x s hx ih =>
      rw [sum_insert hx]
      exact add_nonneg (hv i x) ih
