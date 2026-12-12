import OMAReductions.R_Erdos101_erdos_101_R31

namespace OMA.R_Erdos101_erdos_101_R31_H2_R1

open scoped Classical

/-! Delete a point together with all its incident lines. The surviving lines
retain all four witnesses. A uniform additive error in the local degree
estimate thus costs only a linear error in the global count. -/

/-- A finite incidence system with more than d edges per vertex contains
a nonempty restriction of minimum degree strictly greater than d.
The restriction retains the entire support of each surviving edge. -/
def H1 : Prop :=
  ∀ (X : Finset ℝ) (M : Finset (ℝ × ℝ)) (R : ℝ → ℝ × ℝ → Prop) (d : ℝ),
    (∀ e ∈ M, (X.filter (fun x => R x e)).Nonempty) →
    d * X.card < (M.card : ℝ) →
    ∃ (Y : Finset ℝ) (B : Finset (ℝ × ℝ)), Y ⊆ X ∧ B ⊆ M ∧ Y.Nonempty ∧
      (∀ e ∈ B, Y.filter (fun x => R x e) = X.filter (fun x => R x e)) ∧
      ∀ x ∈ Y, d < ((B.filter (R x)).card : ℝ)

/-- Local geometric problem. Find just one point of sublinear degree,
allowing an additive constant uniform over all graphs and line families. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ,
    ∀ (Y : Finset ℝ) (f : ℝ → ℝ) (B : Finset (ℝ × ℝ)),
      Y.Nonempty →
      (∀ m c : ℝ, (Y.filter (fun x => f x = m * x + c)).card ≤ 4) →
      (∀ e ∈ B, (Y.filter (fun x => f x = e.1 * x + e.2)).card = 4) →
      ∃ x ∈ Y, ((B.filter (fun e => f x = e.1 * x + e.2)).card : ℝ) ≤
        δ * Y.card + C

theorem peeling : H1 := by
  intro X M R d
  induction X using Finset.strongInductionOn generalizing M with
  | _ X ih =>
    intro hs hd
    have hn : X.Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty.mp hem] at hs hd
      simp at hs hd
      grind
    by_cases hall : ∀ x ∈ X, d < ((M.filter (R x)).card : ℝ)
    · exact ⟨X, M, Finset.Subset.refl _, Finset.Subset.refl _, hn, fun _ _ => rfl, hall⟩
    push Not at hall
    obtain ⟨x, hx, hlow⟩ := hall
    let A := M.filter (fun e => ¬ R x e)
    have keep : ∀ e ∈ A, (X.erase x).filter (fun y => R y e) =
        X.filter (fun y => R y e) := by
      intro e he
      have hne := (Finset.mem_filter.mp he).2
      ext y
      simp only [Finset.mem_filter, Finset.mem_erase]
      grind
    have ha : ∀ e ∈ A, ((X.erase x).filter (fun y => R y e)).Nonempty := by
      intro e he
      rw [keep e he]
      exact hs e (Finset.mem_filter.mp he).1
    have hc : ((M.filter (R x)).card : ℝ) + A.card = M.card := by
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := M) (R x)
    have he : ((X.erase x).card : ℝ) + 1 = X.card := by
      exact_mod_cast Finset.card_erase_add_one hx
    have hd' : d * (X.erase x).card < (A.card : ℝ) := by
      rw [← he, mul_add, mul_one, ← hc] at hd
      linarith
    obtain ⟨Y, B, hY, hB, hy, hk, hb⟩ :=
      ih (X.erase x) (Finset.erase_ssubset hx) A ha hd'
    exact ⟨Y, B, hY.trans (Finset.erase_subset _ _), hB.trans (Finset.filter_subset _ _),
      hy, fun e h => (hk e h).trans (keep e (hB h)), hb⟩

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R31.H2 := by
  intro peel localBound ε hε _
  have hp : 0 < ε / 2 := half_pos hε
  obtain ⟨C, hC⟩ := localBound (ε / 2) hp
  obtain ⟨N, hN⟩ := exists_nat_gt (C / (ε / 2))
  refine ⟨N, ?_⟩
  intro X f M hsize _ hd cap four _ _ _
  let R : ℝ → ℝ × ℝ → Prop := fun x e => f x = e.1 * x + e.2
  have hs : ∀ e ∈ M, (X.filter (fun x => R x e)).Nonempty := by
    intro e he
    apply Finset.card_pos.mp
    change 0 < (X.filter (fun x => f x = e.1 * x + e.2)).card
    rw [four e he]
    decide
  rw [sq, ← mul_assoc] at hd
  obtain ⟨Y, B, hY, hB, hn, hk, hb⟩ := peel X M R (ε * X.card) hs hd
  obtain ⟨x, hx, hl⟩ := hC Y f B hn
    (fun m c => (Finset.card_le_card (Finset.filter_subset_filter _ hY)).trans (cap m c))
    (fun e he => (congrArg Finset.card (hk e he)).trans (four e (hB he)))
  have hu : (Y.card : ℝ) ≤ X.card := by exact_mod_cast Finset.card_le_card hY
  have hv : (N : ℝ) ≤ X.card := by exact_mod_cast hsize
  have hw := (div_lt_iff₀ hp).mp (hN.trans_le hv)
  specialize hb x hx
  unfold R at hb
  linarith [mul_le_mul_of_nonneg_left hu hp.le]

end OMA.R_Erdos101_erdos_101_R31_H2_R1
