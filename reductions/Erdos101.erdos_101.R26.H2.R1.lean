import OMAReductions.R_Erdos101_erdos_101_R26

/-!
A minimal set violating the bound m n + δ n² / 2 has many crossing lines
across *every* nontrivial partition. Thus it suffices to find just one
sparse cut in each large configuration. The two parts may be very unequal.
-/

namespace OMA.R_Erdos101_erdos_101_R26_H2_R1

open EuclideanGeometry
open scoped Classical Finset

/-- Extraction of a subset with large increments across all cuts. -/
def H1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (f : Finset V → ℕ) (S : Finset V) (m : ℕ) (δ : ℝ),
    0 < δ → (∀ U ⊆ S, f U ≤ U.card ^ 2) →
    (m : ℝ) * S.card + δ / 2 * (S.card : ℝ) ^ 2 < f S →
    ∃ T ⊆ S, m ≤ T.card ∧
      ∀ (A D : Finset V), A.Nonempty → D.Nonempty → Disjoint A D → A ∪ D = T →
        (f A : ℝ) + f D + δ * A.card * D.card < f T

/-- A sparse cut for the four-point lines of a planar set with no five
collinear points. Only lines meeting both parts enter the estimate. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ m : ℕ, ∀ T : Finset ℝ²,
    m ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
    ∃ A D : Finset ℝ², A.Nonempty ∧ D.Nonempty ∧ Disjoint A D ∧ A ∪ D = T ∧
      ((((OMA.R_Erdos101_erdos_101_R26.four_lines_finite T).toFinset.filter
        (fun L => (∃ x ∈ A, x ∈ L) ∧ (∃ y ∈ D, y ∈ L))).card : ℝ)
        ≤ δ * A.card * D.card)

theorem extraction : H1 := by
  intro V inst f S m δ hδ cap dense
  let cost (n : ℕ) : ℝ := (m : ℝ) * n + δ / 2 * (n : ℝ) ^ 2
  let bad := S.powerset.filter (fun U => cost U.card < f U)
  have hS : S ∈ bad := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.Subset.refl S), dense⟩
  obtain ⟨T, ht, hmin⟩ := Finset.exists_min_image bad Finset.card ⟨S, hS⟩
  obtain ⟨hts, hgt⟩ := Finset.mem_filter.mp ht
  have sub := Finset.mem_powerset.mp hts
  have small : ∀ U ⊆ T, U.card < T.card → (f U : ℝ) ≤ cost U.card := by
    intro U hu hlt
    by_contra! h
    exact (Nat.not_le_of_lt hlt) (hmin U (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (hu.trans sub), h⟩))
  refine ⟨T, sub, ?_, ?_⟩
  · by_contra! h
    have hcap : f T ≤ m * T.card :=
      (cap T sub).trans (by rw [sq]; exact Nat.mul_le_mul_right _ h.le)
    have hreal : (f T : ℝ) ≤ (m : ℝ) * T.card := by exact_mod_cast hcap
    exact hgt.not_ge (hreal.trans (le_add_of_nonneg_right (by positivity)))
  · intro A D ha hd hdis hpart
    subst T
    have hcard := Finset.card_union_of_disjoint hdis
    have hA := small A Finset.subset_union_left
      (by rw [hcard]; exact Nat.lt_add_of_pos_right (Finset.card_pos.mpr hd))
    have hD := small D Finset.subset_union_right
      (by rw [hcard]; exact Nat.lt_add_of_pos_left (Finset.card_pos.mpr ha))
    refine lt_of_le_of_lt ?_ hgt
    rw [hcard]
    calc
      _ ≤ cost A.card + cost D.card + δ * A.card * D.card :=
        add_le_add_left (add_le_add hA hD) _
      _ = cost (A.card + D.card) := by unfold cost; rw [Nat.cast_add]; ring

open OMA.R_Erdos101_erdos_101_R26 (four_lines_finite pair_bound)

/-- A line survives restriction if all its incident points survive. -/
lemma keep_line {U T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hu : U ⊆ T) (hl : L ∈ linesWithPointsFor 4 (T : Set ℝ²))
    (keep : ∀ x ∈ T, x ∈ L → x ∈ U) :
    L ∈ linesWithPointsFor 4 (U : Set ℝ²) := by
  have he : (L : Set ℝ²) ∩ (U : Set ℝ²) = (L : Set ℝ²) ∩ (T : Set ℝ²) := by
    ext x
    exact ⟨fun h => ⟨h.1, hu h.2⟩, fun h => ⟨h.1, keep x h.2 h.1⟩⟩
  refine ⟨?_, he ▸ hl.2⟩
  obtain ⟨p, hp, q, hq, hne, eq⟩ := hl.1
  have hpL : p ∈ L := eq ▸ left_mem_affineSpan_pair ℝ p q
  have hqL : q ∈ L := eq ▸ right_mem_affineSpan_pair ℝ p q
  exact ⟨p, keep p hp hpL, q, keep q hq hqL, hne, eq⟩

/-- Every line either survives on one side or meets both sides. -/
lemma cut_bound (A D T : Finset ℝ²) (hp : A ∪ D = T) :
    let F := fun U : Finset ℝ² => (four_lines_finite U).toFinset
    (F T).card ≤ (F A).card + (F D).card +
      ((F T).filter (fun L => (∃ x ∈ A, x ∈ L) ∧ (∃ y ∈ D, y ∈ L))).card := by
  subst T
  intro F
  let X := (F (A ∪ D)).filter (fun L => (∃ x ∈ A, x ∈ L) ∧ (∃ y ∈ D, y ∈ L))
  have inc : F (A ∪ D) ⊆ (F A ∪ F D) ∪ X := by
    intro L hL
    have hl := (four_lines_finite (A ∪ D)).mem_toFinset.mp hL
    by_cases ha : ∃ x ∈ A, x ∈ L
    · by_cases hd : ∃ y ∈ D, y ∈ L
      · exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨hL, ha, hd⟩))
      · refine Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl
          ((four_lines_finite A).mem_toFinset.mpr (keep_line Finset.subset_union_left hl ?_)))))
        intro x hx hxL
        exact (Finset.mem_union.mp hx).resolve_right (fun h => hd ⟨x, h, hxL⟩)
    · refine Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inr
        ((four_lines_finite D).mem_toFinset.mpr (keep_line Finset.subset_union_right hl ?_)))))
      intro x hx hxL
      exact (Finset.mem_union.mp hx).resolve_left (fun h => ha ⟨x, h, hxL⟩)
  exact (Finset.card_le_card inc).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))

lemma square_bound (U : Finset ℝ²) :
    (four_lines_finite U).toFinset.card ≤ U.card ^ 2 := by
  have h := pair_bound (S := U) (B := (four_lines_finite U).toFinset)
    (fun _ hL => (four_lines_finite U).mem_toFinset.mp hL)
  rw [sq]
  exact le_trans (by omega : (four_lines_finite U).toFinset.card ≤ 12 *
    (four_lines_finite U).toFinset.card) (h.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))

/-- The linear term pays for all subsets below the cut threshold. -/
lemma global_bound (extract : H1) (cuts : H2) (δ : ℝ) (hδ : 0 < δ) :
    ∃ m : ℕ, ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) →
      ((four_lines_finite S).toFinset.card : ℝ) ≤
        (m : ℝ) * S.card + δ / 2 * (S.card : ℝ) ^ 2 := by
  obtain ⟨m, hm⟩ := cuts δ hδ
  refine ⟨m, ?_⟩
  intro S hfree
  let F := fun U : Finset ℝ² => (four_lines_finite U).toFinset
  by_contra! hd
  obtain ⟨T, hts, hlarge, hcuts⟩ :=
    extract ℝ² (fun U => (F U).card) S m δ hδ (fun U _ => square_bound U) hd
  have ht : NonCollinearFor 5 (T : Set ℝ²) :=
    NonCollinearFor.subset (Finset.coe_subset.mpr hts) hfree
  obtain ⟨A, D, ha, hd', hdis, hp, hsparse⟩ := hm T hlarge ht
  let X := (F T).filter (fun L => (∃ x ∈ A, x ∈ L) ∧ (∃ y ∈ D, y ∈ L))
  have hc : (F T).card ≤ (F A).card + (F D).card + X.card := cut_bound A D T hp
  have hr : ((F T).card : ℝ) ≤ ((F A).card : ℝ) + (F D).card + X.card := by
    exact_mod_cast hc
  exact (hcuts A D ha hd' hdis hp).not_ge (hr.trans (add_le_add_right hsparse _))

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R26.H2 := by
  intro extract cuts ε hε _
  obtain ⟨m, hm⟩ := global_bound extract cuts ε hε
  obtain ⟨N, hn⟩ := exists_nat_gt ((m : ℝ) / (ε / 2))
  refine ⟨N, ?_⟩
  intro S Ghost B Ba Bb a b hsize hfree hB _ hd
  have sub : B ⊆ (four_lines_finite S).toFinset :=
    fun L hL => (four_lines_finite S).mem_toFinset.mpr ((hB L).mp hL)
  have hN : (N : ℝ) ≤ S.card := Nat.cast_le.mpr hsize
  have hlin := (div_lt_iff₀ (half_pos hε)).mp (hn.trans_le hN)
  have bound : (B.card : ℝ) ≤ ε * (S.card : ℝ) ^ 2 := by
    calc
      _ ≤ ((four_lines_finite S).toFinset.card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card sub)
      _ ≤ (m : ℝ) * S.card + ε / 2 * (S.card : ℝ) ^ 2 := hm S hfree
      _ ≤ ((S.card : ℝ) * (ε / 2)) * S.card + ε / 2 * (S.card : ℝ) ^ 2 :=
        add_le_add_left (mul_le_mul_of_nonneg_right hlin.le (Nat.cast_nonneg _)) _
      _ = ε * (S.card : ℝ) ^ 2 := by ring
  exact False.elim (hd.not_ge bound)

end OMA.R_Erdos101_erdos_101_R26_H2_R1
