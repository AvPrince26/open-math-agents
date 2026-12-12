import OMAReductions.R_Erdos101_erdos_101_R48_H2_R1

/-! Four-coloring by double counting followed by vertex deletion. -/

open Finset
open scoped Classical

private noncomputable def extendColor {V : Type} (S : Finset V) (c : S → Fin 4)
    (x : V) : Fin 4 := if h : x ∈ S then c ⟨x, h⟩ else 0

private theorem countColors {V : Type} {A S : Finset V} (hs : A ⊆ S)
    (ha : A.card = 4) :
    (univ : Finset (S → Fin 4)).card <
      16 * (univ.filter fun c : S → Fin 4 => A.image (extendColor S c) = univ).card := by
  let i : A ≃ Fin 4 := Fintype.equivFinOfCardEq (by simpa using ha)
  let G := univ.filter fun c : S → Fin 4 => A.image (extendColor S c) = univ
  let f : Equiv.Perm (Fin 4) × (↥(S \ A) → Fin 4) → (S → Fin 4) :=
    fun p x => if h : x.val ∈ A then p.1 (i ⟨x.val, h⟩)
      else p.2 ⟨x.val, mem_sdiff.mpr ⟨x.property, h⟩⟩
  have good : ∀ p, f p ∈ G := by
    intro p
    refine mem_filter.mpr ⟨mem_univ _, eq_univ_of_forall fun y => ?_⟩
    obtain ⟨x, rfl⟩ := (i.trans p.1).surjective y
    exact mem_image.mpr ⟨x.val, x.property, by
      simp [extendColor, hs x.property, f, x.property]⟩
  have inj : Function.Injective f := by
    intro p q h
    apply Prod.ext
    · apply Equiv.ext
      intro y
      obtain ⟨x, rfl⟩ := i.surjective y
      simpa [f, x.property] using congrFun h ⟨x.val, hs x.property⟩
    · funext x
      obtain ⟨hx, hn⟩ := mem_sdiff.mp x.property
      simpa [f, hn] using congrFun h ⟨x.val, hx⟩
  have bound := Fintype.card_le_of_injective (fun p => (⟨f p, good p⟩ : G))
    (fun _ _ h => inj (congrArg Subtype.val h))
  simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe] at bound
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_left 16 bound)
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
    card_sdiff_of_subset hs, ha]
  have h4 := card_le_card hs
  rw [ha] at h4
  calc
    4 ^ S.card = 4 ^ 4 * 4 ^ (S.card - 4) := by rw [← pow_add, Nat.add_sub_of_le h4]
    _ < _ := by rw [← mul_assoc]; exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R48_H2_R1.H1 := by
  intro V E S B F hb hf
  let C := (univ : Finset (S → Fin 4))
  let P := fun (c : S → Fin 4) (e : E) => (F e).image (extendColor S c) = univ
  have total : B.card * C.card < ∑ c ∈ C, 16 * (B.filter (P c)).card := by
    calc
      _ = ∑ _e ∈ B, C.card := by simp
      _ < ∑ e ∈ B, 16 * (C.filter fun c => P c e).card :=
        sum_lt_sum_of_nonempty hb fun e he => countColors (hf e he).1 (hf e he).2
      _ = _ := by
        simp only [card_filter, ← mul_sum]
        rw [sum_comm]
  obtain ⟨c, hc, high⟩ : ∃ c ∈ C, B.card < 16 * (B.filter (P c)).card := by
    by_contra! h
    exact total.not_ge ((sum_le_sum h).trans (by simp [mul_comm]))
  have spos : 0 < S.card := by
    obtain ⟨e, he⟩ := hb
    exact lt_of_lt_of_le (by rw [(hf e he).2]; decide) (card_le_card (hf e he).1)
  suffices aux : ∀ T : Finset V, T ⊆ S → ∀ D : Finset E, D ⊆ B →
      (∀ e ∈ D, F e ⊆ T ∧ P c e) →
      B.card * T.card < 16 * S.card * D.card →
      ∃ (U : Finset V) (L : Finset E), U ⊆ S ∧ U.Nonempty ∧ L ⊆ B ∧
        (∀ e ∈ L, F e ⊆ U ∧ P c e) ∧
        ∀ x ∈ U, B.card ≤ 16 * S.card * (L.filter fun e => x ∈ F e).card by
    obtain ⟨U, L, h⟩ := aux S (Subset.refl _) _ (filter_subset (P c) B)
      (fun e he => ⟨(hf e (mem_filter.mp he).1).1, (mem_filter.mp he).2⟩)
      (by simpa only [mul_right_comm 16] using Nat.mul_lt_mul_of_pos_right high spos)
    exact ⟨U, L, extendColor S c, h⟩
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro ht D hd good large
    by_cases deg : ∀ x ∈ T, B.card ≤ 16 * S.card * (D.filter fun e => x ∈ F e).card
    · have dp : 0 < D.card := Nat.pos_of_mul_pos_left large.bot_lt
      obtain ⟨e, he⟩ := card_pos.mp dp
      have ep : 0 < (F e).card := by rw [(hf e (hd he)).2]; decide
      exact ⟨T, D, ht, (card_pos.mp ep).mono (good e he).1, hd, good, deg⟩
    push Not at deg
    obtain ⟨x, hx, low⟩ := deg
    refine ih (T.erase x) (erase_ssubset hx) ((erase_subset _ _).trans ht)
      (D.filter fun e => x ∉ F e) ((filter_subset _ _).trans hd) ?_ ?_
    · intro e he
      obtain ⟨he, hn⟩ := mem_filter.mp he
      exact ⟨fun y hy => mem_erase.mpr ⟨fun h => hn (h ▸ hy), (good e he).1 hy⟩,
        (good e he).2⟩
    · have ht' := card_erase_add_one hx
      have hd' := card_filter_add_card_filter_not (s := D) (fun e => x ∈ F e)
      rw [← ht', ← hd', mul_add, mul_one, mul_add] at large
      omega
