import OMAReductions.R_Erdos101_erdos_101_R59_H2_R1

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R59_H2_R1.H1 := by
  intro S B four
  let C := (↥S → Fin 4)
  let U : Finset C := Finset.univ
  let good (c : C) (L : AffineSubspace ℝ ℝ²) :=
    ∀ i : Fin 4, ∃ x : ↥S, x.val ∈ L ∧ c x = i
  have count (L : AffineSubspace ℝ ℝ²) (hl : L ∈ B) :
      U.card ≤ 256 * (U.filter fun c => good c L).card := by
    let T := S.filter fun x => x ∈ L
    have ht : Fintype.card ↥T = 4 := (Fintype.card_coe T).trans (four L hl)
    let e : ↥T ≃ Fin 4 := Fintype.equivFinOfCardEq ht
    let inc (x : ↥T) : ↥S := ⟨x.val, (Finset.mem_filter.mp x.property).1⟩
    -- Save the original colours so overwriting the trace is reversible.
    let paint (c : C) : C := fun x =>
      if h : x.val ∈ T then e ⟨x.val, h⟩ else c x
    let G := U.filter fun c => good c L
    have mem (c : C) : paint c ∈ G := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro i
      obtain ⟨x, rfl⟩ := e.surjective i
      refine ⟨inc x, (Finset.mem_filter.mp x.property).2, ?_⟩
      simp [paint, inc, x.property]
    let encode (c : C) : (↥T → Fin 4) × ↥G := (c ∘ inc, ⟨paint c, mem c⟩)
    have inj : Function.Injective encode := by
      intro c d h
      have hp : paint c = paint d := congrArg (fun z => z.2.val) h
      funext x
      by_cases hx : x.val ∈ T
      · exact congrArg (fun z => z.1 ⟨x.val, hx⟩) h
      · simpa [paint, hx] using congrFun hp x
    have bound := Fintype.card_le_of_injective encode inj
    rw [Fintype.card_prod, Fintype.card_fun (α := ↥T), ht, Fintype.card_fin, Fintype.card_coe] at bound
    exact bound
  by_contra hn
  have small (c : C) (_ : c ∈ U) :
      256 * (B.filter (good c)).card < B.card := by
    by_contra! h
    apply hn
    refine ⟨fun x => if hx : x ∈ S then c ⟨x, hx⟩ else 0, B.filter (good c),
      Finset.filter_subset _ _, h, ?_⟩
    intro L hl i
    obtain ⟨x, hx, hi⟩ := (Finset.mem_filter.mp hl).2 i
    exact ⟨x.val, x.property, hx, by simpa [x.property] using hi⟩
  have lt := Finset.sum_lt_sum_of_nonempty (show U.Nonempty from
    ⟨fun _ => 0, Finset.mem_univ _⟩) small
  have le := Finset.sum_le_sum count
  have swap : (∑ c ∈ U, (B.filter (good c)).card) =
      ∑ L ∈ B, (U.filter fun c => good c L).card := by
    have aux {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] :
        (s.filter p).card = ∑ x ∈ s, if p x then 1 else 0 := by
      simp [Finset.sum_boole]
    simp_rw [aux]
    exact Finset.sum_comm
  rw [← Finset.mul_sum, swap, Finset.sum_const, smul_eq_mul, mul_comm U.card] at lt
  rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at le
  exact lt.not_ge le
