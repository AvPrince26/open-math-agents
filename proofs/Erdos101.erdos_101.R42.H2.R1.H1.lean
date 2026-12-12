import OMAReductions.R_Erdos101_erdos_101_R42_H2_R1

open scoped Classical
open Finset

private noncomputable def extendColor {α : Type} (U : Finset α) (c : U → Fin 4) (x : α) : Fin 4 :=
  if h : x ∈ U then c ⟨x,h⟩ else 0

private theorem countColors {α : Type} (U E : Finset α) (sub : E ⊆ U)
    (four : E.card = 4) :
    Fintype.card (U → Fin 4) ≤ 16 *
      (univ.filter (fun c : U → Fin 4 => Set.InjOn (extendColor U c) (E : Set α))).card := by
  let A := (E ↪ Fin 4) × (↥(U \ E) → Fin 4)
  let join : A → U → Fin 4 := fun a x =>
    if h : x.val ∈ E then a.1 ⟨x.val,h⟩
    else a.2 ⟨x.val, mem_sdiff.mpr ⟨x.property,h⟩⟩
  have onE (a : A) (x : α) (hx : x ∈ E) :
      extendColor U (join a) x = a.1 ⟨x,hx⟩ := by
    simp [extendColor, sub hx, join, hx]
  have inj : Function.Injective join := by
    intro a b hab
    apply Prod.ext
    · ext x : 1
      have h := congrFun hab ⟨x.val, sub x.property⟩
      simpa [join, x.property] using h
    · funext x
      obtain ⟨hu, hn⟩ := mem_sdiff.mp x.property
      have h := congrFun hab ⟨x.val, hu⟩
      simpa [join, hn] using h
  have cnt : Fintype.card A ≤
      (univ.filter (fun c : U → Fin 4 => Set.InjOn (extendColor U c) (E : Set α))).card := by
    rw [← card_univ]
    apply card_le_card_of_injOn join _ inj.injOn
    intro a _
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro x hx y hy h
    rw [onE a x hx, onE a y hy] at h
    exact congrArg Subtype.val (a.1.injective h)
  refine le_trans ?_ (Nat.mul_le_mul_left 16 cnt)
  simp only [A, Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_coe]
  rw [← card_sdiff_add_card_eq_card sub, four, pow_add]
  rw [show Nat.descFactorial 4 4 = 24 by decide]
  omega

private theorem coloring {α β : Type} (B : Finset β) (e : β → Finset α)
    (four : ∀ L ∈ B, (e L).card = 4) :
    ∃ (c : α → Fin 4) (C : Finset β), C ⊆ B ∧ B.card ≤ 16 * C.card ∧
      ∀ L ∈ C, Set.InjOn c (e L : Set α) := by
  let U := B.biUnion e
  let F := (univ : Finset (U → Fin 4))
  let good := fun (c : U → Fin 4) L => Set.InjOn (extendColor U c) (e L : Set _)
  let C := fun c => B.filter (good c)
  obtain ⟨c, hc, best⟩ := exists_max_image F (fun d => (C d).card) univ_nonempty
  refine ⟨extendColor U c, C c, filter_subset _ _, ?_, fun _ h => (mem_filter.mp h).2⟩
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr (show F.Nonempty from ⟨c,hc⟩))
  calc
    F.card * B.card = ∑ _L ∈ B, F.card := by simp [Nat.mul_comm]
    _ ≤ ∑ L ∈ B, 16 * (F.filter (fun d => good d L)).card := by
      apply sum_le_sum
      intro L hL
      unfold F
      rw [card_univ]
      exact countColors U (e L) (fun _ hx => mem_biUnion.mpr ⟨L,hL,hx⟩) (four L hL)
    _ = 16 * ∑ d ∈ F, (C d).card := by
      rw [← mul_sum]
      congr 1
      have boole {ι : Type} (s : Finset ι) (p : ι → Prop) [DecidablePred p] : (s.filter p).card = ∑ x ∈ s, if p x then 1 else 0 := by simp
      simp only [C, boole]
      rw [sum_comm]
    _ ≤ 16 * ∑ _d ∈ F, (C c).card := Nat.mul_le_mul_left _ (sum_le_sum best)
    _ = F.card * (16 * (C c).card) := by simp; ring

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R42_H2_R1.H1 := by
  intro B e four
  exact coloring B e four
