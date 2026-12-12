import OMAReductions.R_Erdos101_erdos_101_R43_H2_R1

open Finset

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R43_H2_R1.H1 := by
  classical
  intro V E inst B a b c d four
  let vertices (e : E) : Finset V := {a e, b e, c e, d e}
  let S := B.biUnion vertices
  have sub (e : E) (he : e ∈ B) : vertices e ⊆ S :=
    fun _ hx => mem_biUnion.mpr ⟨e, he, hx⟩
  let prescribed (e : E) (x : V) : Fin 4 :=
    if x = a e then 0 else if x = b e then 1 else if x = c e then 2 else 3
  let Ω := S.pi (fun _ => (univ : Finset (Fin 4)))
  let good (e : E) := S.pi (fun x =>
    if x ∉ vertices e then (univ : Finset (Fin 4)) else {prescribed e x})
  have inside (e : E) : good e ⊆ Ω :=
    fun _ _ => mem_pi.mpr fun _ _ => mem_univ _
  -- Each of the four prescribed vertices removes a factor of four.
  have count (e : E) (he : e ∈ B) : 256 * (good e).card = Ω.card := by
    have hcard : (vertices e).card = 4 := four e he
    have hexp := card_sdiff_add_card_eq_card (sub e he)
    rw [hcard] at hexp
    simp only [good, Ω, card_pi, apply_ite Finset.card, card_univ, Fintype.card_fin,
      card_singleton]
    rw [← prod_filter, filter_notMem_eq_sdiff, prod_const, prod_const, ← hexp, pow_add,
      mul_comm]
    norm_num
  -- Sum the incidences between colourings and edges in both orders.
  have avg : (∑ _g ∈ Ω, B.card) ≤
      ∑ g ∈ Ω, 256 * (B.filter fun e => g ∈ good e).card := by
    rw [sum_const, smul_eq_mul, mul_comm, ← smul_eq_mul, ← sum_const (s := B),
      ← mul_sum]
    simp_rw [card_filter]
    rw [sum_comm, mul_sum]
    apply sum_le_sum
    intro e he
    rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (inside e), count e he]
  have ne : Ω.Nonempty := ⟨fun _ _ => 0, mem_pi.mpr fun _ _ => mem_univ _⟩
  obtain ⟨g, _, hg⟩ := exists_le_of_sum_le ne avg
  let f (x : V) : Fin 4 := if hx : x ∈ S then g x hx else 0
  refine ⟨f, B.filter (fun e => g ∈ good e), filter_subset _ _, hg, ?_⟩
  intro e he
  obtain ⟨heB, hgood⟩ := mem_filter.mp he
  have agree (x : V) (hx : x ∈ vertices e) : f x = prescribed e x := by
    have hs := sub e heB hx
    have h := mem_pi.mp hgood x hs
    rw [if_neg (not_not.mpr hx)] at h
    exact (dif_pos hs).trans (mem_singleton.mp h)
  rw [agree (a e) (by simp [vertices]), agree (b e) (by simp [vertices]),
    agree (c e) (by simp [vertices]), agree (d e) (by simp [vertices])]
  have h := four e heB
  simp only [card_insert_eq_ite, card_singleton, mem_insert, mem_singleton] at h
  unfold prescribed
  grind
