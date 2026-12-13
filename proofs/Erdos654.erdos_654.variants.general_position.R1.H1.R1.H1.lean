import OMAReductions.R_Erdos654_erdos_654_variants_general_position_R1_H1_R1

open Finset EuclideanGeometry AffineSubspace

theorem OMA.solution : OMA.R_Erdos654_erdos_654_variants_general_position_R1_H1_R1.H1 := by
  classical
  intro A hg q hq
  have hn := (mem_offDiag.mp hq).2.2
  have dim : Module.finrank ℝ (ℝ²) = 2 := by simp
  apply le_of_not_gt
  intro h
  obtain ⟨⟨a,b⟩, hab⟩ := card_pos.mp (lt_trans (by decide : 0 < 2) h)
  obtain ⟨hp, ha, hb⟩ := mem_filter.mp hab
  obtain ⟨am,bm,ab⟩ := mem_offDiag.mp hp
  change a ≠ b at ab
  change dist q.1 a = dist q.1 b at ha
  change dist q.2 a = dist q.2 b at hb
  suffices hs : (A.offDiag.filter fun p =>
      dist q.1 p.1 = dist q.1 p.2 ∧ dist q.2 p.1 = dist q.2 p.2) ⊆
      {(a,b),(b,a)} by
    exact (not_lt_of_ge ((card_le_card hs).trans (by simp [ab]))) h
  rintro ⟨c,d⟩ hcd
  obtain ⟨hp', hc, hd⟩ := mem_filter.mp hcd
  obtain ⟨cm,dm,cd⟩ := mem_offDiag.mp hp'
  change c ≠ d at cd
  change dist q.1 c = dist q.1 d at hc
  change dist q.2 c = dist q.2 d at hd
  simp only [mem_insert, mem_singleton, Prod.mk.injEq]
  have uniq (x : ℝ²) (hx : dist q.1 x = dist q.1 a) (hy : dist q.2 x = dist q.2 a) :
      x = a ∨ x = b := by
    apply eq_of_dist_eq_of_dist_eq_of_finrank_eq_two dim hn ab
      (r₁ := dist q.1 a) (r₂ := dist q.2 a) <;> rw [dist_comm] <;> first | rfl | assumption | exact ha.symm | exact hb.symm
  by_cases e : a = c ∨ a = d ∨ b = c ∨ b = d
  · have u := uniq c (by grind) (by grind)
    have v := uniq d (by grind) (by grind)
    grind
  push Not at e
  obtain ⟨ac,ad,bc,bd⟩ := e
  have hi := affineIndependent_iff_not_collinear_set.mpr (hg.1 am bm cm ab bc ac)
  obtain ⟨s, ⟨_, hs⟩, _⟩ := hi.existsUnique_dist_eq
  have single (x : ℝ²) : insert x (∅ : Set ℝ²) = {x} := by ext y; simp
  simp only [Matrix.range_cons, Matrix.range_empty, Set.singleton_union, single] at hs
  have sa : dist a s.center = s.radius := hs (by simp : a ∈ ({a,b,c} : Set ℝ²))
  have sb : dist b s.center = s.radius := hs (by simp : b ∈ ({a,b,c} : Set ℝ²))
  have sc : dist c s.center = s.radius := hs (by simp : c ∈ ({a,b,c} : Set ℝ²))
  have col : Collinear ℝ ({q.1,q.2,s.center} : Set ℝ²) := by
    by_contra nc
    have ht := (affineIndependent_iff_not_collinear_set.mpr nc).affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
      (by rw [dim]; decide)
    simp only [Matrix.range_cons, Matrix.range_empty, Set.singleton_union, single] at ht
    have hl : affineSpan ℝ ({q.1,q.2,s.center} : Set ℝ²) ≤ perpBisector a b := by
      apply affineSpan_le.mpr
      simp [Set.insert_subset_iff, mem_perpBisector_iff_dist_eq, ha, hb,
        dist_comm s.center, sa, sb]
    rw [ht] at hl
    exact ab (perpBisector_eq_top.mp (top_unique hl))
  have hline := col.mem_affineSpan_of_mem_of_ne (by simp) (by simp)
    (show s.center ∈ ({q.1,q.2,s.center} : Set ℝ²) by simp) hn
  have sd : dist c s.center = dist d s.center :=
    mem_perpBisector_iff_dist_eq'.mp (affineSpan_pair_le_of_mem_of_mem
      (mem_perpBisector_iff_dist_eq.mpr hc) (mem_perpBisector_iff_dist_eq.mpr hd) hline)
  exfalso
  refine hg.2 {a,b,c,d} ?_ (Set.ncard_eq_four.mpr ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,rfl⟩)
    ⟨s.center,s.radius,?_⟩
  · simp [Set.insert_subset_iff, am, bm, cm, dm]
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact sa
    · exact sb
    · exact sc
    · exact sd.symm.trans sc
