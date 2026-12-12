import OMAReductions.R_Erdos101_erdos_101_R25_H2_R1

open Finset SimpleGraph
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R25_H2_R1.H1 := by
  intro d hd
  let c := triangleRemovalBound d * d^3 / 2
  have hb := triangleRemovalBound_pos hd
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / c)
  refine ⟨c,hc,N,?_⟩
  intro V I U F E n hn hu hdens he uniq
  have hn' : 1 / c < (n : ℝ) := hN.trans_le (by exact_mod_cast hn)
  have np : (0 : ℝ) < n := lt_trans (by positivity) hn'
  have un : (U.card : ℝ) ≤ n := by exact_mod_cast hu
  have pairs : ∀ i : ↥F, ∃ p : ↥U × ↥U,
      p.1.val ∈ E i ∧ p.2.val ∈ E i ∧ p.1.val ≠ p.2.val := by
    intro i
    obtain ⟨hs,ht⟩ := he i i.property
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1 < (E i).card by omega)
    exact ⟨(⟨x,hs hx⟩,⟨y,hs hy⟩),hx,hy,hxy⟩
  choose p hp using pairs
  have inj : Function.Injective p := by
    intro i j hij
    have h := hp i
    rw [hij] at h
    exact Subtype.ext (uniq i i.property j j.property _ h.1 _ h.2.1 h.2.2
      (hp j).1 (hp j).2.1)
  have bound : (F.card : ℝ) ≤ (U.card : ℝ)^2 := by
    have h := Fintype.card_le_of_injective p inj
    simp only [Fintype.card_prod, Fintype.card_coe] at h
    rw [sq]
    exact_mod_cast h
  have lower : d * n ≤ (U.card : ℝ) := by
    apply le_of_mul_le_mul_right _ np
    rw [mul_assoc, ← sq]
    exact hdens.trans (bound.trans (by rw [sq]; gcongr))
  let G : SimpleGraph ↥U := {
    Adj := fun x y => x.val ≠ y.val ∧ ∃ i ∈ F, x.val ∈ E i ∧ y.val ∈ E i
    symm := by
      constructor
      rintro x y ⟨h,i,hi,hx,hy⟩
      exact ⟨h.symm,i,hi,hy,hx⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }
  let B := fun i => univ.filter (fun x : ↥U => x.val ∈ E i)
  let e : ↥U ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have bm : ∀ i ∈ F, (B i).map e = E i := by
    intro i hi
    ext x
    rw [mem_map]
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact (mem_filter.mp hy).2
    · intro hx
      exact ⟨⟨x,(he i hi).1 hx⟩,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
  have bi : Set.InjOn B ↑F := by
    intro i hi j hj hij
    have eq := (bm i hi).symm.trans ((congrArg (Finset.map e) hij).trans (bm j hj))
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp
      (show 1 < (E i).card by rw [(he i hi).2]; decide)
    exact uniq i hi j hj x hx y hy hxy (eq ▸ hx) (eq ▸ hy)
  have far : G.FarFromTriangleFree d := by
    apply farFromTriangleFree_of_disjoint_triangles (F.image B)
    · intro s hs
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
      refine mem_cliqueFinset_iff.mpr ⟨?_,by rw [← card_map (f := e), bm i hi, (he i hi).2]⟩
      intro x hx y hy hxy
      exact ⟨fun h => hxy (Subtype.ext h),i,hi,(mem_filter.mp hx).2,(mem_filter.mp hy).2⟩
    · intro s hs t ht hst
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
      obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
      intro x hx y hy
      apply Subtype.ext
      by_contra h
      exact hst (congrArg B (uniq i hi j hj x.val (mem_filter.mp hx.1).2
        y.val (mem_filter.mp hy.1).2 h (mem_filter.mp hx.2).2 (mem_filter.mp hy.2).2))
    · rw [card_image_of_injOn bi, Fintype.card_coe, Nat.cast_pow]
      exact le_trans (by gcongr) hdens
  have many := far.le_card_cliqueFinset
  rw [Fintype.card_coe] at many
  let good := ((U ×ˢ (U ×ˢ U)).filter fun t =>
        t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 ∧
        ∃ i ∈ F, ∃ j ∈ F, ∃ k ∈ F, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧
          t.1 ∈ E i ∧ t.2.1 ∈ E i ∧ t.2.1 ∈ E j ∧ t.2.2 ∈ E j ∧ t.2.2 ∈ E k ∧ t.1 ∈ E k)
  change c * (n : ℝ)^3 ≤ (good.card : ℝ)
  let T := fun t : V × V × V => ({t.1,t.2.1,t.2.2} : Finset V)
  have cover : (G.cliqueFinset 3).image (Finset.map e) ⊆ F.image E ∪ good.image T := by
    intro s hs
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hs
    obtain ⟨x,y,z,⟨xy,i,hi,xi,yi⟩,⟨xz,k,hk,xk,zk⟩,⟨yz,j,hj,yj,zj⟩,rfl⟩ :=
      is3Clique_iff.mp (mem_cliqueFinset_iff.mp ha)
    have eq : ({x,y,z} : Finset ↥U).map e = {x.val,y.val,z.val} := by simp [e]
    rw [eq, mem_union]
    by_cases h : i = j ∨ j = k ∨ k = i
    · left
      have same : ∃ l ∈ F, x.val ∈ E l ∧ y.val ∈ E l ∧ z.val ∈ E l := by
        rcases h with rfl | rfl | rfl
        · exact ⟨_,hi,xi,yi,zj⟩
        · exact ⟨_,hj,xk,yj,zj⟩
        · exact ⟨_,hk,xi,yi,zk⟩
      obtain ⟨l,hl,hx,hy,hz⟩ := same
      refine mem_image.mpr ⟨l,hl,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
      · intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> assumption
      · rw [(he l hl).2]
        exact le_of_eq (card_eq_three.mpr ⟨_,_,_,xy,xz,yz,rfl⟩).symm
    · right
      push Not at h
      refine mem_image.mpr ⟨(x.val,y.val,z.val),?_,rfl⟩
      exact mem_filter.mpr ⟨mem_product.mpr ⟨x.property,mem_product.mpr ⟨y.property,z.property⟩⟩,
        xy,yz,xz.symm,i,hi,j,hj,k,hk,h.1,h.2.1,h.2.2,xi,yi,yj,zj,zk,xk⟩
  have upper := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))
  rw [card_image_of_injective _ (Finset.map_injective e)] at upper
  have total : 2 * c * (n : ℝ)^3 ≤ (F.card : ℝ) + good.card := by
    calc
      _ = triangleRemovalBound d * (d * n)^3 := by unfold c; ring
      _ ≤ triangleRemovalBound d * (U.card : ℝ)^3 := by gcongr
      _ ≤ _ := many.trans (by exact_mod_cast upper)
  have small : (F.card : ℝ) ≤ c * (n : ℝ)^3 := by
    calc
      _ ≤ (n : ℝ)^2 := bound.trans (by gcongr)
      _ ≤ n * c * (n : ℝ)^2 := le_mul_of_one_le_left (by positivity) ((div_lt_iff₀ hc).mp hn').le
      _ = _ := by ring
  linarith
