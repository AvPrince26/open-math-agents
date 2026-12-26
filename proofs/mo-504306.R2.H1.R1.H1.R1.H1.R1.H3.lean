import OMAReductions.R_mo_504306_R2_H1_R1_H1_R1_H1_R1

-- Credit: @damred
-- Distinct sample residues use disjoint parts of the multiset of roots.

theorem OMA.solution : OMA.R_mo_504306_R2_H1_R1_H1_R1_H1_R1.H3 := by
  classical
  intro z P p hp hz
  let f := P.toPoly.map (Int.castRingHom (ZMod p))
  let s := f.roots
  let g : Fin 49 → ZMod p := fun i => z i
  have hd : P.toPoly.natDegree ≤ 3 :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ h => Cubic.coeff_eq_zero h
  calc
    ∑ i, s.count (g i) = ∑ x ∈ Finset.univ.image g, s.count x :=
      (Finset.sum_image (f := fun x => s.count x) hz.injOn).symm
    _ ≤ ∑ x : ZMod p, s.count x :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = ∑ x ∈ s.toFinset, s.count x := by
      symm
      exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx =>
        Multiset.count_eq_zero_of_notMem (fun h => hx (Multiset.mem_toFinset.mpr h))
    _ = s.card := Multiset.toFinset_sum_count_eq s
    _ ≤ f.natDegree := Polynomial.card_roots' f
    _ ≤ P.toPoly.natDegree := Polynomial.natDegree_map_le
    _ ≤ 3 := hd
