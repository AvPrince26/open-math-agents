import OMAStatements.S_arxiv_2005_00874

open AlgebraicGeometry CategoryTheory TopologicalSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_00874.main := by
  intro X Y _ _ _ _ f U V hU hV hne e he
  have hfChart (i : Bool) (x : (U i).toScheme) :
      f x.1 = (V i).ι ((e i).hom x) := by
    exact congrArg (fun g : (U i).toScheme ⟶ Y => g x) (he i)
  have hChartImm (i : Bool) : IsOpenImmersion ((U i).ι ≫ f) := by
    rw [he i]
    infer_instance
  have hfInj : Function.Injective f := by
    intro a b hab
    obtain ⟨i, ha⟩ := hU.exists_mem a
    obtain ⟨j, hb⟩ := hU.exists_mem b
    let P := U i ⊓ U j
    let Q := V i ⊓ V j
    let z : Q.toScheme := ⟨f a, by
      change f a ∈ V i ∧ f a ∈ V j
      constructor
      · rw [hfChart i ⟨a, ha⟩]
        exact ((e i).hom ⟨a, ha⟩).2
      · rw [hab, hfChart j ⟨b, hb⟩]
        exact ((e j).hom ⟨b, hb⟩).2⟩
    have hMaps (k : Bool) (h : P ≤ U k) : P ≤ f ⁻¹ᵁ V k := by
      intro x hx
      change f x ∈ V k
      rw [hfChart k ⟨x, h hx⟩]
      exact ((e k).hom ⟨x, h hx⟩).2
    let d := f.resLE Q P (le_inf (hMaps i inf_le_left) (hMaps j inf_le_right))
    have hd : d ≫ Q.ι = P.ι ≫ f := f.resLE_comp_ι _
    have hdi : IsOpenImmersion (d ≫ Q.ι) := by
      rw [hd, ← X.homOfLE_ι (show P ≤ U i from inf_le_left), Category.assoc]
      infer_instance
    have hdImm : IsOpenImmersion d := IsOpenImmersion.of_comp d Q.ι
    -- The source overlap is nonempty, so its open image is dense in the target overlap.
    obtain ⟨x, hx⟩ := nonempty_preirreducible_inter (U i).isOpen (U j).isOpen (hne i) (hne j)
    have : Nonempty P.toScheme := ⟨⟨x, hx⟩⟩
    have : PreirreducibleSpace Q.toScheme := Q.ι.isOpenEmbedding.preirreducibleSpace
    have : IsDominant d := ⟨d.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace d⟩
    let g (k : Bool) (h : Q ≤ V k) : Q.toScheme ⟶ X :=
      Y.homOfLE h ≫ (e k).inv ≫ (U k).ι
    have hInv (k : Bool) (hp : P ≤ U k) (hq : Q ≤ V k) :
        d ≫ g k hq = P.ι := by
      have hComp : d ≫ Y.homOfLE hq = X.homOfLE hp ≫ (e k).hom := by
        apply (cancel_mono (V k).ι).mp
        simp only [Category.assoc, Scheme.homOfLE_ι, hd, ← he k, Scheme.homOfLE_ι_assoc]
      change d ≫ Y.homOfLE hq ≫ (e k).inv ≫ (U k).ι = P.ι
      rw [← Category.assoc, hComp, Category.assoc, Iso.hom_inv_id_assoc, Scheme.homOfLE_ι]
    -- The chart inverses agree everywhere because they agree on the dense image.
    have hAgree : g i inf_le_left = g j inf_le_right :=
      ext_of_isDominant d ((hInv i inf_le_left inf_le_left).trans
        (hInv j inf_le_right inf_le_right).symm)
    have hValue (k : Bool) (hq : Q ≤ V k) (t : X) (ht : t ∈ U k)
        (htz : f t = z.1) : g k hq z = t := by
      have hpt : Y.homOfLE hq z = (e k).hom ⟨t, ht⟩ := by
        apply (V k).ι.isOpenEmbedding.injective
        rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι, ← hfChart k ⟨t, ht⟩]
        exact htz.symm
      change (U k).ι ((e k).inv (Y.homOfLE hq z)) = t
      rw [hpt]
      exact congrArg (fun s : (U k).toScheme => (U k).ι s) (Scheme.hom_inv_apply (e k) ⟨t, ht⟩)
    exact (hValue i inf_le_left a ha rfl).symm.trans
      ((congrArg (fun m : Q.toScheme ⟶ X => m z) hAgree).trans
        (hValue j inf_le_right b hb hab.symm))
  refine (isIso_iff_isOpenImmersion_and_surjective f).mpr
    ⟨IsOpenImmersion.of_openCover_source f (X.openCoverOfIsOpenCover U hU) hfInj hChartImm, ⟨?_⟩⟩
  intro y
  obtain ⟨i, hy⟩ := hV.exists_mem y
  refine ⟨(U i).ι ((e i).inv ⟨y, hy⟩), ?_⟩
  exact (hfChart i ((e i).inv ⟨y, hy⟩)).trans
    (congrArg (fun t : (V i).toScheme => (V i).ι t) (Scheme.inv_hom_apply (e i) ⟨y, hy⟩))
