import OMAReductions.R_arxiv_2210_02711_R1_H2_R1


private def transportModel {X₁ X₂ Y : Type} {H₁ : SimpleGraph X₁} {H₂ : SimpleGraph X₂}
    {G : SimpleGraph Y} (f : X₂ ≃ X₁) (hf : ∀ a b, H₂.Adj a b → H₁.Adj (f a) (f b))
    (M : OMA.S_arxiv_2210_02711.MinorModel H₁ G) :
    OMA.S_arxiv_2210_02711.MinorModel H₂ G where
  branch x := M.branch (f x)
  connected x := M.connected (f x)
  disjoint _ _ hne := M.disjoint (f.injective.ne hne)
  adjacent hadj := M.adjacent (hf _ _ hadj)

theorem OMA.solution : OMA.R_arxiv_2210_02711_R1_H2_R1.H1 := by
  intro X H hinf hconn hloc
  have : Countable X := OMA.R_arxiv_2210_02711_R1.countable_of_connected_locallyFinite hconn hloc
  obtain ⟨f_inj, hf_inj⟩ := Countable.exists_injective_nat X
  obtain ⟨g_bij, hg_bij⟩ := Function.Embedding.schroeder_bernstein hf_inj (Infinite.natEmbedding X).injective
  let e : X ≃ ℕ := Equiv.ofBijective g_bij hg_bij
  refine ⟨e, ?_, ?_, ?_⟩
  · let iso : H ≃g H.comap e.symm :=
      { toEquiv := e
        map_rel_iff' := by
          intro a b
          simp [SimpleGraph.comap_adj] }
    exact iso.connected_iff.mp hconn
  · intro m
    have hsub : (H.comap e.symm).neighborSet m ⊆ e '' H.neighborSet (e.symm m) := by
      intro k hk
      exact ⟨e.symm k, hk, e.apply_symm_apply k⟩
    exact ((hloc (e.symm m)).image e).subset hsub
  · intro Y I G
    constructor
    · rintro ⟨model, hdisj⟩
      refine ⟨fun i => transportModel e.symm (fun _ _ h => h) (model i), ?_⟩
      intro i j hij
      have hunion : ∀ k, (⋃ m : ℕ, (model k).branch (e.symm m)) = ⋃ x : X, (model k).branch x := by
        intro k
        ext y
        simp only [Set.mem_iUnion]
        exact ⟨fun ⟨m, hm⟩ => ⟨e.symm m, hm⟩, fun ⟨x, hx⟩ => ⟨e x, by simpa using hx⟩⟩
      simpa [transportModel, hunion] using hdisj hij
    · rintro ⟨model, hdisj⟩
      refine ⟨fun i => transportModel e (fun a b h => by simpa [SimpleGraph.comap_adj] using h) (model i), ?_⟩
      intro i j hij
      have hunion : ∀ k, (⋃ x : X, (model k).branch (e x)) = ⋃ m : ℕ, (model k).branch m := by
        intro k
        ext y
        simp only [Set.mem_iUnion]
        exact ⟨fun ⟨x, hx⟩ => ⟨e x, hx⟩, fun ⟨m, hm⟩ => ⟨e.symm m, by simpa using hm⟩⟩
      simpa [transportModel, hunion] using hdisj hij
