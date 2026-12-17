import OMAStatements.S_mo_390379

open CategoryTheory OMA.S_mo_390379

universe u₁ u₂ v₁ v₂

section
variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {𝒳 : Type u₂} [Category.{v₂} 𝒳]
variable (p : 𝒳 ⥤ 𝒮) (S : 𝒮) (s : p.Fiber S)

lemma oma_stackLift {f : S ⟶ S} {k : s.1 ⟶ s.1} (h : p.IsHomLift f k) :
    p.map k ≫ eqToHom s.2 = eqToHom s.2 ≫ f := by
  let := h
  exact (IsHomLift.commSq p f k).w

lemma oma_stackBaseUnique {f f' : S ⟶ S} {k : s.1 ⟶ s.1}
    (h : p.IsHomLift f k) (h' : p.IsHomLift f' k) : f = f' := by
  apply (cancel_epi (eqToHom s.2)).mp
  exact (oma_stackLift p S s h).symm.trans (oma_stackLift p S s h')

def oma_makeStack (g : Aut s.1) : StackAut p S s := by
  let e := eqToIso s.2
  refine ⟨⟨(e.symm.trans (p.mapIso g)).trans e, g⟩, ?_⟩
  apply IsHomLift.of_fac p _ _ s.2 s.2
  simp [e, Functor.mapIso]

def oma_stackEquiv : StackAut p S s ≃* Aut s.1 where
  toFun g := g.1.2
  invFun := oma_makeStack p S s
  left_inv g := by
    apply Subtype.ext
    apply Prod.ext
    · apply Iso.ext
      exact oma_stackBaseUnique p S s (oma_makeStack p S s g.1.2).2 g.2
    · rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

def oma_proj : StackAut p S s →* Aut S where
  toFun g := g.1.1
  map_one' := rfl
  map_mul' _ _ := rfl

def oma_incl : VerticalAut p S s →* StackAut p S s where
  toFun e := ⟨⟨1, Functor.Fiber.fiberInclusion.mapIso e⟩, e.hom.2⟩
  map_one' := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Iso.ext
      rfl
  map_mul' _ _ := by
    apply Subtype.ext
    apply Prod.ext
    · apply Iso.ext
      change 𝟙 S = 𝟙 S ≫ 𝟙 S
      simp
    · apply Iso.ext
      rfl

def oma_makeVertical (e : Aut s.1) (h : p.IsHomLift (𝟙 S) e.hom) : VerticalAut p S s := by
  have hl : p.IsHomLift (Iso.refl S).hom e.hom := h
  have hi : p.IsHomLift (𝟙 S) e.inv := IsHomLift.inv_lift_inv p (Iso.refl S) e
  exact ⟨⟨e.hom, h⟩, ⟨e.inv, hi⟩, Subtype.ext e.hom_inv_id, Subtype.ext e.inv_hom_id⟩

lemma oma_incl_injective : Function.Injective (oma_incl p S s) := by
  intro e e' h
  apply Iso.ext
  apply Subtype.ext
  exact congrArg (fun g : StackAut p S s => g.1.2.hom) h

lemma oma_kernel (g : StackAut p S s) :
    oma_proj p S s g = 1 ↔ ∃ α, oma_incl p S s α = g := by
  constructor
  · intro hg
    change g.1.1 = 1 at hg
    have h : p.IsHomLift (𝟙 S) g.1.2.hom := by
      change p.IsHomLift (1 : Aut S).hom g.1.2.hom
      rw [← hg]
      exact g.2
    refine ⟨oma_makeVertical p S s g.1.2 h, ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · exact hg.symm
    · apply Iso.ext
      rfl
  · rintro ⟨α, rfl⟩
    rfl

lemma oma_unique (φ : Aut S) (ψ₁ ψ₂ : LiftOver p S s φ)
    (h₁ : IsIso ψ₁.1) (h₂ : IsIso ψ₂.1) :
    ∃! α : VerticalAut p S s, α.hom.1 ≫ ψ₁.1 = ψ₂.1 := by
  let e₁ : Aut s.1 := asIso ψ₁.1
  let e₂ : Aut s.1 := asIso ψ₂.1
  have l₁ : p.IsHomLift φ.hom e₁.hom := ψ₁.2
  have l₂ : p.IsHomLift φ.hom e₂.hom := ψ₂.2
  have li : p.IsHomLift φ.inv e₁.inv := IsHomLift.inv_lift_inv p φ e₁
  let d := e₂.trans e₁.symm
  have hd : p.IsHomLift (𝟙 S) d.hom := by
    change p.IsHomLift (𝟙 S) (e₂.hom ≫ e₁.inv)
    simpa only [φ.hom_inv_id] using IsHomLift.comp p φ.hom φ.inv e₂.hom e₁.inv
  have hdcomp : d.hom ≫ ψ₁.1 = ψ₂.1 := by
    change (e₂.hom ≫ e₁.inv) ≫ e₁.hom = e₂.hom
    rw [Category.assoc, e₁.inv_hom_id, Category.comp_id]
  refine ⟨oma_makeVertical p S s d hd, hdcomp, ?_⟩
  intro α hα
  apply Iso.ext
  apply Subtype.ext
  change α.hom.1 = d.hom
  exact (cancel_mono ψ₁.1).mp (hα.trans hdcomp.symm)

variable {S s} {T : 𝒮} (t : p.Fiber T) (U : 𝒮)

def oma_onPt (g : StackAut p S s) (x : FiberProdPt p s t U) : FiberProdPt p s t U :=
  ⟨x.1, x.2.1 ≫ g.1.2.hom, x.2.2⟩

def oma_ptAction : MulAction (StackAut p S s) (FiberProdPt p s t U) where
  smul := oma_onPt p t U
  one_smul x := by
    obtain ⟨x,a,b⟩ := x
    change (⟨x,a ≫ 𝟙 _,b⟩ : FiberProdPt p s t U) = ⟨x,a,b⟩
    rw [Category.comp_id]
  mul_smul g h x := by
    change (⟨x.1,x.2.1 ≫ (h.1.2.hom ≫ g.1.2.hom),x.2.2⟩ : FiberProdPt p s t U) =
      ⟨x.1,(x.2.1 ≫ h.1.2.hom) ≫ g.1.2.hom,x.2.2⟩
    rw [Category.assoc]

lemma oma_onPt_rel (g : StackAut p S s) (x y : FiberProdPt p s t U)
    (h : (fiberProdSetoid p s t U).r x y) :
    (fiberProdSetoid p s t U).r (oma_onPt p t U g x) (oma_onPt p t U g y) := by
  change fiberProdRel p s t U x y at h
  change fiberProdRel p s t U (oma_onPt p t U g x) (oma_onPt p t U g y)
  obtain ⟨ι, h₁, h₂⟩ := h
  exact ⟨ι, by change ι.hom.1 ≫ (y.2.1 ≫ g.1.2.hom) = x.2.1 ≫ g.1.2.hom; rw [← Category.assoc, h₁], h₂⟩

def oma_quotAction : MulAction (StackAut p S s) (Quotient (fiberProdSetoid p s t U)) where
  smul g := Quotient.map (oma_onPt p t U g) (fun _ _ h => oma_onPt_rel p t U g _ _ h)
  one_smul q := by
    refine Quotient.inductionOn q ?_
    intro x
    exact congrArg (Quotient.mk (fiberProdSetoid p s t U)) ((oma_ptAction p t U).one_smul x)
  mul_smul g h q := by
    refine Quotient.inductionOn q ?_
    intro x
    exact congrArg (Quotient.mk (fiberProdSetoid p s t U)) ((oma_ptAction p t U).mul_smul g h x)

end

theorem OMA.solution : type_of% @OMA.S_mo_390379.main := by
  intro 𝒮 _ 𝒳 _ p hiso S s
  refine ⟨⟨oma_stackEquiv p S s⟩, ?_, ?_, ?_, ?_⟩
  · exact ⟨oma_proj p S s, fun _ => rfl, oma_incl p S s, oma_incl_injective p S s, oma_kernel p S s⟩
  · exact fun φ ψ => hiso φ ψ.1 ψ.2
  · exact fun φ ψ₁ ψ₂ => oma_unique p S s φ ψ₁ ψ₂ (hiso φ ψ₁.1 ψ₁.2) (hiso φ ψ₂.1 ψ₂.2)
  · intro T t U
    refine ⟨oma_ptAction p t U, ?_, oma_quotAction p t U, ?_⟩
    · intro g pt
      refine ⟨rfl, ?_⟩
      rw [Functor.map_comp, Category.assoc, oma_stackLift p S s g.2, Category.assoc]
    · intros
      rfl
