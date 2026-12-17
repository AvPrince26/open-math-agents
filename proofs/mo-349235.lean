import OMAStatements.S_mo_349235

-- Problem: Limit of quotient stacks
-- Upstream: formal-conjectures statements/mo-349235.lean:0 (declaration OMA.S_mo_349235.main)

open OMA.S_mo_349235

section
variable {C : Cat} {G : GroupPresheaf C} {T : C.Obj}
  {IT : ∀ P : C.Obj, GAction C G P → C.Hom P T → Prop}

def omaTid (A : GTorsor IT) : TorsorIso A A where
  hom := C.id A.P
  inv := ⟨C.id A.P, C.id_comp _, C.id_comp _⟩
  over := C.id_comp _
  equiv := by
    intro U g x
    rw [C.comp_id, C.comp_id]

def omaTinv {A B : GTorsor IT} (f : TorsorIso A B) : TorsorIso B A where
  hom := f.inv.inv
  inv := ⟨f.hom, f.inv.inv_hom, f.inv.hom_inv⟩
  over := by rw [← f.over, ← C.assoc, f.inv.inv_hom, C.id_comp]
  equiv := by
    intro U g x
    have h := f.equiv g (C.comp x f.inv.inv)
    rw [C.assoc, f.inv.inv_hom, C.comp_id] at h
    rw [← h, C.assoc, f.inv.hom_inv, C.comp_id]

def omaTcomp {A B E : GTorsor IT} (f : TorsorIso A B) (g : TorsorIso B E) : TorsorIso A E where
  hom := C.comp f.hom g.hom
  inv := ⟨C.comp g.inv.inv f.inv.inv, by
    rw [C.assoc, ← C.assoc g.hom, g.inv.hom_inv, C.id_comp, f.inv.hom_inv], by
    rw [C.assoc, ← C.assoc f.inv.inv, f.inv.inv_hom, C.id_comp, g.inv.inv_hom]⟩
  over := by rw [C.assoc, g.over, f.over]
  equiv := by
    intro U a x
    rw [← C.assoc, f.equiv, g.equiv, C.assoc]

lemma omaCancel {X Y Z : C.Obj} {f : C.Hom X Y} (iv : Inv f) {g h : C.Hom Y Z}
    (e : C.comp f g = C.comp f h) : g = h := by
  have e' := congrArg (C.comp iv.inv) e
  rw [← C.assoc, ← C.assoc, iv.inv_hom, C.id_comp, C.id_comp] at e'
  exact e'

lemma omaBid {i : boolCat.Obj} (u : boolCat.Hom i i) : u = boolCat.id i := by
  change PLift (i = i) at u
  cases u
  rfl

def omaBool {D : GDiagram boolCat C G} (A₀ : QuotObj IT (D.act false)) (A₁ : QuotObj IT (D.act true)) :
    TwoLimObj IT D := by
  let obj (i : boolCat.Obj) : QuotObj IT (D.act i) := match i with
    | false => A₀
    | true => A₁
  let tr {i j : boolCat.Obj} (u : boolCat.Hom i j) : TorsorIso (obj i).torsor (obj j).torsor :=
    (u.down : i = j) ▸ omaTid (obj i).torsor
  refine ⟨obj, @tr, ?_, fun _ => rfl, ?_⟩
  · intro i j u
    have h : i = j := u.down
    subst j
    rw [omaBid u]
    change C.comp (C.id (obj i).torsor.P) (obj i).map = C.comp (obj i).map (D.map (boolCat.id i))
    rw [C.id_comp, D.map_id, C.comp_id]
  · intro i j k u v
    have h : i = j := u.down
    have h' : j = k := v.down
    subst j
    subst k
    rw [omaBid (boolCat.comp u v), omaBid u, omaBid v]
    exact (C.id_comp (C.id (obj i).torsor.P)).symm
end

lemma omaSpans {I : Cat} (hc : IsCofiltered I) {b i k l : I.Obj}
    (s : I.Hom k b) (t : I.Hom k i) (s' : I.Hom l b) (t' : I.Hom l i) :
    ∃ (r : I.Obj) (p : I.Hom r k) (q : I.Hom r l), I.comp p s = I.comp q s' ∧ I.comp p t = I.comp q t' := by
  obtain ⟨m, ⟨p⟩, ⟨q⟩⟩ := hc.span k l
  obtain ⟨n, w, hw⟩ := hc.equalize (I.comp p s) (I.comp q s')
  obtain ⟨r, v, hv⟩ := hc.equalize (I.comp w (I.comp p t)) (I.comp w (I.comp q t'))
  refine ⟨r, I.comp v (I.comp w p), I.comp v (I.comp w q), ?_, ?_⟩
  · simpa only [I.assoc] using congrArg (I.comp v) hw
  · simpa only [I.assoc] using hv

section
variable {I C : Cat} {G : GroupPresheaf C} {D : GDiagram I C G} {T : C.Obj}
  {IT : ∀ P : C.Obj, GAction C G P → C.Hom P T → Prop}

lemma omaActComm (L : LimitCone D) {U : C.Obj} (g : G.val U) (x : C.Hom U L.pt) {i j : I.Obj} (u : I.Hom i j) :
    C.comp ((D.act i).act g (C.comp x (L.proj i))) (D.map u) = (D.act j).act g (C.comp x (L.proj j)) := by
  rw [D.map_equiv u, C.assoc, L.comm u]

def omaActVal (L : LimitCone D) {U : C.Obj} (g : G.val U) (x : C.Hom U L.pt) : C.Hom U L.pt :=
  L.lift (fun i => (D.act i).act g (C.comp x (L.proj i))) (omaActComm L g x)

lemma omaActProj (L : LimitCone D) {U : C.Obj} (g : G.val U) (x : C.Hom U L.pt) (i : I.Obj) :
    C.comp (omaActVal L g x) (L.proj i) = (D.act i).act g (C.comp x (L.proj i)) :=
  L.lift_proj _ (omaActComm L g x) i

def omaAct (L : LimitCone D) : GAction C G L.pt where
  act := omaActVal L
  act_one := by
    intro U x
    apply L.lift_unique
    intro i
    rw [omaActProj, (D.act i).act_one]
  act_mul := by
    intro U g h x
    apply L.lift_unique
    intro i
    simp only [omaActProj, (D.act i).act_mul]
  act_nat := by
    intro V U u g x
    apply L.lift_unique
    intro i
    rw [C.assoc, omaActProj, omaActProj, (D.act i).act_nat, C.assoc]

lemma omaProj (L : LimitCone D) (i : I.Obj) : IsEquivariant (omaAct L) (D.act i) (L.proj i) := by
  intro U g x
  exact omaActProj L g x i

theorem omaFull (L : LimitCone D) (a : GAction C G L.pt) (ha : ∀ i, IsEquivariant a (D.act i) (L.proj i))
    (hc : IsCofiltered I) (b : I.Obj) (A B : QuotObj IT a)
    (β : TwoLimHom (phiObj L a ha A) (phiObj L a ha B)) :
    ∃ α : QuotHom A B, ∀ i, ((phiHom L a ha α).comp i).iso.hom = (β.comp i).iso.hom := by
  let f (i : I.Obj) : C.Hom A.torsor.P B.torsor.P := (β.comp i).iso.hom
  have step {i j : I.Obj} (u : I.Hom i j) : f i = f j := by
    have h : C.comp (f i) (C.id B.torsor.P) = C.comp (C.id A.torsor.P) (f j) := β.compat u
    rw [C.comp_id, C.id_comp] at h
    exact h
  have eqi (i : I.Obj) : f b = f i := by
    obtain ⟨k, ⟨u⟩, ⟨v⟩⟩ := hc.span b i
    exact (step u).symm.trans (step v)
  refine ⟨⟨(β.comp b).iso, ?_⟩, eqi⟩
  apply L.lift_unique
  intro i
  change C.comp (C.comp (f b) B.map) (L.proj i) = C.comp A.map (L.proj i)
  rw [C.assoc, eqi i]
  exact (β.comp i).comm

lemma omaTransport (hc : IsCofiltered I) (Y : TwoLimObj IT D) (b i : I.Obj) :
    ∃ e : TorsorIso (Y.obj b).torsor (Y.obj i).torsor,
      ∀ {k : I.Obj} (s : I.Hom k b) (t : I.Hom k i), C.comp (Y.trans s).hom e.hom = (Y.trans t).hom := by
  obtain ⟨l, ⟨s'⟩, ⟨t'⟩⟩ := hc.span b i
  let e := omaTcomp (omaTinv (Y.trans s')) (Y.trans t')
  have he : C.comp (Y.trans s').hom e.hom = (Y.trans t').hom := by
    change C.comp (Y.trans s').hom (C.comp (Y.trans s').inv.inv (Y.trans t').hom) = _
    rw [← C.assoc, (Y.trans s').inv.hom_inv, C.id_comp]
  refine ⟨e, ?_⟩
  intro k s t
  obtain ⟨r, p, q, hs, ht⟩ := omaSpans hc s t s' t'
  apply omaCancel (Y.trans p).inv
  calc
    C.comp (Y.trans p).hom (C.comp (Y.trans s).hom e.hom) =
        C.comp (Y.trans (I.comp p s)).hom e.hom := by rw [Y.trans_comp, C.assoc]
    _ = C.comp (Y.trans q).hom (C.comp (Y.trans s').hom e.hom) := by rw [hs, Y.trans_comp, C.assoc]
    _ = (Y.trans (I.comp q t')).hom := by rw [he, Y.trans_comp]
    _ = C.comp (Y.trans p).hom (Y.trans t).hom := by rw [← ht, Y.trans_comp]

lemma omaEssential (L : LimitCone D) (a : GAction C G L.pt) (ha : ∀ i, IsEquivariant a (D.act i) (L.proj i))
    (hc : IsCofiltered I) (b : I.Obj) (Y : TwoLimObj IT D) :
    ∃ A : QuotObj IT a, Nonempty (TwoLimHom (phiObj L a ha A) Y) := by
  let e (i : I.Obj) := Classical.choose (omaTransport hc Y b i)
  have he (i : I.Obj) {k : I.Obj} (s : I.Hom k b) (t : I.Hom k i) :
      C.comp (Y.trans s).hom (e i).hom = (Y.trans t).hom :=
    Classical.choose_spec (omaTransport hc Y b i) s t
  have compat {i j : I.Obj} (u : I.Hom i j) : C.comp (e i).hom (Y.trans u).hom = (e j).hom := by
    obtain ⟨k, ⟨s⟩, ⟨t⟩⟩ := hc.span b i
    apply omaCancel (Y.trans s).inv
    rw [← C.assoc, he i s t, ← Y.trans_comp, he j s (I.comp t u)]
  let c (i : I.Obj) := C.comp (e i).hom (Y.obj i).map
  have cc {i j : I.Obj} (u : I.Hom i j) : C.comp (c i) (D.map u) = c j := by
    dsimp only [c]
    rw [C.assoc, ← Y.trans_map u, ← C.assoc, compat u]
  let f := L.lift c cc
  have hf (i : I.Obj) : C.comp f (L.proj i) = c i := L.lift_proj c cc i
  have fe : IsEquivariant (Y.obj b).torsor.act a f := by
    intro U g x
    apply L.lift_unique
    intro i
    rw [C.assoc, hf, ha i, C.assoc, hf]
    dsimp only [c]
    rw [← C.assoc, (e i).equiv, (Y.obj i).map_equiv, C.assoc]
  let A : QuotObj IT a := ⟨(Y.obj b).torsor, f, fe⟩
  refine ⟨A, ⟨⟨fun i => ⟨e i, (hf i).symm⟩, ?_⟩⟩⟩
  intro i j u
  change C.comp (e i).hom (Y.trans u).hom = C.comp (C.id (Y.obj b).torsor.P) (e j).hom
  rw [compat u, C.id_comp]
end

theorem OMA.solution : type_of% @OMA.S_mo_349235.main := by
  constructor
  · intro I C G D L hc
    refine ⟨omaAct L, omaProj L, ?_, ?_⟩
    · intro a ha U g x
      apply L.lift_unique
      intro i
      rw [omaProj L i, ha i]
    · obtain ⟨b⟩ := hc.nonempty
      intro T IT
      refine ⟨?_, omaFull L _ _ hc b, omaEssential L _ _ hc b⟩
      intro A B α β h
      exact h b
  · intro C G D L act hp T IT A₀ A₁ hn
    refine ⟨omaBool A₀ A₁, ?_⟩
    intro A ⟨f⟩
    have f₀ : TorsorIso A.torsor A₀.torsor := (f.comp false).iso
    have f₁ : TorsorIso A.torsor A₁.torsor := (f.comp true).iso
    exact hn ⟨omaTcomp (omaTinv f₀) f₁⟩