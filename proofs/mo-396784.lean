import OMAStatements.S_mo_396784
import Mathlib

open Set Filter TopologicalSpace Cardinal
open OMA.S_mo_396784
namespace OMA
universe u v
abbrev Null {X : Type u} (F : Filter X) (s : Set X) : Prop := sᶜ ∈ F
abbrev CDense {X : Type u} (F : Filter X) (D : ℕ → Set X) : Prop :=
  ∀ a : Set X, ¬ Null F a → ∃ n, ¬ Null F (D n) ∧ Null F (D n \ a)
abbrev CComplete {X : Type u} (F : Filter X) (k : Cardinal.{u}) : Prop :=
  ∀ {ι : Type u}, Cardinal.mk ι < k → ∀ (s : ι → Set X), (∀ i, Null F (s i)) → Null F (⋃ i, s i)
lemma null_mono {X : Type u} {F : Filter X} {s t : Set X} (h : s ⊆ t) (ht : Null F t) : Null F s :=
  mem_of_superset ht (compl_subset_compl.mpr h)
lemma null_union {X : Type u} {F : Filter X} {s t : Set X} (hs : Null F s) (ht : Null F t) : Null F (s ∪ t) := by
  simpa only [Null, compl_union] using inter_mem hs ht
lemma null_iUnion {X : Type u} {ι : Type v} {F : Filter X} [CountableInterFilter F] [Countable ι]
    {s : ι → Set X} (h : ∀ i, Null F (s i)) : Null F (⋃ i, s i) := by
  simpa only [Null, compl_iUnion] using countable_iInter_mem.mpr h
lemma null_diff_trans {X : Type u} {F : Filter X} {s t r : Set X}
    (h : Null F (s \ t)) (h' : Null F (t \ r)) : Null F (s \ r) := by
  classical
  exact null_mono (by intro x hx; by_cases H : x ∈ t; exact Or.inr ⟨H,hx.2⟩; exact Or.inl ⟨hx.1,H⟩)
    (null_union h h')
lemma null_inf {X : Type u} (F : Filter X) (a s : Set X) : Null (F ⊓ 𝓟 s) a ↔ Null F (a ∩ s) := by
  have h : {x | x ∈ s → x ∈ aᶜ} = (a ∩ s)ᶜ := by
    ext x
    exact ⟨fun H hx => H hx.2 hx.1, fun H hx hx' => H ⟨hx',hx⟩⟩
  rw [Null,mem_inf_principal,h]

lemma meagre_extension (F : Filter CantorSpace) (hm : ∀ G ≤ F, IsNowhereMeagerFilter G → G = F)
    {s : Set CantorSpace} (hs : s ∉ F) : ∃ t ∈ F, ∃ U : Set CantorSpace,
      IsOpen U ∧ U.Nonempty ∧ IsMeagre ((t ∩ s) ∩ U) := by
  classical
  by_contra! h
  have hh : IsNowhereMeagerFilter (F ⊓ 𝓟 s) := by
    intro a ha U ho hn
    have ht := Filter.mem_inf_principal.mp ha
    exact fun H => h _ ht U ho hn (H.mono (by intro x hx; exact ⟨hx.1.1 hx.1.2,hx.2⟩))
  have e := hm (F ⊓ 𝓟 s) inf_le_left hh
  have : s ∈ F ⊓ 𝓟 s := (@inf_le_right (Filter CantorSpace) _ F (𝓟 s)) (mem_principal_self s)
  exact hs (e ▸ this)

lemma meagre_mem (F : Filter CantorSpace) (hF : IsNowhereMeagerFilter F)
    (hm : ∀ G ≤ F, IsNowhereMeagerFilter G → G = F) {s : Set CantorSpace}
    (hs : IsMeagre s) : Null F s := by
  by_contra h
  obtain ⟨t, ht, U, ho, hn, hM⟩ := meagre_extension F hm h
  apply hF t ht U ho hn
  apply (hs.union hM).mono
  intro x hx
  by_cases H : x ∈ s
  · exact Or.inl H
  · exact Or.inr ⟨⟨hx.1,H⟩,hx.2⟩

lemma dense_mod (F : Filter CantorSpace) (hF : IsNowhereMeagerFilter F)
    (hm : ∀ G ≤ F, IsNowhereMeagerFilter G → G = F) : ∃ D, CDense F D := by
  classical
  obtain ⟨D, hb⟩ := TopologicalSpace.exists_seq_basis CantorSpace
  refine ⟨D, fun a ha => ?_⟩
  obtain ⟨t, ht, U, ho, ⟨x,hx⟩, hme⟩ := meagre_extension F hm ha
  obtain ⟨V, ⟨n,rfl⟩, hxv, hvu⟩ := hb.mem_nhds_iff.mp (ho.mem_nhds hx)
  refine ⟨n, ?_, ?_⟩
  · intro hn
    apply hF _ hn _ (hb.isOpen (mem_range_self n)) ⟨x,hxv⟩
    simp [IsMeagre]
  · apply mem_of_superset (inter_mem ht (meagre_mem F hF hm hme))
    intro y hy hy'
    exact hy.2 ⟨⟨hy.1,hy'.2⟩,hvu hy'.1⟩

lemma cantor_singleton (x : CantorSpace) : IsMeagre ({x} : Set CantorSpace) := by
  classical
  apply IsNowhereDense.isMeagre
  rw [isClosed_singleton.isNowhereDense_iff]
  by_contra! H
  obtain ⟨y,hy⟩ := H
  have hyx : y = x := Set.mem_singleton_iff.mp (interior_subset hy)
  subst y
  have hnb := mem_interior_iff_mem_nhds.mp hy
  rw [nhds_pi] at hnb
  obtain ⟨S,hS,V,hV,hsub⟩ := Filter.mem_pi.mp hnb
  obtain ⟨n,hn⟩ := hS.exists_notMem
  let y : CantorSpace := Function.update x n (!(x n))
  have hyn : y ∈ Set.pi S V := by
    intro i hi
    have hi' : i ≠ n := fun e => hn (e ▸ hi)
    simpa [y,Function.update_of_ne hi'] using mem_of_mem_nhds (hV i)
  have he : y = x := Set.mem_singleton_iff.mp (hsub hyn)
  have h := congrFun he n
  cases hz : x n <;> simp [y,hz] at h

lemma null_countable_reduction {X : Type u} (F : Filter X) [CountableInterFilter F]
    {D : ℕ → Set X} (hd : CDense F D) (S : Set (Set X)) :
    ∃ T ⊆ S, T.Countable ∧ ∀ a ∈ S, Null F (a \ ⋃₀ T) := by
  classical
  let K := {n | ∃ a ∈ S, ¬ Null F (a ∩ D n)}
  have hx (n : K) : ∃ a ∈ S, ¬ Null F (a ∩ D n) := n.2
  choose f hf hf' using hx
  refine ⟨range f, range_subset_iff.mpr hf, countable_range f, ?_⟩
  intro a ha
  by_contra ha'
  obtain ⟨n, hn, hn'⟩ := hd _ ha'
  have hna : n ∈ K := ⟨a,ha,fun H => hn (null_mono (by
    intro x hx; by_cases h : x ∈ a; exact Or.inl ⟨h,hx⟩; exact Or.inr ⟨hx,fun hh => h hh.1⟩) (null_union H hn'))⟩
  apply hf' ⟨n,hna⟩
  exact null_mono (by
    intro x hx
    refine ⟨hx.2, fun H => ?_⟩
    exact H.2 (mem_sUnion_of_mem hx.1 (mem_range_self _))) hn'

lemma null_map_dense {X : Type u} {Y : Type v} (F : Filter X) [CountableInterFilter F]
    (q : X → Y) {D : ℕ → Set X} (hd : CDense F D) : ∃ E, CDense (F.map q) E := by
  classical
  have aux (n : ℕ) : ∃ c : Set Y, Null F (D n \ q ⁻¹' c) ∧
      ∀ s : Set Y, Null F (D n \ q ⁻¹' s) → Null (F.map q) (c \ s) := by
    let S : Set (Set X) := {u | ∃ b : Set Y, u = q ⁻¹' b ∧ Null F (D n ∩ u)}
    obtain ⟨T, ht, hc, hred⟩ := null_countable_reduction F hd S
    let : Countable T := hc.to_subtype
    have h (i : T) : ∃ b : Set Y, i.val = q ⁻¹' b ∧ Null F (D n ∩ i.val) := ht i.2
    choose g hg hg' using h
    let c := (⋃ i, g i)ᶜ
    refine ⟨c, ?_, fun s hs => ?_⟩
    · apply null_mono (t := ⋃ i : T, D n ∩ i.val) ?_ (null_iUnion hg')
      intro x hx
      have hxx : ∃ i : T, q x ∈ g i := by simpa [c] using hx.2
      obtain ⟨i, hi⟩ := hxx
      exact mem_iUnion.mpr ⟨i, hx.1, by rwa [hg i]⟩
    · have hS : q ⁻¹' sᶜ ∈ S := ⟨sᶜ,rfl,by simpa [Set.sdiff_eq] using hs⟩
      apply null_mono (F := F) (t := (q ⁻¹' sᶜ) \ ⋃₀ T) ?_ (hred _ hS)
      intro x hx
      refine ⟨hx.2,fun H => ?_⟩
      obtain ⟨z,hz,hxz⟩ := mem_sUnion.mp H
      exact hx.1 (mem_iUnion.mpr ⟨⟨z,hz⟩,by change x ∈ q ⁻¹' g ⟨z,hz⟩; rwa [← hg ⟨z,hz⟩]⟩)
  choose E hE hE' using aux
  refine ⟨E,fun a ha => ?_⟩
  obtain ⟨n,hn,hna⟩ := hd (q ⁻¹' a) ha
  refine ⟨n,fun h => hn ?_,hE' n a hna⟩
  exact null_mono (by aesop) (null_union (hE n) (show Null F (q ⁻¹' E n) from h))

lemma null_inf_dense {X : Type u} (F : Filter X) {D : ℕ → Set X} (hd : CDense F D) (s : Set X) :
    CDense (F ⊓ 𝓟 s) (fun n => D n ∩ s) := by
  classical
  intro a ha
  obtain ⟨n,hn,hna⟩ := hd (a ∩ s) (fun h => ha ((null_inf F a s).mpr h))
  refine ⟨n,fun h => hn ?_, (null_inf F _ s).mpr (null_mono ?_ hna)⟩
  · apply null_mono ?_ (null_union ((null_inf F _ s).mp h) hna)
    intro x hx
    by_cases H : x ∈ s
    · exact Or.inl ⟨⟨hx,H⟩,H⟩
    · exact Or.inr ⟨hx,fun hx' => H hx'.2⟩
  · intro x hx
    exact ⟨hx.1.1.1,fun H => hx.1.2 H.1⟩

lemma null_fubini_nd {X : Type u} {Y : Type v} [TopologicalSpace Y] [SecondCountableTopology Y]
    (F : Filter X) [CountableInterFilter F] {D : ℕ → Set X} (hd : CDense F D)
    (R : X → Set Y) (hR : ∀ x, IsNowhereDense (R x)) :
    IsMeagre {y | ¬ Null F {x | y ∈ R x}} := by
  classical
  obtain ⟨V,hV⟩ := TopologicalSpace.exists_seq_basis Y
  let A (j : ℕ) := {x | Disjoint (V j) (R x)}
  let U (n : ℕ) := ⋃ j : {j : ℕ // ¬ Null F (D n ∩ A j)}, V j.1
  have hUo (n : ℕ) : IsOpen (U n) := isOpen_iUnion fun j => hV.isOpen (mem_range_self _)
  have hUd (n : ℕ) (hn : ¬ Null F (D n)) : Dense (U n) := by
    rw [dense_iff_inter_open]
    intro W hw hW
    have hh : D n ⊆ ⋃ j : {j : ℕ // (V j).Nonempty ∧ V j ⊆ W}, (D n ∩ A j.1) := by
      intro x hx
      obtain ⟨z,hzw,hzr⟩ := (isClosed_isNowhereDense_iff_compl.mp ⟨isClosed_closure,(hR x).closure⟩).2.inter_open_nonempty W hw hW
      obtain ⟨_,⟨j,rfl⟩,hzj,hj⟩ := hV.mem_nhds_iff.mp ((hw.inter isClosed_closure.isOpen_compl).mem_nhds ⟨hzw,hzr⟩)
      refine mem_iUnion.mpr ⟨⟨j,⟨z,hzj⟩,fun a ha => (hj ha).1⟩,hx,?_⟩
      exact disjoint_left.mpr fun a ha hr => (hj ha).2 (subset_closure hr)
    obtain ⟨j,hj⟩ : ∃ j : {j : ℕ // (V j).Nonempty ∧ V j ⊆ W}, ¬ Null F (D n ∩ A j.1) := by
      by_contra! h
      exact hn (null_mono hh (null_iUnion h))
    obtain ⟨z,hz⟩ := j.2.1
    exact ⟨z,j.2.2 hz,mem_iUnion.mpr ⟨⟨j.1,hj⟩,hz⟩⟩
  apply (isMeagre_iUnion (f := fun n : {n : ℕ // ¬ Null F (D n)} => (U n)ᶜ) fun n =>
    show IsMeagre ((U n)ᶜ) from by simpa [IsMeagre] using residual_of_dense_open (hUo n) (hUd n n.2)).mono
  intro y hy
  obtain ⟨n,hn,hn'⟩ := hd _ hy
  refine mem_iUnion.mpr ⟨⟨n,hn⟩,fun H => ?_⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp H
  apply j.2 (null_mono ?_ hn')
  intro x hx
  exact ⟨hx.1, fun hr => disjoint_left.mp hx.2 hj hr⟩

lemma null_fubini {X : Type u} {Y : Type v} [TopologicalSpace Y] [SecondCountableTopology Y]
    (F : Filter X) [CountableInterFilter F] {D : ℕ → Set X} (hd : CDense F D)
    (R : X → Set Y) (hR : ∀ x, IsMeagre (R x)) :
    IsMeagre {y | ¬ Null F {x | y ∈ R x}} := by
  classical
  have hh (x : X) : ∃ f : ℕ → Set Y, (∀ n, IsNowhereDense (f n)) ∧ R x ⊆ ⋃ n, f n := by
    obtain ⟨S, hs, hc, hr⟩ := isMeagre_iff_countable_union_isNowhereDense.mp (hR x)
    obtain ⟨f,hf⟩ := (hc.insert ∅).exists_eq_range (by use ∅; simp)
    refine ⟨f,fun n => ?_,hr.trans ?_⟩
    · have h : f n ∈ insert ∅ S := hf ▸ mem_range_self n
      rcases mem_insert_iff.mp h with e | H
      · simp [e]
      · exact hs _ H
    · intro y hy
      obtain ⟨a,ha,hya⟩ := mem_sUnion.mp hy
      obtain ⟨n,rfl⟩ := show a ∈ range f from hf ▸ mem_insert_of_mem ∅ ha
      exact mem_iUnion.mpr ⟨n,hya⟩
  choose f hf hf' using hh
  apply (isMeagre_iUnion (fun n => null_fubini_nd F hd (fun x => f x n) (fun x => hf x n))).mono
  intro y hy
  by_contra h
  have H (n : ℕ) : Null F {x | y ∈ f x n} := Classical.not_not.mp (fun hn => h (mem_iUnion.mpr ⟨n,hn⟩))
  exact hy (null_mono (by intro x hx; simpa using (hf' x hx)) (null_iUnion H))

lemma null_topology {X : Type u} (F : Filter X) [NeBot F] [CountableInterFilter F]
    {D : ℕ → Set X} (hd : CDense F D) :
    ∃ t : TopologicalSpace X, @SecondCountableTopology X t ∧
      (∀ s : Set X, @IsMeagre X t s → Null F s) ∧
      (∀ s : Set X, @IsOpen X t s → s.Nonempty → ¬ Null F s) ∧
      (∀ s : Set X, ∃ U : Set X, @IsOpen X t U ∧ {x | x ∈ s ↔ x ∈ U} ∈ F) := by
  classical
  let I (k : Finset ℕ) := ⋂ n ∈ k, D n
  let B := (⋃ k : {k : Finset ℕ // Null F (I k)}, I k.1)ᶜ
  have hB : B ∈ F := null_iUnion fun k => k.2
  obtain ⟨p,hp⟩ := Filter.nonempty_of_mem hB
  let r (x : X) := if x ∈ B then x else p
  have hr : ∀ᶠ x in F, r x = x := mem_of_superset hB fun x hx => if_pos hx
  have hrB (x : X) : r x ∈ B := by by_cases h : x ∈ B <;> simp [r,h,hp]
  have hpre (a : Set X) : Null F (r ⁻¹' a) ↔ Null F a :=
    eventually_congr (hr.mono fun x hx => by simp [hx])
  let E (n : ℕ) := r ⁻¹' D n
  have he (n : ℕ) : Null F (E n \ D n) :=
    hr.mono (fun x hx H => H.2 (by simpa [E,hx] using H.1))
  have hdE : CDense F E := by
    intro a ha
    obtain ⟨n,hn,hn'⟩ := hd a ha
    exact ⟨n,fun h => hn ((hpre _).mp h),null_diff_trans (he n) hn'⟩
  let t : TopologicalSpace X := generateFrom (range E)
  let : TopologicalSpace X := t
  let S := (fun a : Set (Set X) => ⋂₀ a) '' {a | a.Finite ∧ a ⊆ range E}
  have hb : IsTopologicalBasis S := isTopologicalBasis_of_subbasis rfl
  have hcount : SecondCountableTopology X := ⟨⟨range E,countable_range E,rfl⟩⟩
  have ho (n : ℕ) : IsOpen (E n) := isOpen_generateFrom_of_mem (mem_range_self n)
  have hpos (U : Set X) (hu : IsOpen U) (hun : U.Nonempty) : ¬ Null F U := by
    intro huN
    obtain ⟨x,hx⟩ := hun
    obtain ⟨V,⟨a,⟨haf,has⟩,rfl⟩,hxa,haU⟩ := hb.mem_nhds_iff.mp (hu.mem_nhds hx)
    have ex (z : a) : ∃ n, E n = z.val := has z.2
    choose g hg using ex
    have hfin : (range g).Finite := by let := haf.fintype; exact finite_range g
    let k := hfin.toFinset
    have hEq : ⋂₀ a = r ⁻¹' I k := by
      ext y
      simp only [I, mem_sInter, mem_preimage, mem_iInter, k, Finite.mem_toFinset, mem_range]
      constructor
      · rintro H n ⟨z,rfl⟩
        have hz := H z z.2
        rw [← hg z] at hz
        exact hz
      · intro H z hz
        have hh := H (g ⟨z,hz⟩) ⟨⟨z,hz⟩,rfl⟩
        change y ∈ E (g ⟨z,hz⟩) at hh
        have hgz : E (g ⟨z,hz⟩) = z := hg ⟨z,hz⟩
        rwa [hgz] at hh
    have hnk := (hpre (I k)).mp (hEq ▸ null_mono haU huN)
    have hxk : x ∈ r ⁻¹' I k := hEq ▸ hxa
    exact (hrB x) (mem_iUnion.mpr ⟨⟨k,hnk⟩,hxk⟩)
  have hme (s : Set X) (hs : IsMeagre s) : Null F s := by
    obtain ⟨M,hM,hMc,hsub⟩ := isMeagre_iff_countable_union_isNowhereDense.mp hs
    let : Countable M := hMc.to_subtype
    apply null_mono (hsub.trans (by rw [sUnion_eq_iUnion]))
    apply null_iUnion
    intro a
    apply null_mono (t := closure a.1) subset_closure
    by_contra h
    obtain ⟨n,hn,hn'⟩ := hdE _ h
    have Hd := (isClosed_isNowhereDense_iff_compl.mp ⟨isClosed_closure,(hM a a.2).closure⟩).2
    have H := Hd.inter_open_nonempty (E n) (ho n) (by by_contra! hh; exact hn (by simp [Null,hh]))
    exact hpos _ ((ho n).inter isClosed_closure.isOpen_compl) H (by simpa only [Set.sdiff_eq] using hn')
  refine ⟨t,hcount,hme,hpos,fun s => ?_⟩
  let U := ⋃ n : {n : ℕ // Null F (E n \ s)}, E n.1
  have hUs : Null F (U \ s) := null_mono (by
    intro x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx.1
    exact mem_iUnion.mpr ⟨n,hn,hx.2⟩)
    (null_iUnion fun n : {n : ℕ // Null F (E n \ s)} => n.2)
  have hsU : Null F (s \ U) := by
    by_contra h
    obtain ⟨n,hn,hn'⟩ := hdE _ h
    have hh : Null F (E n \ s) := null_mono (by intro x hx; exact ⟨hx.1,fun h => hx.2 h.1⟩) hn'
    apply hn (null_mono ?_ hn')
    intro x hx
    exact ⟨hx,fun h => h.2 (mem_iUnion.mpr ⟨⟨n,hh⟩,hx⟩)⟩
  refine ⟨U,isOpen_iUnion fun n => ho n,?_⟩
  filter_upwards [hsU,hUs] with x hx hy
  exact ⟨fun h => by by_contra H; exact hx ⟨h,H⟩,fun h => by by_contra H; exact hy ⟨h,H⟩⟩

lemma frontier_meagre {X : Type u} [TopologicalSpace X] {U : Set X} (h : IsOpen U) : IsMeagre (frontier U) := by
  apply IsNowhereDense.isMeagre
  rw [isClosed_frontier.isNowhereDense_iff, frontier, h.interior_eq, Set.sdiff_eq, interior_inter, interior_compl]
  exact Set.eq_empty_iff_forall_notMem.mpr fun x hx => hx.2 (interior_subset hx.1)

lemma null_rep_meagre {X : Type u} [TopologicalSpace X] (F : Filter X) [CountableInterFilter F]
    (hme : ∀ s : Set X, IsMeagre s → Null F s)
    (hpos : ∀ s : Set X, IsOpen s → s.Nonempty → ¬ Null F s)
    (U V : ℕ → Set X) (hU : ∀ n, IsOpen (U n)) (hV : ∀ n, IsOpen (V n))
    (hN : Null F {x | ∀ n, x ∈ U n ↔ x ∈ V n}) :
    IsMeagre {x | ∀ n, x ∈ U n ↔ x ∈ V n} := by
  classical
  let E := {x | ∀ n, x ∈ U n ↔ x ∈ V n}
  let C := (⋃ n, (U n \ closure (V n)) ∪ (V n \ closure (U n)))ᶜ
  have hCo : IsClosed C := (isOpen_iUnion fun n => ((hU n).sdiff isClosed_closure).union ((hV n).sdiff isClosed_closure)).isClosed_compl
  have hec : E ⊆ C := by
    intro x hx h
    obtain ⟨n,hn⟩ := mem_iUnion.mp h
    exact hn.elim (fun H => H.2 (subset_closure ((hx n).mp H.1))) (fun H => H.2 (subset_closure ((hx n).mpr H.1)))
  have hM : IsMeagre (C \ E) := by
    apply (isMeagre_iUnion (f := fun n => frontier (U n) ∪ frontier (V n))
      (fun n => (frontier_meagre (hU n)).union (frontier_meagre (hV n)))).mono
    rintro x ⟨hxC,hxE⟩
    have hn' : ∃ n, ¬ (x ∈ U n ↔ x ∈ V n) := not_forall.mp (show ¬ ∀ n, x ∈ U n ↔ x ∈ V n from hxE)
    obtain ⟨n,hn⟩ := hn'
    refine mem_iUnion.mpr ⟨n,?_⟩
    by_cases hu : x ∈ U n <;> by_cases hv : x ∈ V n
    · exact (hn ⟨fun _ => hv,fun _ => hu⟩).elim
    · exact Or.inr ⟨by by_contra H; exact hxC (mem_iUnion.mpr ⟨n,Or.inl ⟨hu,H⟩⟩),by simpa [(hV n).interior_eq]⟩
    · exact Or.inl ⟨by by_contra H; exact hxC (mem_iUnion.mpr ⟨n,Or.inr ⟨hv,H⟩⟩),by simpa [(hU n).interior_eq]⟩
    · exact (hn ⟨fun H => (hu H).elim,fun H => (hv H).elim⟩).elim
  have hcn : Null F C := null_mono (t := E ∪ (C \ E)) (by intro x hx; by_cases H : x ∈ E; exact Or.inl H; exact Or.inr ⟨hx,H⟩) (null_union hN (hme _ hM))
  apply IsMeagre.mono hec
  apply IsNowhereDense.isMeagre
  rw [hCo.isNowhereDense_iff]
  exact not_nonempty_iff_eq_empty.mp (fun h => hpos _ isOpen_interior h (null_mono interior_subset hcn))

lemma card_initial (k : Cardinal.{u}) (a : k.ord.ToType) : Cardinal.mk (Iio a) < k := by
  have h := Ordinal.typein_lt_type (fun x y : k.ord.ToType => x < y) a
  rw [Ordinal.type_toType] at h
  have hh := Cardinal.lt_ord.mp h
  rw [Ordinal.card_typein] at hh
  exact hh

lemma small_filter {X : Type u} (F : Filter X) [NeBot F] [CountableInterFilter F]
    (hs : ∀ x : X, Null F {x}) : ∃ k : Cardinal.{u}, Cardinal.aleph0 < k ∧ k ≤ Cardinal.mk X ∧
      ∃ (s : k.ord.ToType → Set X), (∀ i, Null F (s i)) ∧ ¬ Null F (⋃ i, s i) ∧ CComplete F k := by
  classical
  let P : Set Cardinal.{u} := {k | ∃ s : k.ord.ToType → Set X, (∀ i, Null F (s i)) ∧ ¬ Null F (⋃ i, s i)}
  have tr {ι : Type u} (s : ι → Set X) (hn : ∀ i, Null F (s i)) (hp : ¬ Null F (⋃ i,s i)) : Cardinal.mk ι ∈ P := by
    let e : (Cardinal.mk ι).ord.ToType ≃ ι := (Cardinal.eq.mp (Cardinal.mk_ord_toType _)).some
    exact ⟨fun i => s (e i),fun i => hn _,by rwa [e.surjective.iUnion_comp]⟩
  have hb : Cardinal.mk X ∈ P := tr (fun x => {x}) hs (by rw [iUnion_of_singleton]; simp [Null])
  obtain ⟨k,hk,hm⟩ := Cardinal.lt_wf.has_min P ⟨_,hb⟩
  obtain ⟨s,hs,hp⟩ := hk
  refine ⟨k,?_,le_of_not_gt (hm _ hb),s,hs,hp,?_⟩
  · by_contra! H
    let : Countable k.ord.ToType := Cardinal.mk_le_aleph0_iff.mp (by rwa [Cardinal.mk_ord_toType])
    exact hp (null_iUnion hs)
  · intro ι hι a ha
    by_contra H
    exact hm _ (tr a ha H) hι

lemma null_initial (k : Cardinal.{u}) (F : Filter k.ord.ToType) (hc : CComplete F k)
    (hs : ∀ x : k.ord.ToType, Null F {x}) (x : k.ord.ToType) : Null F (Iic x) := by
  have e : (⋃ j : Iio x, ({j.1} : Set k.ord.ToType)) = Iio x := by ext y; simp
  have hI : Null F (Iio x) := by rw [← e]; exact hc (card_initial k x) _ fun j => hs j
  apply null_mono ?_ (null_union hI (hs x))
  intro y hy
  rcases lt_or_eq_of_le (show y ≤ x from hy) with h | h
  · exact Or.inl h
  · exact Or.inr h

lemma uniform_bound (k : Cardinal.{u}) (F : Filter k.ord.ToType) [NeBot F] (hc : CComplete F k)
    (hs : ∀ x : k.ord.ToType, Null F {x}) {ι : Type u} (hι : Cardinal.mk ι < k)
    (a : ι → k.ord.ToType) : ∃ b, ∀ i, a i < b := by
  obtain ⟨b,hb⟩ := Filter.nonempty_of_mem (hc hι (fun i => Iic (a i)) fun i => null_initial k F hc hs _)
  exact ⟨b,fun i => lt_of_not_ge fun h => hb (mem_iUnion.mpr ⟨i,h⟩)⟩

lemma many_functions (k : Cardinal.{u}) (hK : ∀ {ι : Type u}, Cardinal.mk ι < k →
    ∀ (a : ι → k.ord.ToType), ∃ b, ∀ i, a i < b) :
    ∃ f : (Order.succ k).ord.ToType → k.ord.ToType → k.ord.ToType,
      ∀ i j, i ≠ j → ∃ b, ∀ x, b < x → f i x ≠ f j x := by
  classical
  let L := (Order.succ k).ord.ToType
  let K := k.ord.ToType
  have em (i : L) : Nonempty (Iio i ↪ K) := (Cardinal.le_def _ _).mp (by
    rw [Cardinal.mk_ord_toType]
    exact Order.lt_succ_iff.mp (card_initial _ i))
  let e (i : L) := (em i).some
  have ex (i : L) (x : K) (g : ∀ j : L, j < i → K → K) : ∃ y : K,
      ∀ j : Iio i, e i j < x → g j j.2 x < y := by
    let S := {j : Iio i | e i j < x}
    have he : Cardinal.mk S ≤ Cardinal.mk (Iio x) := Cardinal.mk_le_of_injective
      (f := fun j : S => (⟨e i j.1,j.2⟩ : Iio x))
      (fun a b h => Subtype.ext ((e i).injective (congrArg Subtype.val h)))
    obtain ⟨b,hb⟩ := hK (he.trans_lt (card_initial k x)) (fun j : S => g j.1 j.1.2 x)
    exact ⟨b,fun j hj => hb ⟨j,hj⟩⟩
  let W : WellFounded ((· < ·) : L → L → Prop) := wellFounded_lt
  let f : L → K → K := W.fix fun i g x => (ex i x g).choose
  have efix (j : L) : f j = fun x => (ex j x (fun i _ => f i)).choose := WellFounded.fix_eq W _ j
  have hf (i j : L) (h : i < j) (x : K) (hx : e j ⟨i,h⟩ < x) : f i x < f j x := by
    rw [efix j]
    exact (ex j x (fun i _ => f i)).choose_spec ⟨i,h⟩ hx
  refine ⟨f,fun i j hij => ?_⟩
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨e j ⟨i,h⟩,fun x hx => (hf i j h x hx).ne⟩
  · exact ⟨e i ⟨j,h⟩,fun x hx => (hf j i h x hx).ne'⟩

lemma wide_fiber (k : Cardinal.{u}) (hk : Cardinal.aleph0 ≤ k)
    (g : (Order.succ k).ord.ToType → k.ord.ToType × k.ord.ToType) :
    ∃ p, Nonempty (k.ord.ToType ↪ {i // g i = p}) := by
  classical
  by_contra h
  have H p : Cardinal.mk {i // g i = p} ≤ k := by
    refine le_of_lt (lt_of_not_ge fun hle => h ⟨p, (Cardinal.le_def _ _).mp ?_⟩)
    rwa [Cardinal.mk_ord_toType]
  have eq : (⋃ p, {i | g i = p}) = Set.univ := by ext i; simp
  have hh := (Cardinal.mk_iUnion_le_sum_mk (f := fun p => {i | g i = p})).trans (Cardinal.sum_le_mk_mul_iSup _)
  rw [eq, Cardinal.mk_univ, Cardinal.mk_ord_toType, Cardinal.mk_prod, Cardinal.mk_ord_toType] at hh
  simp only [Cardinal.lift_id,Cardinal.mul_eq_max hk hk,max_self] at hh
  have hs : (⨆ p, Cardinal.mk {i // g i = p}) ≤ k := ciSup_le' H
  have hm : k * (⨆ p, Cardinal.mk {i // g i = p}) ≤ k * k := by gcongr
  rw [Cardinal.mul_eq_max hk hk,max_self] at hm
  exact (not_le_of_gt (Order.lt_succ k)) (hh.trans hm)

lemma small_graphs {Y : Type u} [TopologicalSpace Y] {K : Type u}
    (F : Filter K) [NeBot F] (k : Cardinal.{u}) (hc : CComplete F k)
    (hs : ∀ x : K, Null F {x})
    (hfub : ∀ R : K → Set Y, (∀ i, IsMeagre (R i)) → IsMeagre {y | ¬ Null F {i | y ∈ R i}})
    (A : K → Set Y) (g : K → Y → K) (S : Set Y) (T : Set K)
    (hS : Cardinal.mk S < k) (hT : Cardinal.mk T < k)
    (hAS : ∀ i, A i ⊆ S) (hg : ∀ i x, x ∈ A i → g i x ∈ T)
    (hA : ∀ i, ¬ IsMeagre (A i))
    (he : ∀ i j, i ≠ j → IsMeagre {x | x ∈ A i ∧ x ∈ A j ∧ g i x = g j x}) : False := by
  classical
  let R (i j : K) : Set Y := {x | i ≠ j ∧ x ∈ A i ∧ x ∈ A j ∧ g i x = g j x}
  have hR (i j : K) : IsMeagre (R i j) := by
    by_cases h : i = j
    · simp [R,h,IsMeagre]
    · simpa [R,h] using he i j h
  let B (i : K) : Set Y := {x | ¬ Null F {j | x ∈ R i j}}
  have hB (i : K) := hfub (R i) (hR i)
  let M := {x | ¬ Null F {i | x ∈ B i}}
  have hM : IsMeagre M := hfub B hB
  have hN (x : Y) (hx : x ∉ M) : Null F {i | x ∈ A i} := by
    apply null_mono (t := ⋃ v : T, {i | x ∈ A i ∧ g i x = v.1})
    · intro i hi
      exact mem_iUnion.mpr ⟨⟨g i x,hg i x hi⟩,hi,rfl⟩
    · apply hc hT
      intro v
      by_contra H
      apply H (null_mono (t := {i | x ∈ B i}) ?_ (by simpa [M] using hx))
      intro i hi
      change ¬ Null F {j | x ∈ R i j}
      intro hn
      apply H (null_mono (t := {j | x ∈ R i j} ∪ {i}) ?_ (null_union hn (hs i)))
      intro j hj
      by_cases h : i = j
      · exact Or.inr (by simp [h])
      · exact Or.inl ⟨h,hi.1,hj.1,hi.2.trans hj.2.symm⟩
  let P := S \ M
  have hP : Cardinal.mk P < k := (Cardinal.mk_le_mk_of_subset (sdiff_subset : P ⊆ S)).trans_lt hS
  obtain ⟨i,hi⟩ := Filter.nonempty_of_mem (hc hP (fun x : P => {i | x.1 ∈ A i}) (fun x => hN x.1 x.2.2))
  exact hA i (hM.mono fun x hx => by
    by_contra H
    exact hi (mem_iUnion.mpr ⟨⟨x,hAS i hx,H⟩,hx⟩))

lemma no_uniform {k : Cardinal.{0}} (H : Filter k.ord.ToType) [NeBot H] [CountableInterFilter H]
    {D : ℕ → Set k.ord.ToType} (hd : CDense H D) (hk : Cardinal.aleph0 ≤ k)
    (hc : CComplete H k) (hs : ∀ x, Null H {x}) (e : k.ord.ToType ↪ CantorSpace) : False := by
  classical
  let K := k.ord.ToType
  obtain ⟨t,ht,hme,hpos,hrep⟩ := null_topology H hd
  let : TopologicalSpace K := t
  let : SecondCountableTopology K := ht
  have cap (B : Set K) (hB : B ∈ H) : ∃ a : K, ¬ IsMeagre (B ∩ Iio a) := by
    by_contra! bad
    have HM := null_fubini H hd (fun a : K => B ∩ Iio a) bad
    have Hpos : B ⊆ {x | ¬ Null H {a : K | x ∈ B ∩ Iio a}} := by
      intro x hx Hx
      have H' : Null H (Ioi x) := null_mono (by intro a ha; exact ⟨hx,ha⟩) Hx
      have hN : Ioi x ∈ H := by simpa only [Null,compl_Iic] using null_initial k H hc hs x
      exact Filter.empty_notMem H (mem_of_superset (inter_mem H' hN) (by intro a ha; exact (ha.1 ha.2).elim))
    have hNB := hme _ (HM.mono Hpos)
    exact Filter.empty_notMem H (mem_of_superset (inter_mem hB hNB) (by intro x hx; exact (hx.2 hx.1).elim))
  obtain ⟨f,hf⟩ := many_functions k (uniform_bound k H hc hs)
  have hp (i : (Order.succ k).ord.ToType) (n : ℕ) := hrep {x : K | e (f i x) n = true}
  choose U ho hU using hp
  let B i := {x : K | ∀ n, e (f i x) n = true ↔ x ∈ U i n}
  have hB (i : (Order.succ k).ord.ToType) : B i ∈ H := by
    apply mem_of_superset (countable_iInter_mem.mpr (hU i))
    exact fun x hx n => mem_iInter.mp hx n
  have hE i j (hn : i ≠ j) : IsMeagre {x : K | ∀ n, x ∈ U i n ↔ x ∈ U j n} := by
    apply null_rep_meagre H hme hpos _ _ (ho i) (ho j)
    obtain ⟨b,hb⟩ := hf i j hn
    filter_upwards [hB i,hB j,(null_initial k H hc hs b)] with x hi hj hx
    intro heq
    apply hb x (lt_of_not_ge hx)
    apply e.injective
    funext n
    have E := (hi n).trans ((heq n).trans (hj n).symm)
    cases h₁ : e (f i x) n <;> cases h₂ : e (f j x) n <;> simp_all
  choose a ha using fun i => cap (B i) (hB i)
  have hex i := uniform_bound k H hc hs (card_initial k (a i)) (fun x : Iio (a i) => f i x.1)
  choose b hb using hex
  obtain ⟨p,⟨j⟩⟩ := wide_fiber k hk (fun i => (a i,b i))
  let z (i : K) := (j i).1
  have hj (i : K) : a (z i) = p.1 ∧ b (z i) = p.2 := ⟨congrArg Prod.fst (j i).2,congrArg Prod.snd (j i).2⟩
  let A (i : K) := B (z i) ∩ Iio (a (z i))
  refine small_graphs H k hc hs (null_fubini H hd) A (fun i => f (z i)) (Iio p.1) (Iio p.2)
    (card_initial k _) (card_initial k _) (fun i x hx => ?_) (fun i x hx => ?_) (fun i => ha (z i)) ?_
  · exact (hj i).1 ▸ hx.2
  · exact (hj i).2 ▸ hb (z i) ⟨x,hx.2⟩
  · intro i l hil
    have hn : z i ≠ z l := fun h => hil (j.injective (Subtype.ext h))
    apply (hE _ _ hn).mono
    rintro x ⟨hi,hl,heq⟩ n
    exact (hi.1 n).symm.trans ((show e (f (z i) x) n = true ↔ e (f (z l) x) n = true by rw [heq]).trans (hl.1 n))

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_396784.main := by
  classical
  intro F hF hm hc
  let := hc
  have : NeBot F := by
    apply Filter.neBot_iff.mpr
    intro h
    exact hF ∅ (h.symm ▸ Filter.mem_bot) Set.univ isOpen_univ ⟨fun _ => false,mem_univ _⟩ (by simp [IsMeagre])
  obtain ⟨D,hd⟩ := OMA.dense_mod F hF hm
  obtain ⟨k,hk,hkc,s,hs,hP,hC⟩ := OMA.small_filter F (fun x => OMA.meagre_mem F hF hm (OMA.cantor_singleton x))
  let P := ⋃ i, s i
  let L := F ⊓ 𝓟 P
  have : NeBot L := Filter.inf_principal_neBot_iff.mpr (by
    intro U hU
    by_contra H
    exact hP (mem_of_superset hU fun x hx Hx => H ⟨x,hx,Hx⟩))
  obtain ⟨e⟩ : Nonempty (k.ord.ToType ↪ CantorSpace) := (Cardinal.le_def _ _).mp (by rwa [Cardinal.mk_ord_toType])
  have hK : Nonempty k.ord.ToType := by
    have hp : P.Nonempty := Set.nonempty_iff_ne_empty.mpr (fun h => hP (show Pᶜ ∈ F from by rw [h,compl_empty]; exact univ_mem))
    obtain ⟨x,hx⟩ := hp
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact ⟨i⟩
  let q (x : CantorSpace) : k.ord.ToType := if h : x ∈ P then (mem_iUnion.mp h).choose else Classical.choice hK
  have hq (x : CantorSpace) (hx : x ∈ P) : x ∈ s (q x) := by
    simp only [q,dif_pos hx]
    exact (mem_iUnion.mp hx).choose_spec
  let H := L.map q
  have : NeBot H := inferInstance
  have : CountableInterFilter H := inferInstance
  obtain ⟨E,hE⟩ := OMA.null_map_dense L q (OMA.null_inf_dense F hd P)
  refine OMA.no_uniform H hE hk.le ?_ ?_ e
  · intro ι hi a ha
    change OMA.Null L (q ⁻¹' (⋃ i, a i))
    apply (OMA.null_inf F _ _).mpr
    rw [preimage_iUnion, iUnion_inter]
    exact hC hi _ (fun i => (OMA.null_inf F _ _).mp (ha i))
  · intro i
    change OMA.Null L (q ⁻¹' {i})
    apply (OMA.null_inf F _ _).mpr
    apply OMA.null_mono ?_ (hs i)
    intro x hx
    have h : q x = i := hx.1
    exact h ▸ hq x hx.2
