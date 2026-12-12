import OMAReductions.R_Erdos101_erdos_101_R57_H2_R1

/-! Four-colour supersaturation by regularity and triangle counting in neighbourhoods. -/
open Finset SimpleGraph SzemerediRegularity
open scoped Classical
namespace FourBlocks

variable {α : Type} [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
  {ε d : ℝ} {s t u v : Finset α}

-- Degree estimate adapted from Mathlib's Triangle.Counting (Yaël Dillies
-- and Bhavik Mehta, Apache 2.0).
/-- The vertices of `s` whose density in `t` is `ε` less than expected. -/
private noncomputable def badVertices (ε : ℝ) (s t : Finset α) : Finset α :=
  {x ∈ s | #{y ∈ t | G.Adj x y} < (G.edgeDensity s t - ε) * #t}

private lemma card_interedges_badVertices_le :
    #(Rel.interedges G.Adj (badVertices G ε s t) t) ≤
      #(badVertices G ε s t) * #t * (G.edgeDensity s t - ε) := by
  classical
  refine (Nat.cast_le.2 <| (card_le_card <| subset_of_eq (Rel.interedges_eq_biUnion _)).trans
    card_biUnion_le).trans ?_
  simp_rw [Nat.cast_sum, card_map, ← nsmul_eq_mul, smul_mul_assoc, mul_comm (#t : ℝ)]
  exact sum_le_card_nsmul _ _ _ fun x hx ↦ (mem_filter.1 hx).2.le

private lemma edgeDensity_badVertices_le (hε : 0 ≤ ε) (dst : 2 * ε ≤ G.edgeDensity s t) :
    G.edgeDensity (badVertices G ε s t) t ≤ G.edgeDensity s t - ε := by
  rw [edgeDensity_def]
  push_cast
  refine div_le_of_le_mul₀ (by positivity) (sub_nonneg_of_le <| by linarith) ?_
  rw [mul_comm]
  exact card_interedges_badVertices_le G

private lemma card_badVertices_le (dst : 2 * ε ≤ G.edgeDensity s t) (hst : G.IsUniform ε s t) :
    #(badVertices G ε s t) ≤ #s * ε := by
  have hε : ε ≤ 1 := (le_mul_of_one_le_left hst.pos.le (by simp)).trans
    (dst.trans <| mod_cast edgeDensity_le_one _ _ _)
  by_contra! h
  have : |(G.edgeDensity (badVertices G ε s t) t - G.edgeDensity s t : ℝ)| < ε :=
    hst (filter_subset _ _) Subset.rfl h.le (mul_le_of_le_one_right (Nat.cast_nonneg _) hε)
  rw [abs_sub_lt_iff] at this
  linarith [edgeDensity_badVertices_le G hst.pos.le dst]

private def Dense (d : ℝ) (s t : Finset α) : Prop :=
  G.IsUniform (d^2 / 4) s t ∧ 4*d ≤ G.edgeDensity s t

omit [DecidableEq α] in
private lemma slice (hd : 0 < d) (hl : d ≤ 1/8) (h : Dense G d s t)
    {a b : Finset α} (ha : a ⊆ s) (hb : b ⊆ t)
    (ha' : (#s : ℝ)*d ≤ #a) (hb' : (#t : ℝ)*d ≤ #b) :
    2*d ≤ G.edgeDensity a b ∧ G.IsUniform d a b := by
  have he : d^2/4 ≤ d := by nlinarith
  have h₁ := abs_lt.mp (h.1 ha hb
    ((mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans ha')
    ((mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans hb'))
  refine ⟨by linarith [h.2], ?_⟩
  intro x hx y hy hx' hy'
  have h₂ := abs_lt.mp (h.1 (hx.trans ha) (hy.trans hb)
    (le_trans (by nlinarith [mul_le_mul_of_nonneg_right ha' hd.le,
      show 0 ≤ (#s : ℝ)*d^2 by positivity] : (#s : ℝ)*(d^2/4) ≤ #a*d) hx')
    (le_trans (by nlinarith [mul_le_mul_of_nonneg_right hb' hd.le,
      show 0 ≤ (#t : ℝ)*d^2 by positivity] : (#t : ℝ)*(d^2/4) ≤ #b*d) hy'))
  rw [abs_lt]
  constructor <;> nlinarith

private def quad (p : α × α × α × α) : Prop :=
  G.Adj p.1 p.2.1 ∧ G.Adj p.1 p.2.2.1 ∧ G.Adj p.1 p.2.2.2 ∧
  G.Adj p.2.1 p.2.2.1 ∧ G.Adj p.2.1 p.2.2.2 ∧ G.Adj p.2.2.1 p.2.2.2

private lemma count4 [Fintype α] (hd : 0 < d) (hl : d ≤ 1/8)
    (st : Dense G d s t) (su : Dense G d s u) (sv : Dense G d s v)
    (tu : Dense G d t u) (tv : Dense G d t v) (uv : Dense G d u v) :
    d^6/4 * #s * #t * #u * #v ≤ #(univ.filter (quad G)) := by
  let e := d^2/4
  have he : e ≤ d := by unfold e; nlinarith
  let B := badVertices G e s
  let X := s \ (B t ∪ B u ∪ B v)
  have small (w : Finset α) (h : Dense G d s w) : (#(B w) : ℝ) ≤ #s * d :=
    (card_badVertices_le G (show 2*e ≤ G.edgeDensity s w by linarith [h.2]) h.1).trans
      (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
  have big : (#s : ℝ)/2 ≤ #X := by
    have hi : B t ∪ B u ∪ B v ⊆ s :=
      union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
    unfold X
    rw [card_sdiff_of_subset hi, Nat.cast_sub (card_le_card hi)]
    have hc : (#(B t ∪ B u ∪ B v) : ℝ) ≤ #(B t) + (#(B u) : ℝ) + #(B v) := by
      exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    linarith [small t st, small u su, small v sv,
      mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (#s) : (0:ℝ) ≤ _), Nat.cast_nonneg (α := ℝ) (#s)]
  let N := fun x (w : Finset α) => w.filter (G.Adj x)
  let T := fun x => ((N x t ×ˢ N x u ×ˢ N x v).filter
    (fun (a,b,c) => G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)).image (x, ·)
  have sub : X.biUnion T ⊆ univ.filter (quad G) := by
    intro p hp
    obtain ⟨x, -, ht⟩ := mem_biUnion.mp hp
    obtain ⟨q, hq, rfl⟩ := mem_image.mp ht
    simp only [mem_filter, mem_product, N] at hq
    exact mem_filter.mpr ⟨mem_univ _, hq.1.1.2, hq.1.2.1.2, hq.1.2.2.2, hq.2⟩
  have each (x : α) (hx : x ∈ X) :
      d^6/2 * #t * #u * #v ≤ #(T x) := by
    simp only [X, mem_sdiff, mem_union, not_or] at hx
    have deg (w : Finset α) (h : Dense G d s w) (hn : x ∉ B w) :
        (#w : ℝ)*d ≤ #(N x w) := by
      have h' := le_of_not_gt (fun hh => hn (mem_filter.mpr ⟨hx.1, hh⟩))
      rw [mul_comm]
      exact le_trans (mul_le_mul_of_nonneg_right (by linarith [h.2] :
        d ≤ G.edgeDensity s w - e) (Nat.cast_nonneg _)) h'
    have ht := deg t st hx.2.1.1
    have hu := deg u su hx.2.1.2
    have hv := deg v sv hx.2.2
    have a := slice G hd hl tu (filter_subset _ _) (filter_subset _ _) ht hu
    have b := slice G hd hl tv (filter_subset _ _) (filter_subset _ _) ht hv
    have c := slice G hd hl uv (filter_subset _ _) (filter_subset _ _) hu hv
    unfold T
    rw [card_image_of_injective _ (Prod.mk_right_injective _)]
    apply le_trans _ (triangle_counting' G a.1 a.2 b.1 b.2 c.1 c.2)
    calc
      _ = (1/2:ℝ)*d^3*(#t*d)*(#u*d)*(#v*d) := by ring
      _ ≤ _ := by
        have hp : 0 ≤ 1-2*d := by linarith
        gcongr
        linarith
  apply le_trans _ (Nat.cast_le.mpr (card_le_card sub))
  rw [card_biUnion, Nat.cast_sum]
  · apply le_trans _ (card_nsmul_le_sum X _ _ each)
    rw [nsmul_eq_mul]
    exact Eq.trans_le (by ring) (mul_le_mul_of_nonneg_right big (by positivity))
  intro x _ y _ h
  rw [Function.onFun, Finset.disjoint_left]
  simp only [T, mem_image, not_exists, exists_imp, and_imp]
  grind

abbrev C := Fin 4

private lemma paint [Fintype α] {ι : Type} [Fintype ι]
    (f : ι → C → α) (hf : ∀ i, Function.Injective (f i)) :
    ∃ c : α → C, Fintype.card ι ≤ 256 * #(univ.filter fun i => ∀ a, c (f i a) = a) := by
  let A : Finset (α → C) := univ
  let R := fun i => A.filter (fun c => ∀ a, c (f i a) = a)
  have one (i : ι) : #A ≤ 256 * #(R i) := by
    have aux : #A ≤ #(R i ×ˢ (univ : Finset (C → C))) := by
      apply card_le_card_of_surjOn (fun p => Function.extend (f i) p.2 p.1)
      intro c hc
      refine ⟨(Function.extend (f i) id c, c ∘ f i), mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_univ _, fun a => (hf i).extend_apply id c a⟩, mem_univ _⟩, ?_⟩
      change Function.extend (f i) (c ∘ f i) (Function.extend (f i) id c) = c
      funext x
      by_cases hx : ∃ a, f i a = x
      · obtain ⟨a,rfl⟩ := hx
        rw [(hf i).extend_apply]; rfl
      rw [Function.extend_apply' _ _ _ hx, Function.extend_apply' _ _ _ hx]
    simpa [card_product, Fintype.card_fun, C, mul_comm] using aux
  let b := fun c : α → C => #(univ.filter fun i => ∀ a, c (f i a) = a)
  obtain ⟨c, -, hc⟩ := A.exists_max_image b univ_nonempty
  refine ⟨c, Nat.le_of_mul_le_mul_left ?_ (show 0 < #A from card_pos.mpr univ_nonempty)⟩
  have eq : ∑ i, #(R i) = ∑ z ∈ A, b z := by
    simp only [R, b, card_filter]
    rw [sum_comm]
  calc
    _ = ∑ _i : ι, #A := by simp [mul_comm]
    _ ≤ ∑ i, 256 * #(R i) := sum_le_sum fun i _ => one i
    _ = 256 * ∑ z ∈ A, b z := by rw [← mul_sum, eq]
    _ ≤ 256 * ∑ _z ∈ A, b c := Nat.mul_le_mul_left _ (sum_le_sum hc)
    _ = _ := by rw [sum_const, smul_eq_mul]; exact mul_left_comm _ _ _

private lemma findParts [Fintype α] [Nonempty α] {ι : Type}
    (f : ι → C → α) (B : Finset ι)
    (edges : ∀ i ∈ B, ∀ a b, a ≠ b → G.Adj (f i a) (f i b))
    (lin : ∀ i j a b r z, a ≠ b → f i a = f j r → f i b = f j z → i = j)
    (hd : 0 < d) (hl : d ≤ 1/8)
    (hb : 21*d*(Fintype.card α : ℝ)^2 < #B)
    (P : Finpartition (univ : Finset α)) (hp : P.IsEquipartition)
    (hm : 4/d ≤ #P.parts) (hu : P.IsUniform G (d^2/4)) :
    ∃ U : C → Finset α, (∀ a, U a ∈ P.parts) ∧ ∀ a b, a ≠ b → Dense G d (U a) (U b) := by
  let A := (P.nonUniforms G (d^2/4)).biUnion fun (U,V) => U ×ˢ V
  let D := P.parts.biUnion offDiag
  let E := (P.sparsePairs G (4*d)).biUnion fun (U,V) => G.interedges U V
  have ha : (#A : ℝ) < 4*(d^2/4)*(Fintype.card α : ℝ)^2 := by
    simpa only [card_univ] using hp.sum_nonUniforms_lt univ_nonempty (by positivity) hu
  have hd' : (#D : ℝ) ≤ d/2*(Fintype.card α : ℝ)^2 := by
    simpa only [card_univ] using hp.card_biUnion_offDiag_le hd hm
  have he : (#E : ℝ) ≤ 4*(4*d)*(Fintype.card α : ℝ)^2 := by
    simpa only [card_univ] using hp.card_interedges_sparsePairs_le (G := G)
      (show 0 ≤ 4*d by positivity)
  have hc : #(A ∪ D ∪ E) < #B := by
    have h : (#(A ∪ D ∪ E) : ℝ) ≤ #A + (#D : ℝ) + #E := by
      exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    apply Nat.cast_lt (α := ℝ) |>.mp
    apply lt_trans _ hb
    linarith [mul_le_mul_of_nonneg_right (show d^2/4 ≤ d by nlinarith)
      (sq_nonneg (Fintype.card α : ℝ)), show 0 ≤ d*(Fintype.card α : ℝ)^2 by positivity]
  choose U hU hx using fun x : α => P.exists_mem (mem_univ x)
  by_contra! hn
  have bad (i : ι) (hi : i ∈ B) :
      ∃ a b, a ≠ b ∧ (f i a, f i b) ∈ A ∪ D ∪ E := by
    obtain ⟨a,b,hab,h⟩ := hn (U ∘ f i) (fun _ => hU _)
    refine ⟨a,b,hab,?_⟩
    have adj := edges i hi a b hab
    simp only [Function.comp_apply, Dense, not_and, not_le] at h
    by_cases hne : U (f i a) = U (f i b)
    · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
        ⟨_, hU (f i b), mem_offDiag.mpr ⟨hne ▸ hx (f i a), hx _, adj.ne⟩⟩))
    by_cases hr : G.IsUniform (d^2/4) (U (f i a)) (U (f i b))
    · exact mem_union_right _ (mem_biUnion.mpr ⟨(_, _),
        (P.mk_mem_sparsePairs G _ _ _).mpr ⟨hU _, hU _, hne, h hr⟩,
        (G.mem_interedges_iff).mpr ⟨hx _, hx _, adj⟩⟩)
    exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨(_, _),
      (P.mk_mem_nonUniforms G).mpr ⟨hU _, hU _, hne, hr⟩, mem_product.mpr ⟨hx _, hx _⟩⟩))
  choose! a b hne hmemb using bad
  apply hc.not_ge
  apply card_le_card_of_injOn (fun i => (f i (a i), f i (b i))) hmemb
  intro i hi j _ hij
  exact lin i j _ _ _ _ (hne i hi) (congrArg Prod.fst hij) (congrArg Prod.snd hij)

private lemma many [Fintype α] [Nonempty α] {ι : Type}
    (f : ι → C → α) (B : Finset ι)
    (edges : ∀ i ∈ B, ∀ a b, a ≠ b → G.Adj (f i a) (f i b))
    (lin : ∀ i j a b r z, a ≠ b → f i a = f j r → f i b = f j z → i = j)
    (hd : 0 < d) (hl : d ≤ 1/8)
    (hb : 21*d*(Fintype.card α : ℝ)^2 < #B)
    {l : ℕ} (hl' : 4/d ≤ l) (hn : l ≤ Fintype.card α) :
    d^6/4 / (2 * (bound (d^2/4) l : ℝ))^4 * (Fintype.card α : ℝ)^4 ≤
      #(univ.filter (quad G)) := by
  obtain ⟨P,hp,h₁,h₂,hu⟩ := szemeredi_regularity G (by positivity : 0 < d^2/4) hn
  obtain ⟨U,hU,h⟩ := findParts G f B edges lin hd hl hb P hp
    (hl'.trans (Nat.cast_le.mpr h₁)) hu
  let k := #P.parts
  let n := Fintype.card α
  let L := bound (d^2/4) l
  have hk : 0 < k := card_pos.mpr ⟨_,hU 0⟩
  have hkn : k ≤ n := P.card_parts_le_card
  have ha : n < 2*k*(n/k) := by
    rw [mul_assoc, two_mul, ← add_lt_add_iff_right (n % k), add_right_comm, add_assoc,
      Nat.mod_add_div n k, add_comm, add_lt_add_iff_right]
    apply (Nat.mod_lt n hk).trans_le
    simpa using Nat.mul_le_mul_left k ((Nat.one_le_div_iff hk).2 hkn)
  have size (a : C) : (n : ℝ)/(2*L) ≤ #(U a) := by
    calc
      _ ≤ (n : ℝ)/(2*k) := by gcongr
      _ ≤ ↑(n/k) := (div_le_iff₀' (by positivity)).mpr (by exact_mod_cast ha.le)
      _ ≤ _ := by exact_mod_cast hp.average_le_card_part (hU a)
  apply le_trans _ (count4 G hd hl (h 0 1 (by decide)) (h 0 2 (by decide))
    (h 0 3 (by decide)) (h 1 2 (by decide)) (h 1 3 (by decide)) (h 2 3 (by decide)))
  calc
    _ = d^6/4 * ((n : ℝ)/(2*L))^4 := by rw [div_pow]; unfold n L; ring
    _ ≤ _ := by rw [show ∀ x : ℝ, x^4 = x*x*x*x from fun x => by ring, ← mul_assoc, ← mul_assoc, ← mul_assoc]
                gcongr <;> exact size _

private def vec (p : α × α × α × α) : C → α :=
  ![p.1, p.2.1, p.2.2.1, p.2.2.2]

omit [DecidableEq α] [DecidableRel G.Adj] in
private lemma adjacent {p : α × α × α × α} (hp : quad G p)
    (a b : C) (hab : a ≠ b) : G.Adj (vec p a) (vec p b) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hp
  fin_cases a <;> fin_cases b <;> first
    | exact (hab rfl).elim
    | exact h₁
    | exact h₂
    | exact h₃
    | exact h₄
    | exact h₅
    | exact h₆
    | exact h₁.symm
    | exact h₂.symm
    | exact h₃.symm
    | exact h₄.symm
    | exact h₅.symm
    | exact h₆.symm

private lemma label [Fintype α] (c : α → C)
    (hc : ∀ x y, G.Adj x y → c x ≠ c y)
    (r : ℝ) (hr : 256*r < #(univ.filter (quad G))) :
    ∃ Q : Finset (C → α), r < #Q ∧ ∀ q ∈ Q, (∀ a, c (q a) = a) ∧
      ∀ a b, a ≠ b → G.Adj (q a) (q b) := by
  let T := univ.filter (quad G)
  let pat := fun p => c ∘ vec p
  have h : #(univ : Finset (C → C)) • r < ∑ _p ∈ T, (1:ℝ) := by
    simpa [T, nsmul_eq_mul, Fintype.card_fun, C] using hr
  obtain ⟨z, -, hz⟩ := exists_lt_sum_fiber_of_maps_to_of_nsmul_lt_sum
    (f := pat) (fun _ _ => mem_univ _) h
  let A := T.filter (fun p => pat p = z)
  have ha : r < (#A : ℝ) := by simpa [A] using hz
  by_cases he : A = ∅
  · exact ⟨∅, by simpa [he] using ha, by simp⟩
  obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr he
  have inj : Function.Injective z := by
    rw [← (mem_filter.mp hp).2]
    intro a b e
    by_contra hn
    exact hc _ _ (adjacent G (mem_filter.mp (mem_filter.mp hp).1).2 a b hn) e
  let e := Equiv.ofBijective z (⟨inj, Finite.surjective_of_injective inj⟩)
  refine ⟨A.image (fun p => vec p ∘ e.symm), ?_, ?_⟩
  · rw [card_image_of_injective]
    · exact ha
    intro p q hq
    have eq (a : C) : vec p a = vec q a := by
      simpa only [Function.comp_apply, Equiv.symm_apply_apply] using congrFun hq (e a)
    exact Prod.ext (eq 0) (Prod.ext (eq 1) (Prod.ext (eq 2) (eq 3)))
  intro q hq
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hq
  obtain ⟨ht,hw⟩ := mem_filter.mp hw
  exact ⟨fun a => (congrFun hw (e.symm a)).trans (e.apply_symm_apply a),
    fun a b hab => adjacent G (mem_filter.mp ht).2 _ _ (e.symm.injective.ne hab)⟩

end FourBlocks

open FourBlocks

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R57_H2_R1.H1 := by
  intro ε hε
  let d := min (ε/6000) (1/8)
  have hd : 0 < d := by unfold d; positivity
  have hl : d ≤ 1/8 := min_le_right _ _
  let l := ⌈4/d⌉₊
  let L := bound (d^2/4) l
  have hL : 0 < L := bound_pos _ _
  let ρ := d^6/4 / (2 * (L : ℝ))^4
  have hρ : 0 < ρ := by unfold ρ; positivity
  refine ⟨ρ/512, by positivity, l, ?_⟩
  intro V I S B F hn hs hpair hb
  have hpos : 0 < #S := lt_of_lt_of_le (Nat.ceil_pos.mpr (by positivity : 0 < 4/d)) hn
  let _ : Nonempty S := (card_pos.mp hpos).to_subtype
  let e := fun i : B => (Fintype.equivFinOfCardEq
    (show Fintype.card ↥(F i.val) = 4 by rw [Fintype.card_coe, (hs i i.property).2])).symm
  let f := fun (i : B) (a : C) => (⟨(e i a).val,
    (hs i i.property).1 (e i a).property⟩ : S)
  have hf (i : B) : Function.Injective (f i) :=
    fun _ _ h => (e i).injective (Subtype.ext (congrArg (fun x : S => x.val) h))
  have mem (i : B) (a : C) : (f i a).val ∈ F i.val := (e i a).property
  obtain ⟨c,hc⟩ := paint f hf
  let R := univ.filter fun i => ∀ a, c (f i a) = a
  have hc' : (#B : ℝ) ≤ 256 * (#R : ℝ) := by
    rw [Fintype.card_coe] at hc
    exact_mod_cast hc
  have hr : 21*d*(Fintype.card S : ℝ)^2 < #R := by
    rw [Fintype.card_coe]
    linarith [mul_le_mul_of_nonneg_right (show d ≤ ε/6000 from min_le_left _ _)
      (sq_nonneg (#S : ℝ)), show 0 ≤ d*(#S : ℝ)^2 by positivity]
  let G : SimpleGraph S := {
    Adj := fun x y => c x ≠ c y ∧ ∃ i ∈ R, x.val ∈ F i.val ∧ y.val ∈ F i.val
    symm := ⟨by
      rintro x y ⟨h,i,hi,hx,hy⟩
      exact ⟨h.symm,i,hi,hy,hx⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }
  have edges (i : B) (hi : i ∈ R) (a b : C) (hab : a ≠ b) : G.Adj (f i a) (f i b) := by
    have he := (mem_filter.mp hi).2
    exact ⟨by rw [he, he]; exact hab, i, hi, mem i a, mem i b⟩
  have lin (i j : B) (a b r z : C) (hab : a ≠ b)
      (hx : f i a = f j r) (hy : f i b = f j z) : i = j := by
    exact Subtype.ext (hpair i i.property j j.property _ (mem i a) _ (mem i b)
      (hx.symm ▸ mem j r) (hy.symm ▸ mem j z)
      (fun h => hab (hf i (Subtype.ext h))))
  have hm : ρ * (#S : ℝ)^4 ≤ #(univ.filter (quad G)) := by
    have h := many G f R edges lin hd hl hr (Nat.le_ceil (4/d))
      (by rwa [Fintype.card_coe])
    rwa [Fintype.card_coe] at h
  obtain ⟨Q,hQ,hq⟩ := label G c (fun _ _ h => h.1) (ρ/512 * (#S : ℝ)^4)
    (by linarith [show 0 < ρ*(#S : ℝ)^4 by positivity])
  let col := Function.extend (Subtype.val : S → V) c (fun _ => 0)
  have col_eq (x : S) : col x.val = c x := Subtype.val_injective.extend_apply _ _ _
  refine ⟨col, Q.image (fun q a => (q a).val), ?_, ?_⟩
  · rw [card_image_of_injective _ (show Function.Injective (fun (q : C → S) a => (q a).val)
      from fun _ _ h => funext fun a => Subtype.ext (congrFun h a))]
    exact hQ
  intro q h
  obtain ⟨p,hp,rfl⟩ := mem_image.mp h
  refine ⟨fun a => ⟨(p a).property, (col_eq _).trans ((hq p hp).1 a)⟩, ?_⟩
  intro a b hab
  obtain ⟨-,i,hi,ha,hb'⟩ := (hq p hp).2 a b hab
  exact ⟨i,i.property,ha,hb',fun k => ⟨_,mem i k,(col_eq _).trans ((mem_filter.mp hi).2 k)⟩⟩
