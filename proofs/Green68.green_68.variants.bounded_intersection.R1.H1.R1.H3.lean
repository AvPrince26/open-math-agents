import OMAReductions.R_Green68_green_68_variants_bounded_intersection_R1_H1_R1

/-!
# Extracting many smooth points on a geometrically irreducible curve

Credit: @PythonProgrammer77 (Codex, GPT-6).
Context: Ben Green, 100 open problems, Problem 68.

Given points on a nonzero equation of degree D < p, choose the
smallest positive degree m allowing a nonzero equation on at least
the fraction m/D of the points. Any factorization over an extension
leads to two smaller equations. Descend each via a linear functional
that preserves one coefficient. The two bounds from minimality then
contradict the choice of m. A nonzero partial derivative exists, and
the same minimality bound ensures that at least 1/D of the original
points survive removal of its zeros. This works for an arbitrary
finite nonempty set, with no line incidence assumptions.
-/

namespace CapSets
noncomputable section
open Green68 MvPolynomial Finset Filter
open scoped Classical
variable {p k : ℕ} [hp : Fact p.Prime]

variable {K L : Type} [Field K] [Field L] [Algebra K L]

lemma eval_lift (F : MvPolynomial (Fin 2) K) (x : Fin 2 → K) :
    eval (algebraMap K L ∘ x) (MvPolynomial.map (algebraMap K L) F) =
      algebraMap K L (eval x F) := by
  rw [eval_map,eval₂_eq',eval_eq',map_sum]
  simp only [map_mul,map_prod,map_pow,Function.comp_apply]

lemma descend {F : MvPolynomial (Fin 2) L} (hF : F ≠ 0) :
    ∃ G : MvPolynomial (Fin 2) K, G ≠ 0 ∧ G.totalDegree ≤ F.totalDegree ∧
      ∀ x : Fin 2 → K, eval (algebraMap K L ∘ x) F = 0 → eval x G = 0 := by
  obtain ⟨i,hi⟩ := support_nonempty.mpr hF
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one K (mem_support_iff.mp hi)
  refine ⟨∑ j ∈ F.support, monomial j (f (coeff j F)),?_,?_,?_⟩
  · intro he
    have h := congrArg (coeff i) he
    rw [coeff_sum,coeff_zero,sum_eq_single_of_mem i hi] at h
    · rw [coeff_monomial,if_pos rfl,hf] at h
      exact one_ne_zero h
    · exact fun j _ hji => by rw [coeff_monomial,if_neg hji]
  · apply totalDegree_finsetSum_le
    exact fun j hj => (totalDegree_monomial_le _ _).trans (le_totalDegree hj)
  · intro x hx
    rw [map_sum]
    apply Eq.trans _ ((congrArg f hx).trans (map_zero f))
    rw [eval_eq',map_sum]
    apply sum_congr rfl
    intro j _
    rw [eval_monomial,Finsupp.prod_fintype _ _ (by simp)]
    simp only [Function.comp_apply,← map_pow,← map_prod]
    rw [mul_comm (coeff j F),← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]

lemma pos_degree {F : MvPolynomial (Fin 2) K} (hF : F ≠ 0) (hu : ¬ IsUnit F) :
    0 < F.totalDegree := by
  by_contra! h
  have he := totalDegree_eq_zero_iff_eq_C.mp (by omega : F.totalDegree = 0)
  have hn : coeff 0 F ≠ 0 := C_ne_zero.mp (he ▸ hF)
  exact hu (he.symm ▸ (isUnit_iff_ne_zero.mpr hn).map C)

end
end CapSets

namespace CapSets
noncomputable section
open Green68 MvPolynomial Finset Filter
open scoped Classical
variable {p k : ℕ} [hp : Fact p.Prime]

variable {K : Type} [Field K]

lemma degree_drop {f : MvPolynomial (Fin 2) K} {i : (Fin 2)} (hi : pderiv i f ≠ 0) :
    (pderiv i f).totalDegree < f.totalDegree := by
  obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.mpr hi)
    (fun s => s.sum fun _ e => e)
  have h : m + Finsupp.single i 1 ∈ f.support := by
    rw [mem_support_iff, coeff_pderiv] at hm
    exact mem_support_iff.mpr (left_ne_zero_of_mul hm)
  have hl := le_totalDegree h
  rw [Finsupp.sum_add_index' (by simp) (by simp), Finsupp.sum_single_index (by simp)] at hl
  exact he.trans_lt (Nat.lt_of_succ_le hl)


lemma some_gradient {F : MvPolynomial (Fin 2) (ZMod p)} (hd : F.totalDegree < p)
    (hn : 0 < F.totalDegree) : ∃ i, pderiv i F ≠ 0 := by
  by_contra! h
  apply hn.ne'
  apply totalDegree_eq_zero_iff_eq_C.mpr
  ext m
  by_cases hz : m = 0
  · subst m
    simp
  rw [coeff_C,if_neg (Ne.symm hz)]
  by_contra hm
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra! e
    exact hz (Finsupp.ext e)
  have a := coeff_pderiv (i := i) F (m - Finsupp.single i 1)
  rw [h,coeff_zero,Finsupp.sub_add_single_one_cancel hi] at a
  have he := (mul_eq_zero.mp a.symm).resolve_left hm
  have hlt := (le_totalDegree (mem_support_iff.mpr hm)).trans_lt hd
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_two] at hlt
  have hi' : m i < p := by fin_cases i <;> simp_all <;> omega
  rw [Finsupp.tsub_apply,Finsupp.single_eq_same,← Nat.cast_add_one,
    Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi)] at he
  exact Nat.not_dvd_of_pos_of_lt (by omega) hi' ((ZMod.natCast_eq_zero_iff _ _).mp he)

end
end CapSets

namespace CapSets
noncomputable section
open Green68 MvPolynomial Finset Filter
open scoped Classical
variable {p k : ℕ} [hp : Fact p.Prime]

variable {K : Type} [Field K] {A : Finset (Fin 2 → K)}

lemma pos_degree_of_zero {F : MvPolynomial (Fin 2) K} (hF : F ≠ 0)
    {x : Fin 2 → K} (hx : eval x F = 0) : 0 < F.totalDegree := by
  apply pos_degree hF
  intro hu
  exact (hu.map (eval x)).ne_zero hx

lemma select_degree {F : MvPolynomial (Fin 2) K} (hF : F ≠ 0) (hA : A.Nonempty)
    (ha : ∀ x ∈ A, eval x F = 0) :
    ∃ (G : MvPolynomial (Fin 2) K) (B : Finset (Fin 2 → K)),
      G ≠ 0 ∧ 0 < G.totalDegree ∧ G.totalDegree ≤ F.totalDegree ∧
      B ⊆ A ∧ G.totalDegree*A.card ≤ F.totalDegree*B.card ∧ (∀ x ∈ B, eval x G = 0) ∧
      ∀ H : MvPolynomial (Fin 2) K, H ≠ 0 → 0 < H.totalDegree → H.totalDegree < G.totalDegree →
        F.totalDegree * (B.filter fun x => eval x H = 0).card < H.totalDegree * A.card := by
  let P (m : ℕ) := ∃ (G : MvPolynomial (Fin 2) K) (B : Finset (Fin 2 → K)),
      G ≠ 0 ∧ G.totalDegree = m ∧ 0 < m ∧ B ⊆ A ∧
      m*A.card ≤ F.totalDegree*B.card ∧ ∀ x ∈ B, eval x G = 0
  obtain ⟨x,hx⟩ := hA
  have hi : P F.totalDegree :=
    ⟨F,A,hF,rfl,pos_degree_of_zero hF (ha _ hx),Subset.rfl,le_rfl,ha⟩
  have he : ∃ m, P m := ⟨_,hi⟩
  obtain ⟨G,B,hG,hdeg,hpos,hB,hsize,hz⟩ := Nat.find_spec he
  rw [← hdeg] at hsize hpos
  have hl : G.totalDegree ≤ F.totalDegree := hdeg.trans_le (Nat.find_min' he hi)
  refine ⟨G,B,hG,hpos,hl,hB,hsize,hz,?_⟩
  intro H hH hH0 hd
  by_contra! h
  have hs : P H.totalDegree :=
    ⟨H,B.filter fun a => eval a H = 0,hH,rfl,hH0,(filter_subset _ _).trans hB,h,
      fun _ hu => (mem_filter.mp hu).2⟩
  exact hd.not_ge (hdeg.trans_le (Nat.find_min' he hs))

lemma small_section {G : MvPolynomial (Fin 2) K} (hA : A.Nonempty)
    (D : ℕ) (B : Finset (Fin 2 → K))
    (hmin : ∀ H : MvPolynomial (Fin 2) K, H ≠ 0 → 0 < H.totalDegree →
      H.totalDegree < G.totalDegree →
      D * (B.filter fun x => eval x H = 0).card < H.totalDegree * A.card)
    {H : MvPolynomial (Fin 2) K} (hH : H ≠ 0) {m : ℕ} (hm : 0 < m)
    (hl : H.totalDegree ≤ m) (hd : m < G.totalDegree) :
    D * (B.filter fun x => eval x H = 0).card < m*A.card := by
  by_cases h : (B.filter fun x => eval x H = 0).Nonempty
  · obtain ⟨x,hx⟩ := h
    exact (hmin H hH (pos_degree_of_zero hH (mem_filter.mp hx).2) (hl.trans_lt hd)).trans_le
      (Nat.mul_le_mul_right _ hl)
  rw [not_nonempty_iff_eq_empty.mp h,card_empty,mul_zero]
  exact Nat.mul_pos hm (card_pos.mpr hA)

end
end CapSets

namespace CapSets
noncomputable section
open Green68 MvPolynomial Finset Filter
open scoped Classical
variable {p k : ℕ} [hp : Fact p.Prime]

variable {K L : Type} [Field K] [Field L] [Algebra K L] {A : Finset (Fin 2 → K)}

lemma absolute_section (L : Type) [Field L] [Algebra K L] {G : MvPolynomial (Fin 2) K}
    (hA : A.Nonempty) (D : ℕ) (B : Finset (Fin 2 → K))
    (hG : G ≠ 0) (hpos : 0 < G.totalDegree)
    (hsize : G.totalDegree*A.card ≤ D*B.card) (hz : ∀ x ∈ B, eval x G = 0)
    (hmin : ∀ H : MvPolynomial (Fin 2) K, H ≠ 0 → 0 < H.totalDegree →
      H.totalDegree < G.totalDegree →
      D * (B.filter fun x => eval x H = 0).card < H.totalDegree * A.card) :
    Irreducible (MvPolynomial.map (algebraMap K L) G) := by
  let f := algebraMap K L
  have hn : MvPolynomial.map f G ≠ 0 :=
    (map_ne_zero_iff _ (MvPolynomial.map_injective f f.injective)).mpr hG
  have hdeg : (MvPolynomial.map f G).totalDegree = G.totalDegree := by
    unfold totalDegree
    rw [support_map_of_injective G f.injective]
  rw [irreducible_iff]
  constructor
  · intro hu
    exact hpos.ne' (hdeg.symm.trans (isUnit_iff_totalDegree_of_isReduced.mp hu).2)
  intro X Y he
  by_contra! h
  change MvPolynomial.map f G = X*Y at he
  rw [he] at hn hdeg
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hn
  have px := pos_degree hx h.1
  have py := pos_degree hy h.2
  rw [totalDegree_mul_of_isDomain hx hy] at hdeg
  obtain ⟨U,hU,du,eU⟩ := descend (K := K) hx
  obtain ⟨V,hV,dv,eV⟩ := descend (K := K) hy
  have h₁ := small_section hA D B hmin hU px du (by omega)
  have h₂ := small_section hA D B hmin hV py dv (by omega)
  have hsub : B ⊆ (B.filter fun a => eval a U = 0) ∪ (B.filter fun a => eval a V = 0) := by
    intro a ha
    have hh := eval_lift (L := L) G a
    rw [hz _ ha,map_zero,he,map_mul] at hh
    rcases mul_eq_zero.mp hh with h₀|h₀
    · exact mem_union_left _ (mem_filter.mpr ⟨ha,eU _ h₀⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨ha,eV _ h₀⟩)
  have hbound := hsize.trans (Nat.mul_le_mul_left _ ((card_le_card hsub).trans
    (card_union_le _ _)))
  rw [mul_add,← hdeg,add_mul] at hbound
  exact (Nat.add_lt_add h₁ h₂).not_ge hbound

end
end CapSets

namespace CapSets
noncomputable section
open Green68 MvPolynomial Finset Filter
open scoped Classical
variable {p k : ℕ} [hp : Fact p.Prime]

lemma nonsingular_section {G : MvPolynomial (Fin 2) (ZMod p)}
    {A : Finset (Fin 2 → ZMod p)} (D : ℕ) (B : Finset (Fin 2 → ZMod p))
    (hpos : 0 < G.totalDegree) (hd : G.totalDegree < p)
    (hsize : G.totalDegree*A.card ≤ D*B.card)
    (hmin : ∀ H : MvPolynomial (Fin 2) (ZMod p), H ≠ 0 → 0 < H.totalDegree →
      H.totalDegree < G.totalDegree →
      D * (B.filter fun x => eval x H = 0).card < H.totalDegree * A.card) :
    ∃ (i : Fin 2) (S : Finset (Fin 2 → ZMod p)), S ⊆ B ∧
      A.card ≤ D*S.card ∧ ∀ x ∈ S, eval x (pderiv i G) ≠ 0 := by
  obtain ⟨i,hi⟩ := some_gradient hd hpos
  let H := pderiv i G
  let T := B.filter fun x => eval x H = 0
  let S := B.filter fun x => ¬ eval x H = 0
  refine ⟨i,S,filter_subset _ _,?_,fun _ hx => (mem_filter.mp hx).2⟩
  have hcut : D*T.card ≤ H.totalDegree*A.card := by
    by_cases ht : T.Nonempty
    · obtain ⟨a,ha⟩ := ht
      exact (hmin H hi (pos_degree_of_zero hi (mem_filter.mp ha).2) (degree_drop hi)).le
    rw [not_nonempty_iff_eq_empty.mp ht,card_empty,mul_zero]
    exact Nat.zero_le _
  have hl : (H.totalDegree+1)*A.card ≤ G.totalDegree*A.card :=
    Nat.mul_le_mul_right _ (degree_drop hi)
  have hc : T.card + S.card = B.card :=
    card_filter_add_card_filter_not (s := B) (fun x => eval x H = 0)
  have hm := hl.trans hsize
  rw [← hc,mul_add,add_mul,one_mul] at hm
  omega

lemma smooth_extract {A : Finset (Fin 2 → ZMod p)}
    {F : MvPolynomial (Fin 2) (ZMod p)} (hF : F ≠ 0) (hd : F.totalDegree < p)
    (hA : A.Nonempty) (ha : ∀ x ∈ A, eval x F = 0) :
    ∃ (G : MvPolynomial (Fin 2) (ZMod p)) (i : Fin 2) (B : Finset (Fin 2 → ZMod p)),
      Irreducible G ∧ Irreducible (MvPolynomial.map
        (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) G) ∧
      G.totalDegree ≤ F.totalDegree ∧ B ⊆ A ∧ A.card ≤ F.totalDegree*B.card ∧
      ∀ x ∈ B, eval x G = 0 ∧ eval x (pderiv i G) ≠ 0 := by
  obtain ⟨G,T,hG,hp',ht,hT,hs,hz,hm⟩ := select_degree hF hA ha
  obtain ⟨i,B,hB,hsize,hn⟩ := nonsingular_section _ T hp' (ht.trans_lt hd) hs (by
    convert! hm using 1
    congr!)
  refine ⟨G,i,B,?_,absolute_section _ hA _ T hG hp' hs hz hm,ht,hB.trans hT,hsize,
    fun x hx => ⟨hz x (hB hx),hn x hx⟩⟩
  simpa [MvPolynomial.map_id] using absolute_section (ZMod p) hA _ T hG hp' hs hz hm

end
end CapSets

theorem OMA.solution : OMA.R_Green68_green_68_variants_bounded_intersection_R1_H1_R1.H3 := by
  exact fun _ _ _ _ => CapSets.smooth_extract
