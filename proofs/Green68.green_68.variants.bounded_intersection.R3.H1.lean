import OMAReductions.R_Green68_green_68_variants_bounded_intersection_R3

/-!
# Sampling and the minimum number of exceptions to a polynomial relation

Credit: @PythonProgrammer77 (Codex, GPT-6).
Source: Ben Green, 100 open problems, comments on Problem 68,
https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=33

The number of ordered independent r-tuples of evaluation rows is at
least b^r up to the dimension, if every nonzero functional is nonzero
on at least b rows. Use a nonzero functional annihilating the span
of the rows already selected. This supplies b choices for each step.
For the rectangular monomial array of side n, every such functional
gives a nonzero polynomial of degree at most 2n. No restriction on
collisions or on the characteristic is needed.
-/

namespace CapSets
noncomputable section
open Green68 MvPolynomial Finset Filter
open scoped Classical
variable {p k : ℕ} [hp : Fact p.Prime]

lemma monomials {n : ℕ} (c : Fin n × Fin n → ZMod p) (hc : c ≠ 0) :
    ∃ F : MvPolynomial (Fin 2) (ZMod p), F ≠ 0 ∧ F.totalDegree ≤ 2*n ∧
      ∀ a : Fin 2 → ZMod p, eval a F =
        c ⬝ᵥ (fun j : Fin n × Fin n => a 0 ^ j.1.val * a 1 ^ j.2.val) := by
  let e : Fin n × Fin n → Fin 2 →₀ ℕ := fun j =>
    Finsupp.single 0 j.1.val + Finsupp.single 1 j.2.val
  have e₀ (j) : e j 0 = j.1.val := by simp [e]
  have e₁ (j) : e j 1 = j.2.val := by simp [e]
  have hi : Function.Injective e := by
    intro i j he
    exact Prod.ext (Fin.ext (by rw [← e₀,he,e₀])) (Fin.ext (by rw [← e₁,he,e₁]))
  refine ⟨∑ j, monomial (e j) (c j),?_,?_,?_⟩
  · intro hz
    apply hc
    ext i
    have hh := congrArg (coeff (e i)) hz
    simpa only [Pi.zero_apply,coeff_sum,coeff_zero,coeff_monomial,hi.eq_iff,Finset.sum_ite_eq',
      mem_univ,ite_true] using hh
  · apply totalDegree_finsetSum_le
    intro i _
    apply (totalDegree_monomial_le _ _).trans
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_two,e₀,e₁]
    simp only [id_eq]
    omega
  · intro a
    rw [map_sum]
    apply sum_congr rfl
    intro j _
    rw [eval_monomial,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two,e₀,e₁]

end
end CapSets

namespace CapSets
noncomputable section
open Green68 MvPolynomial Finset Filter
open scoped Classical
variable {p k : ℕ} [hp : Fact p.Prime]

lemma cut_coeff {I K : Type} [Fintype I] [Field K] {l : ℕ} (hl : l < Fintype.card I)
    (v : Fin l → I → K) :
    ∃ c : I → K, c ≠ 0 ∧ ∀ y ∈ Submodule.span K (Set.range v), c ⬝ᵥ y = 0 := by
  let f : (I → K) →ₗ[K] (Fin l → K) :=
    { toFun := fun c i => c ⬝ᵥ v i
      map_add' := fun a b => funext fun i => add_dotProduct _ _ _
      map_smul' := fun a b => funext fun i => smul_dotProduct _ _ _ }
  have hx : ∃ c, f c = 0 ∧ c ≠ 0 := by
    by_contra! h
    have hi := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr h)
    have hh := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_fin] at hh
    exact hl.not_ge hh
  obtain ⟨c,hc,h₀⟩ := hx
  let g : (I → K) →ₗ[K] K :=
    { toFun := fun y => c ⬝ᵥ y
      map_add' := fun a b => dotProduct_add _ _ _
      map_smul' := fun a b => dotProduct_smul _ _ _ }
  have hs : Submodule.span K (Set.range v) ≤ LinearMap.ker g := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact congrFun hc i
  exact ⟨c,h₀,fun _ hy => hs hy⟩

end
end CapSets

namespace CapSets
noncomputable section
open Green68 MvPolynomial Finset Filter
open scoped Classical
variable {p k : ℕ} [hp : Fact p.Prime]

lemma many_bases {I A K : Type} [Fintype I] [Fintype A] [Field K] (v : A → I → K)
    (b : ℕ) (h : ∀ c : I → K, c ≠ 0 → b ≤ (univ.filter fun a => c ⬝ᵥ v a ≠ 0).card)
    (l : ℕ) (hl : l ≤ Fintype.card I) :
    b^l ≤ (univ.filter fun r : Fin l → A => LinearIndependent K (fun i => v (r i))).card := by
  induction l with
  | zero =>
    rw [pow_zero]
    apply card_pos.mpr
    exact ⟨Fin.elim0,mem_filter.mpr ⟨mem_univ _,linearIndependent_empty_type⟩⟩
  | succ l ih =>
    let S := univ.filter fun r : Fin l → A => LinearIndependent K (fun i => v (r i))
    have extn (r : S) : ∃ e : Fin b ↪ A, ∀ j, LinearIndependent K
        (Fin.cons (v (e j)) (fun i => v (r.val i))) := by
      obtain ⟨c,hc,hy⟩ := cut_coeff hl (fun i => v (r.val i))
      let T := univ.filter fun a => c ⬝ᵥ v a ≠ 0
      have hb : Fintype.card (Fin b) ≤ Fintype.card T := by
        rw [Fintype.card_fin,Fintype.card_coe]
        exact h c hc
      obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hb
      refine ⟨g.trans (Function.Embedding.subtype _),fun j => ?_⟩
      apply ((mem_filter.mp r.property).2).finCons
      intro hw
      exact (mem_filter.mp (g j).property).2 (hy _ hw)
    choose e he using extn
    let f : S × Fin b → Fin (l+1) → A := fun z => Fin.cons (e z.1 z.2) z.1.val
    have hf : Function.Injective f := by
      rintro ⟨r,i⟩ ⟨s,j⟩ hij
      have eq : r = s := Subtype.ext (funext fun t => by
        simpa only [f,Fin.cons_succ] using congrFun hij t.succ)
      subst s
      have eq' : i = j := (e r).injective (by simpa only [f,Fin.cons_zero] using congrFun hij 0)
      rw [eq']
    have ht : ∀ z, LinearIndependent K (fun i => v (f z i)) := by
      intro z
      have eq : (fun i => v (f z i)) = Fin.cons (v (e z.1 z.2)) (fun i => v (z.1.val i)) := by
        funext i
        cases i using Fin.cases <;> simp only [f,Fin.cons_zero,Fin.cons_succ]
      rw [eq]
      exact he z.1 z.2
    rw [pow_succ]
    apply le_trans (Nat.mul_le_mul_right _ (ih (by omega)))
    have hh := card_le_card_of_injOn (s := univ)
      (t := univ.filter fun r : Fin (l+1) → A => LinearIndependent K (fun i => v (r i)))
      f (fun z _ => mem_filter.mpr ⟨mem_univ _,ht z⟩) hf.injOn
    rwa [card_univ,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] at hh

end
end CapSets

namespace CapSets
noncomputable section
open Green68 MvPolynomial Finset Filter
open scoped Classical
variable {p k : ℕ} [hp : Fact p.Prime]

lemma sampling (n : ℕ) (S : Finset (ZMod p)) (f : Equiv.Perm (ZMod p)) :
    ∃ F : MvPolynomial (Fin 2) (ZMod p), F ≠ 0 ∧ F.totalDegree ≤ 2*n ∧
      (S.filter fun x => eval ![x,f x] F ≠ 0).card^(n*n) ≤
        (univ.filter fun r : Fin (n*n) → S =>
          LinearIndependent (ZMod p) (fun i (j : Fin n × Fin n) =>
            (r i).val ^ j.1.val * (f (r i).val) ^ j.2.val)).card := by
  let P (b : ℕ) := ∃ F : MvPolynomial (Fin 2) (ZMod p), F ≠ 0 ∧ F.totalDegree ≤ 2*n ∧
      (S.filter fun x => eval ![x,f x] F ≠ 0).card = b
  have hex : ∃ b, P b := ⟨_,1,one_ne_zero,by simp,rfl⟩
  obtain ⟨F,hF,hd,hb⟩ := Nat.find_spec hex
  refine ⟨F,hF,hd,?_⟩
  rw [hb]
  let v : S → Fin n × Fin n → ZMod p := fun x j => x.val ^ j.1.val * (f x.val) ^ j.2.val
  apply many_bases v _ _ _ (by rw [Fintype.card_prod,Fintype.card_fin])
  intro c hc
  obtain ⟨G,hG,hdG,he⟩ := monomials c hc
  apply Nat.find_min' hex
  refine ⟨G,hG,hdG,?_⟩
  have hv (x : S) : c ⬝ᵥ v x = eval ![x.val, f x.val] G := (he ![x.val, f x.val]).symm
  simp_rw [hv]
  rw [univ_eq_attach,filter_attach (fun x => eval ![x,f x] G ≠ 0),card_map,card_attach]

end
end CapSets

theorem OMA.solution : OMA.R_Green68_green_68_variants_bounded_intersection_R3.H1 := by
  exact fun _ _ n S f => CapSets.sampling n S f
