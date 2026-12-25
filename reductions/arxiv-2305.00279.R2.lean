import OMAStatements.S_arxiv_2305_00279

-- Credit: @SirMacke

/-!
# Reduction of Conjecture 1 on integral transposition Cayley graphs to prime graphs

Reduction of `OMA.S_arxiv_2305_00279.main` (arXiv:2305.00279, Conjecture 1).

A set `M` of vertices is a module of `G` when every vertex outside `M` is adjacent to all of `M`
or to none of it. Proved here (`module_int`): if `G` is integral and `M` is a module, then the
graph of the edges inside `M` and the graph of the remaining edges are both integral. The
transposition sum splits as `X + B` with `X` the part inside `M`, and `B` commutes with every
transposition inside `M`. On an eigenspace of `B` with eigenvalue `r` the trace of `X` is an
integer and all its eigenvalues lie in `ℤ - r`, so `r` is rational, hence an integer.

The complement of an integral graph is integral (`compl_int`), and a connected integral graph with
connected complement has no cut vertex (`two_conn`, using the cut-vertex proofs of @pankajarm).

By induction over modules the necessity direction is left only for graphs such that the graph and
its complement are connected and have no cut vertex, and every proper module is independent:
* `H1`: such graphs without nontrivial modules (prime graphs);
* `H2`: such graphs with a pair of false twins (proper blow-ups of prime graphs).
* `H3` is the sufficiency direction for all `n > 0`.

The module splitting was suggested, with a representation-theoretic argument and numerical checks,
in a note of @Harry-Jing on this problem (2026-12-24).
-/

namespace OMA.R_arxiv_2305_00279_R2

open OMA.S_arxiv_2305_00279
open scoped Classical
open Module

/-- Prime graphs: only trivial modules, and both the graph and its complement are connected
and stay connected when a vertex is deleted. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ G : OMA.S_arxiv_2305_00279.Graph n, G.Connected → Gᶜ.Connected →
    (∀ v, (G.induce {v}ᶜ).Connected) → (∀ v, (Gᶜ.induce {v}ᶜ).Connected) →
    (∀ M : Set (Fin n), (∀ a ∈ M, ∀ b ∈ M, ∀ w, w ∉ M → (G.Adj a w ↔ G.Adj b w)) →
      M.Subsingleton ∨ M = Set.univ) →
    ¬ OMA.S_arxiv_2305_00279.IntegralCayley G

/-- Proper blow-ups of prime graphs under the same connectivity condition: every proper
module is independent and there are false twins. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ G : OMA.S_arxiv_2305_00279.Graph n, G.Connected → Gᶜ.Connected →
    (∀ v, (G.induce {v}ᶜ).Connected) → (∀ v, (Gᶜ.induce {v}ᶜ).Connected) →
    (∀ M : Set (Fin n), (∀ a ∈ M, ∀ b ∈ M, ∀ w, w ∉ M → (G.Adj a w ↔ G.Adj b w)) →
      M ≠ Set.univ → ∀ a ∈ M, ∀ b ∈ M, ¬ G.Adj a b) →
    (∃ u v, u ≠ v ∧ ∀ w, G.Adj u w ↔ G.Adj v w) →
    ¬ OMA.S_arxiv_2305_00279.IntegralCayley G

/-- Sufficiency: generalized complete multipartite graphs are integral. -/
def H3 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ G : OMA.S_arxiv_2305_00279.Graph n,
    (∃ depth : ℕ, OMA.S_arxiv_2305_00279.GeneralizedAtMost depth Set.univ G) →
    OMA.S_arxiv_2305_00279.IntegralCayley G

/-- trace of an involution on a finite-dimensional complex space is an integer -/
theorem trace_invol {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (s : End ℂ V) (hs : s * s = 1) : ∃ k : ℤ, LinearMap.trace ℂ V s = k := by
  let e : End ℂ V := (1/2 : ℂ) • (1 + s)
  have he : IsIdempotentElem e := by
    change e * e = e
    simp only [e, smul_mul_smul_comm, mul_add, add_mul, hs, one_mul, mul_one]
    module
  have h := (LinearMap.IsProj.trace (LinearMap.IsIdempotentElem.isProj_range e he))
  have hse : s = (2 : ℂ) • e - 1 := by simp only [e]; module
  refine ⟨2 * (finrank ℂ (LinearMap.range e) : ℤ) - finrank ℂ V, ?_⟩
  rw [hse, map_sub, map_smul, h, LinearMap.trace_one]
  push_cast; simp

theorem int_of_rat {r : ℚ} (hr : IsIntegral ℤ (r : ℂ)) : ∃ k : ℤ, (r : ℂ) = k := by
  have h : IsIntegral ℤ r := by
    have : IsIntegral ℤ (algebraMap ℚ ℂ r) := by simpa using hr
    exact (isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective).mp this
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  exact ⟨k, by rw [← hk]; simp⟩

theorem module_key {V κ : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (K : Finset κ) (s : κ → End ℂ V) (B : End ℂ V)
    (hs : ∀ e ∈ K, s e * s e = 1) (hc : ∀ e ∈ K, Commute B (s e))
    (hB : ∀ r, B.HasEigenvalue r → IsIntegral ℤ r)
    (hA : ∀ r, (∑ e ∈ K, s e + B).HasEigenvalue r → ∃ k : ℤ, r = k) :
    (∀ r, B.HasEigenvalue r → ∃ k : ℤ, r = k) ∧
    (∀ r, (∑ e ∈ K, s e).HasEigenvalue r → ∃ k : ℤ, r = k) := by
  have hcX : Commute B (∑ e ∈ K, s e) := Commute.sum_right _ _ _ hc
  have first : ∀ r, B.HasEigenvalue r → ∃ k : ℤ, r = k := by
    intro r hr
    let E := B.eigenspace r
    have maps : ∀ g : End ℂ V, Commute B g → ∀ x ∈ E, g x ∈ E := by
      intro g hg x hx
      have hx' : B x = r • x := End.mem_eigenspace_iff.mp hx
      apply End.mem_eigenspace_iff.mpr
      have := LinearMap.congr_fun hg.eq x
      simp only [Module.End.mul_apply] at this
      rw [this, hx', map_smul]
    have : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr hr
    let X : End ℂ E := (∑ e ∈ K, s e).restrict (maps _ hcX)
    -- the trace is an integer
    have htr : ∃ m : ℤ, LinearMap.trace ℂ E X = m := by
      have hX : X = ∑ e ∈ K.attach, (s e.1).restrict (maps _ (hc e.1 e.2)) := by
        ext x
        simp only [X, LinearMap.coe_restrict_apply, LinearMap.sum_apply, Submodule.coe_sum]
        rw [Finset.sum_attach K (fun e => s e x)]
      have hz : ∀ e : K, ∃ k : ℤ,
          LinearMap.trace ℂ E ((s e.1).restrict (maps _ (hc e.1 e.2))) = k := by
        intro e
        apply trace_invol
        ext x
        have := LinearMap.congr_fun (hs e.1 e.2) x
        simpa using this
      choose k hk using hz
      refine ⟨∑ e ∈ K.attach, k e, ?_⟩
      rw [hX, map_sum]
      push_cast
      exact Finset.sum_congr rfl fun e _ => hk e
    have hroot : ∀ z ∈ X.charpoly.roots, ∃ k : ℤ, z + r = k := by
      intro z hz
      have hz' : X.HasEigenvalue z := (End.hasEigenvalue_iff_isRoot_charpoly X z).mpr
        (Polynomial.isRoot_of_mem_roots hz)
      obtain ⟨x, hx⟩ := hz'.exists_hasEigenvector
      apply hA
      apply End.hasEigenvalue_of_hasEigenvector (x := (x : V))
      refine ⟨End.mem_eigenspace_iff.mpr ?_, fun h => hx.2 (Subtype.ext h)⟩
      have h1 : (∑ e ∈ K, s e) (x : V) = z • (x : V) := congrArg Subtype.val hx.apply_eq_smul
      have h2 : B (x : V) = r • (x : V) := End.mem_eigenspace_iff.mp x.2
      rw [LinearMap.add_apply, h1, h2, add_smul]
    have hsum : ∀ S : Multiset ℂ, (∀ z ∈ S, ∃ k : ℤ, z + r = k) →
        ∃ k : ℤ, S.sum + Multiset.card S * r = k := by
      intro S
      induction S using Multiset.induction_on with
      | empty => intro _; exact ⟨0, by simp⟩
      | cons a S ih =>
        intro h
        obtain ⟨k, hk⟩ := ih fun z hz => h z (Multiset.mem_cons_of_mem hz)
        obtain ⟨l, hl⟩ := h a (Multiset.mem_cons_self a S)
        refine ⟨l + k, ?_⟩
        push_cast
        rw [← hk, ← hl, Multiset.sum_cons, Multiset.card_cons]
        push_cast; ring
    obtain ⟨k, hk⟩ := hsum _ hroot
    obtain ⟨m, hm⟩ := htr
    have hsp : X.charpoly.Splits := IsAlgClosed.splits _
    have hcard : Multiset.card X.charpoly.roots = finrank ℂ E := by
      rw [← hsp.natDegree_eq_card_roots, LinearMap.charpoly_natDegree]
    rw [← End.trace_eq_sum_roots_charpoly_of_splits hsp, hm, hcard] at hk
    have hd : (finrank ℂ E : ℂ) ≠ 0 := by
      exact_mod_cast (Module.finrank_pos (R := ℂ) (M := E)).ne'
    have hrr : r = (((k - m : ℤ) : ℚ) / (finrank ℂ E : ℚ) : ℚ) := by
      push_cast
      rw [eq_div_iff hd, ← hk]; ring
    have := hB r hr
    rw [hrr] at this ⊢
    exact int_of_rat this
  refine ⟨first, ?_⟩
  intro z hz
  let E := (∑ e ∈ K, s e).eigenspace z
  have : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr hz
  have maps : ∀ x ∈ E, B x ∈ E := by
    intro x hx
    have hx' := End.mem_eigenspace_iff.mp hx
    apply End.mem_eigenspace_iff.mpr
    have := LinearMap.congr_fun hcX.eq x
    simp only [Module.End.mul_apply] at this
    rw [← this, hx', map_smul]
  obtain ⟨r, hr⟩ := End.exists_eigenvalue (B.restrict maps)
  obtain ⟨x, hx⟩ := hr.exists_hasEigenvector
  have hx0 : (x : V) ≠ 0 := fun h => hx.2 (Subtype.ext h)
  have h1 : B (x : V) = r • (x : V) := congrArg Subtype.val hx.apply_eq_smul
  have h2 : (∑ e ∈ K, s e) (x : V) = z • (x : V) := End.mem_eigenspace_iff.mp x.2
  obtain ⟨k, hk⟩ := first r (End.hasEigenvalue_of_hasEigenvector
    (x := (x : V)) ⟨End.mem_eigenspace_iff.mpr h1, hx0⟩)
  obtain ⟨l, hl⟩ := hA (z + r) (End.hasEigenvalue_of_hasEigenvector (x := (x : V))
    ⟨End.mem_eigenspace_iff.mpr (by rw [LinearMap.add_apply, h1, h2, add_smul]), hx0⟩)
  exact ⟨l - k, by push_cast; rw [← hl, ← hk]; ring⟩

theorem swap_pair {α : Type*} [DecidableEq α] {u v a b : α} (huv : u ≠ v)
    (h : Equiv.swap u v = Equiv.swap a b) : (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
  have hu : Equiv.swap a b u = v := by rw [← h, Equiv.swap_apply_left]
  rw [Equiv.swap_apply_def] at hu
  split_ifs at hu with h1 h2
  · exact Or.inl ⟨h1, hu.symm⟩
  · exact Or.inr ⟨h2, hu.symm⟩
  · exact absurd hu huv

theorem lin_eq {n : ℕ} (G : Graph n) :
    Matrix.toLin' (cayleyMatrix G) =
      ∑ s ∈ Finset.univ.filter (fun s : Equiv.Perm (Fin n) =>
        ∃ u v, G.Adj u v ∧ s = Equiv.swap u v),
        (LinearMap.funLeft ℂ ℂ (fun p : Equiv.Perm (Fin n) => p * s)) := by
  apply LinearMap.ext
  intro f
  funext p
  rw [Matrix.toLin'_apply, LinearMap.sum_apply, Finset.sum_apply]
  simp only [Matrix.mulVec, dotProduct, cayleyMatrix, LinearMap.funLeft_apply, ite_mul,
    one_mul, zero_mul]
  rw [Finset.sum_filter]
  symm
  apply Fintype.sum_equiv (Equiv.mulLeft p)
  intro s
  simp only [Equiv.coe_mulLeft, mul_right_inj]

theorem integral_iff {n : ℕ} (G : Graph n) : IntegralCayley G ↔
    ∀ r, End.HasEigenvalue (Matrix.toLin' (cayleyMatrix G)) r → ∃ k : ℤ, r = k := by
  unfold IntegralCayley
  simp only [End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']

theorem eig_integral {n : ℕ} (G : Graph n) (r : ℂ)
    (h : End.HasEigenvalue (Matrix.toLin' (cayleyMatrix G)) r) : IsIntegral ℤ r := by
  rw [End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin'] at h
  let A : Matrix (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)) ℤ :=
    fun p q => if ∃ u v : Fin n, G.Adj u v ∧ q = p * Equiv.swap u v then 1 else 0
  have hA : cayleyMatrix G = A.map (Int.castRingHom ℂ) := by
    ext p q
    change cayleyMatrix G p q = ((A p q : ℤ) : ℂ)
    simp only [cayleyMatrix, A]
    split_ifs <;> simp
  refine ⟨A.charpoly, A.charpoly_monic, ?_⟩
  rw [hA, Matrix.charpoly_map, Polynomial.IsRoot, Polynomial.eval_map] at h
  exact h

/-- Restricting to a module, and deleting the edges inside it, both keep integrality. -/
theorem module_int {n : ℕ} (G GM GR : Graph n) (M : Set (Fin n))
    (hmod : ∀ a ∈ M, ∀ b ∈ M, ∀ w, w ∉ M → (G.Adj a w ↔ G.Adj b w))
    (hM : ∀ u v, GM.Adj u v ↔ G.Adj u v ∧ u ∈ M ∧ v ∈ M)
    (hR : ∀ u v, GR.Adj u v ↔ G.Adj u v ∧ ¬ (u ∈ M ∧ v ∈ M))
    (hG : IntegralCayley G) : IntegralCayley GM ∧ IntegralCayley GR := by
  have hsum : Matrix.toLin' (cayleyMatrix G) =
      ∑ s ∈ Finset.univ.filter (fun s : Equiv.Perm (Fin n) =>
        ∃ u v, GM.Adj u v ∧ s = Equiv.swap u v),
        (LinearMap.funLeft ℂ ℂ (fun p : Equiv.Perm (Fin n) => p * s)) +
      Matrix.toLin' (cayleyMatrix GR) := by
    rw [lin_eq G, lin_eq GR, ← Finset.sum_union]
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro ⟨u, v, h, rfl⟩
        by_cases hh : u ∈ M ∧ v ∈ M
        · exact Or.inl ⟨u, v, (hM u v).2 ⟨h, hh⟩, rfl⟩
        · exact Or.inr ⟨u, v, (hR u v).2 ⟨h, hh⟩, rfl⟩
      · rintro (⟨u, v, h, rfl⟩ | ⟨u, v, h, rfl⟩)
        · exact ⟨u, v, ((hM u v).1 h).1, rfl⟩
        · exact ⟨u, v, ((hR u v).1 h).1, rfl⟩
    · rw [Finset.disjoint_left]
      intro s hs ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ht
      obtain ⟨u, v, h, rfl⟩ := hs
      obtain ⟨a, b, h', e⟩ := ht
      have h1 := (hM u v).1 h
      have h2 := (hR a b).1 h'
      rcases swap_pair h1.1.ne e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h2.2 h1.2
      · exact h2.2 h1.2.symm
  have key := module_key (Finset.univ.filter (fun s : Equiv.Perm (Fin n) =>
        ∃ u v, GM.Adj u v ∧ s = Equiv.swap u v))
    (fun s => LinearMap.funLeft ℂ ℂ (fun p : Equiv.Perm (Fin n) => p * s))
    (Matrix.toLin' (cayleyMatrix GR)) ?_ ?_ (eig_integral GR) ?_
  · rw [← lin_eq GM] at key
    exact ⟨(integral_iff GM).2 key.2, (integral_iff GR).2 key.1⟩
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    obtain ⟨u, v, -, rfl⟩ := hs
    apply LinearMap.ext
    intro f
    funext p
    simp [LinearMap.funLeft_apply, mul_assoc]
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    obtain ⟨a, b, hab, rfl⟩ := hs
    have hab' := (hM a b).1 hab
    have mem : ∀ x, Equiv.swap a b x ∈ M ↔ x ∈ M := by
      intro x
      rw [Equiv.swap_apply_def]
      split_ifs with h1 h2
      · subst h1; exact ⟨fun _ => hab'.2.1, fun _ => hab'.2.2⟩
      · subst h2; exact ⟨fun _ => hab'.2.2, fun _ => hab'.2.1⟩
      · rfl
    have fix : ∀ x, x ∉ M → Equiv.swap a b x = x := fun x hx =>
      Equiv.swap_apply_of_ne_of_ne (fun h => hx (h ▸ hab'.2.1)) (fun h => hx (h ▸ hab'.2.2))
    have inv : ∀ u v, GR.Adj u v → GR.Adj (Equiv.swap a b u) (Equiv.swap a b v) := by
      intro u v h
      have h' := (hR u v).1 h
      rw [hR, mem, mem]
      refine ⟨?_, h'.2⟩
      by_cases hu : u ∈ M
      · have hv : v ∉ M := fun hv => h'.2 ⟨hu, hv⟩
        rw [fix v hv]
        exact (hmod u hu _ ((mem u).2 hu) v hv).1 h'.1
      · rw [fix u hu]
        by_cases hv : v ∈ M
        · exact ((hmod v hv _ ((mem v).2 hv) u hu).1 h'.1.symm).symm
        · rw [fix v hv]; exact h'.1
    rw [lin_eq GR]
    change _ * _ = _ * _
    rw [Finset.sum_mul, Finset.mul_sum]
    have conj : ∀ x y : Fin n, Equiv.swap a b * Equiv.swap x y * (Equiv.swap a b)⁻¹ =
        Equiv.swap (Equiv.swap a b x) (Equiv.swap a b y) := fun x y =>
      (Equiv.swap_apply_apply (Equiv.swap a b) x y).symm
    have maps : ∀ t ∈ Finset.univ.filter (fun s : Equiv.Perm (Fin n) =>
        ∃ u v, GR.Adj u v ∧ s = Equiv.swap u v),
        Equiv.swap a b * t * (Equiv.swap a b)⁻¹ ∈
          Finset.univ.filter (fun s : Equiv.Perm (Fin n) =>
            ∃ u v, GR.Adj u v ∧ s = Equiv.swap u v) := by
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      obtain ⟨u, v, h, rfl⟩ := ht
      exact ⟨_, _, inv u v h, conj u v⟩
    refine Finset.sum_bij' (fun t _ => Equiv.swap a b * t * (Equiv.swap a b)⁻¹)
      (fun t _ => Equiv.swap a b * t * (Equiv.swap a b)⁻¹) maps maps ?_ ?_ ?_
    · intro t _; simp [mul_assoc]
    · intro t _; simp [mul_assoc]
    · intro t _
      apply LinearMap.ext
      intro f
      funext p
      simp [LinearMap.funLeft_apply, mul_assoc]
  · rw [← hsum]
    exact (integral_iff G).1 hG

/-- Integrality passes to the graph seen through an embedding that covers all edges. -/
theorem transfer {n m : ℕ} (φ : Fin m ↪ Fin n) (G : Graph n) (G' : Graph m)
    (h1 : ∀ a b, G'.Adj a b ↔ G.Adj (φ a) (φ b))
    (h2 : ∀ u v, G.Adj u v → u ∈ Set.range φ)
    (hG : IntegralCayley G) : IntegralCayley G' := by
  let ψ : Fin m ≃ {x // x ∈ Set.range φ} := Equiv.ofInjective φ φ.injective
  have hψ : ∀ c, ((ψ c : {x // x ∈ Set.range φ}) : Fin n) = φ c := fun c => rfl
  let ι := Equiv.Perm.extendDomainHom ψ
  have hι : Function.Injective ι := Equiv.Perm.extendDomainHom_injective ψ
  have hsw : ∀ a b, ι (Equiv.swap a b) = Equiv.swap (φ a) (φ b) := by
    intro a b
    apply Equiv.ext
    intro x
    change (Equiv.swap a b).extendDomain ψ x = _
    by_cases hx : x ∈ Set.range φ
    · obtain ⟨c, rfl⟩ := hx
      have := Equiv.Perm.extendDomain_apply_image (Equiv.swap a b) ψ c
      rw [hψ, hψ] at this
      rw [this, φ.injective.swap_apply]
    · rw [Equiv.Perm.extendDomain_apply_not_subtype _ _ hx, Equiv.swap_apply_of_ne_of_ne]
      · exact fun h => hx ⟨a, h.symm⟩
      · exact fun h => hx ⟨b, h.symm⟩
  have hK : Finset.univ.filter (fun s : Equiv.Perm (Fin n) =>
        ∃ u v, G.Adj u v ∧ s = Equiv.swap u v) =
      (Finset.univ.filter (fun s : Equiv.Perm (Fin m) =>
        ∃ u v, G'.Adj u v ∧ s = Equiv.swap u v)).image ι := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨u, v, h, rfl⟩
      obtain ⟨a, rfl⟩ := h2 u v h
      obtain ⟨b, rfl⟩ := h2 v _ h.symm
      exact ⟨Equiv.swap a b, ⟨a, b, (h1 a b).2 h, rfl⟩, hsw a b⟩
    · rintro ⟨t, ⟨a, b, h, rfl⟩, rfl⟩
      exact ⟨φ a, φ b, (h1 a b).1 h, hsw a b⟩
  rw [integral_iff] at hG ⊢
  intro z hz
  obtain ⟨f, hf⟩ := hz.exists_hasEigenvector
  have hf1 : ∀ p, ∑ s ∈ Finset.univ.filter (fun s : Equiv.Perm (Fin m) =>
        ∃ u v, G'.Adj u v ∧ s = Equiv.swap u v), f (p * s) = z * f p := by
    intro p
    have := congrFun hf.apply_eq_smul p
    rw [lin_eq, LinearMap.sum_apply, Finset.sum_apply] at this
    simpa [LinearMap.funLeft_apply] using this
  apply hG z
  let F : Equiv.Perm (Fin n) → ℂ := Function.extend ι f 0
  apply End.hasEigenvalue_of_hasEigenvector (x := F)
  refine ⟨End.mem_eigenspace_iff.mpr ?_, ?_⟩
  · funext P
    rw [lin_eq, LinearMap.sum_apply, Finset.sum_apply, hK,
      Finset.sum_image (fun _ _ _ _ h => hι h)]
    simp only [LinearMap.funLeft_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hP : ∃ p, ι p = P
    · obtain ⟨p, rfl⟩ := hP
      simp only [F, ← map_mul, hι.extend_apply]
      exact hf1 p
    · have hP' : ∀ s, ¬ ∃ p, ι p = P * ι s := by
        rintro s ⟨p, hp⟩
        exact hP ⟨p * s⁻¹, by rw [map_mul, hp, map_inv, mul_inv_cancel_right]⟩
      simp only [F]
      rw [Function.extend_apply' _ _ _ hP]
      simp only [Function.extend_apply' _ _ _ (hP' _), Pi.zero_apply, Finset.sum_const_zero,
        mul_zero]
  · intro h
    apply hf.2
    funext p
    have e : F (ι p) = 0 := congrFun h (ι p)
    rw [show F (ι p) = f p from hι.extend_apply f 0 p] at e
    exact e

theorem fin2 : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide

theorem gen_empty {n : ℕ} (d : ℕ) (S : Set (Fin n)) (G : Graph n)
    (h : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) : GeneralizedAtMost d S G := by
  induction d with
  | zero => exact ⟨0, fun _ => 0, fun u hu v hv => by simp [h u hu v hv]⟩
  | succ d ih => exact Or.inl ih

theorem gen_mono {n : ℕ} {d e : ℕ} (hde : d ≤ e) {S : Set (Fin n)} {G : Graph n}
    (h : GeneralizedAtMost d S G) : GeneralizedAtMost e S G := by
  induction hde with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem gen_congr {n : ℕ} (d : ℕ) (S : Set (Fin n)) (G H : Graph n)
    (e : ∀ u ∈ S, ∀ v ∈ S, (G.Adj u v ↔ H.Adj u v))
    (h : GeneralizedAtMost d S G) : GeneralizedAtMost d S H := by
  induction d with
  | zero =>
    obtain ⟨m, part, hp⟩ := h
    exact ⟨m, part, fun u hu v hv => (e u hu v hv).symm.trans (hp u hu v hv)⟩
  | succ d ih =>
    rcases h with h | ⟨m, hm, part, K, h1, h2, h3, h4⟩
    · exact Or.inl (ih h)
    · refine Or.inr ⟨m, hm, part, K, h1, h2, fun u hu => (h3 u hu).trans ?_,
        fun u hu v hv => (e u hu v hv).symm.trans (h4 u hu v hv)⟩
      exact ⟨fun ⟨v, hv, h⟩ => ⟨v, hv, (e u hu v hv).1 h⟩,
        fun ⟨v, hv, h⟩ => ⟨v, hv, (e u hu v hv).2 h⟩⟩

theorem gen_union {n d : ℕ} (S A B : Set (Fin n)) (G : Graph n)
    (hS : ∀ x, x ∈ S ↔ x ∈ A ∨ x ∈ B) (hd : ∀ x, x ∈ A → x ∉ B)
    (hc : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    (hA : GeneralizedAtMost d A G) (hB : GeneralizedAtMost d B G) :
    GeneralizedAtMost (d + 1) S G := by
  refine Or.inr ⟨2, le_rfl, fun u => if ∃ v ∈ S, G.Adj u v then some 0 else none,
    fun i => if i = 0 then G else ⊥, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i = 0
    · simp only [hi, if_true]
      refine ⟨1, fun u => if u ∈ A then 0 else 1, ?_, ?_⟩
      · intro u hu v hv huv
        have hu' := (hS u).1 hu
        have hv' := (hS v).1 hv
        by_cases h1 : u ∈ A <;> by_cases h2 : v ∈ A
        · simp [h1, h2]
        · exact absurd huv (hc u h1 v (hv'.resolve_left h2))
        · exact absurd huv.symm (hc v h2 u (hu'.resolve_left h1))
        · simp [h1, h2]
      · intro j
        by_cases hj : j = 0
        · convert hA using 1
          ext x
          by_cases hx : x ∈ A <;> simp [hx, hj, hS]
        · have hj1 : j = 1 := (fin2 j).resolve_left hj
          convert hB using 1
          ext x
          by_cases hx : x ∈ A <;> simp [hx, hj1, hS]
          exact hd x hx
    · simp only [hi, if_false]
      exact ⟨0, fun _ => 0, fun u _ v _ h => absurd h (by simp),
        fun _ => gen_empty _ _ _ (by simp)⟩
  · intro i u hu v hv h
    by_cases hi : i = 0
    · simp only [hi, if_true] at h ⊢
      rw [if_pos ⟨v, hv, h⟩, if_pos ⟨u, hu, h.symm⟩]
      exact ⟨rfl, rfl⟩
    · simp [hi] at h
  · intro u _
    by_cases h : ∃ v ∈ S, G.Adj u v <;> simp only [h, if_true, if_false] <;> simp
  · intro u hu v hv
    constructor
    · intro h; exact Or.inl ⟨0, by simpa using h⟩
    · rintro (⟨i, h⟩ | ⟨i, j, hij, h1, h2⟩)
      · by_cases hi : i = 0
        · simpa [hi] using h
        · simp [hi] at h
      · dsimp only at h1 h2
        split_ifs at h1 h2
        exact absurd ((Option.some.inj h1).symm.trans (Option.some.inj h2)) hij

theorem gen_join {n d : ℕ} (S A B : Set (Fin n)) (G : Graph n)
    (hS : ∀ x, x ∈ S ↔ x ∈ A ∨ x ∈ B) (hd : ∀ x, x ∈ A → x ∉ B)
    (hne : A.Nonempty) (hne' : B.Nonempty)
    (hc : ∀ u ∈ A, ∀ v ∈ B, G.Adj u v)
    (hA : GeneralizedAtMost d A G) (hB : GeneralizedAtMost d B G) :
    GeneralizedAtMost (d + 1) S G := by
  let part : Fin n → Option (Fin 2) := fun u => if u ∈ A then some 0 else some 1
  have p0 : ∀ u, part u = some 0 ↔ u ∈ A := by
    intro u; by_cases h : u ∈ A <;> simp [part, h]
  have p1 : ∀ u, part u = some 1 ↔ u ∉ A := by
    intro u; by_cases h : u ∈ A <;> simp [part, h]
  let H : Fin 2 → Graph n := fun i =>
    { Adj := fun u v => G.Adj u v ∧ part u = some i ∧ part v = some i
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have hH : ∀ i u v, (H i).Adj u v ↔ G.Adj u v ∧ part u = some i ∧ part v = some i :=
    fun _ _ _ => Iff.rfl
  refine Or.inr ⟨2, le_rfl, part, H, ?_, fun i u _ v _ h => h.2, ?_, ?_⟩
  · intro i
    refine ⟨1, fun u => if part u = some i then 0 else 1, ?_, ?_⟩
    · intro u _ v _ h
      have := (hH i u v).1 h
      simp [this.2.1, this.2.2]
    · intro j
      by_cases hj : j = 0
      · have hs : ∀ u, u ∈ {u | u ∈ S ∧ (if part u = some i then (0 : Fin 2) else 1) = j} ↔
            u ∈ S ∧ part u = some i := by
          intro u
          by_cases h : part u = some i <;> simp [h, hj]
        have hgen : GeneralizedAtMost d {u | u ∈ S ∧ part u = some i} G := by
          have hi : i = 0 ∨ i = 1 := fin2 i
          rcases hi with rfl | rfl
          · have : {u | u ∈ S ∧ part u = some 0} = A := by
              ext x
              simp only [Set.mem_ofPred_eq, p0, hS]
              tauto
            exact this ▸ hA
          · have : {u | u ∈ S ∧ part u = some 1} = B := by
              ext x
              have := hd x
              simp only [Set.mem_ofPred_eq, p1, hS]
              tauto
            exact this ▸ hB
        have he : {u | u ∈ S ∧ (if part u = some i then (0 : Fin 2) else 1) = j} =
            {u | u ∈ S ∧ part u = some i} := Set.ext hs
        rw [show ({u ∈ S | (fun u => if part u = some i then (0 : Fin 2) else 1) u = j}) =
            {u | u ∈ S ∧ part u = some i} from he]
        exact gen_congr d _ G (H i) (fun u hu v hv => by
          rw [hH]; exact ⟨fun h => ⟨h, hu.2, hv.2⟩, fun h => h.1⟩) hgen
      · apply gen_empty
        intro u hu v _ h
        have h1 := ((hH i u v).1 h).2.1
        have h2 := hu.2
        simp only [h1, if_true] at h2
        exact hj h2.symm
  · intro u hu
    have hsome : (part u).isSome = true := by
      by_cases h : u ∈ A <;> simp [part, h]
    refine ⟨fun _ => ?_, fun _ => hsome⟩
    by_cases h : u ∈ A
    · obtain ⟨b, hb⟩ := hne'
      exact ⟨b, (hS b).2 (Or.inr hb), hc u h b hb⟩
    · obtain ⟨a, ha⟩ := hne
      exact ⟨a, (hS a).2 (Or.inl ha), (hc a ha u (((hS u).1 hu).resolve_left h)).symm⟩
  · intro u hu v hv
    have hu' := (hS u).1 hu
    have hv' := (hS v).1 hv
    constructor
    · intro h
      by_cases h1 : u ∈ A <;> by_cases h2 : v ∈ A
      · exact Or.inl ⟨0, h, (p0 u).2 h1, (p0 v).2 h2⟩
      · exact Or.inr ⟨0, 1, by decide, (p0 u).2 h1, (p1 v).2 h2⟩
      · exact Or.inr ⟨1, 0, by decide, (p1 u).2 h1, (p0 v).2 h2⟩
      · exact Or.inl ⟨1, h, (p1 u).2 h1, (p1 v).2 h2⟩
    · rintro (⟨i, h⟩ | ⟨i, j, hij, h1, h2⟩)
      · exact h.1
      · have hi : i = 0 ∨ i = 1 := fin2 i
        have hj : j = 0 ∨ j = 1 := fin2 j
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
        · exact absurd rfl hij
        · exact hc u ((p0 u).1 h1) v (hv'.resolve_left ((p1 v).1 h2))
        · exact (hc v ((p0 v).1 h2) u (hu'.resolve_left ((p1 u).1 h1))).symm
        · exact absurd rfl hij

section CutVertex
open scoped Matrix ComplexOrder

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-2305.00279.R1.H2.R1.H1.lean (via LTS Wiki)
-- Credit: @pankajarm
section
open Matrix
theorem integral_gap (d k : ℤ) :
    0 ≤ ((d : ℂ) - k) * ((d : ℂ) - k) - ((d : ℂ) - k) := by
  have h : 0 ≤ (d - k) * (d - k) - (d - k) := by
    have hm : d - k ≤ 0 ∨ 1 ≤ d - k := by omega
    rcases hm with h | h
    · nlinarith
    · nlinarith
  simpa only [Int.cast_sub, Int.cast_mul] using (Int.cast_nonneg (R := ℂ) h)

theorem gap_psd {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (ha : A.IsHermitian)
    (hs : ∀ z : ℂ, A.charpoly.IsRoot z → ∃ k : ℤ, z = (k : ℂ)) (d : ℕ) :
    let B := (d : ℂ) • (1 : Matrix ι ι ℂ) - A
    (B * B - B).PosSemidef := by
  intro B
  let E : ι → ℂ := RCLike.ofReal ∘ ha.eigenvalues
  let D : ι → ℂ := fun i => (d : ℂ) - E i
  have hD : (diagonal D * diagonal D - diagonal D).PosSemidef := by
    rw [diagonal_mul_diagonal', diagonal_sub]
    apply PosSemidef.diagonal
    intro i
    have hi : E i ∈ A.charpoly.roots := by
      rw [ha.roots_charpoly_eq_eigenvalues]
      exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
    obtain ⟨k, hk⟩ := hs (E i) (Polynomial.isRoot_of_mem_roots hi)
    change 0 ≤ D i * D i - D i
    unfold D
    rw [hk]
    simpa only [Int.cast_natCast] using integral_gap d k
  let U := Unitary.conjStarAlgAut ℂ _ ha.eigenvectorUnitary
  have hB : B = U (diagonal D) := by
    have hdiag : diagonal D = (d : ℂ) • (1 : Matrix ι ι ℂ) - diagonal E := by
      rw [← diagonal_one, ← diagonal_smul, diagonal_sub]
      simp [D]
    rw [hdiag, map_sub, map_smul, map_one]
    exact congrArg ((d : ℂ) • (1 : Matrix ι ι ℂ) - ·) ha.spectral_theorem
  rw [hB, ← map_mul, ← map_sub]
  unfold U
  rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
  exact hD.mul_mul_conjTranspose_same _

theorem rigidity : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ), A.IsHermitian →
    (∀ z : ℂ, A.charpoly.IsRoot z → ∃ k : ℤ, z = (k : ℂ)) →
    ∀ (d : ℕ) (f : ι → ℂ), let t := (d : ℂ) • f - A *ᵥ f
    (∀ i, t i = 0 ∨ t i = f i) → (d : ℂ) • t - A *ᵥ t = t := by
  intro ι _ _ A ha hs d f t ht
  let B := (d : ℂ) • (1 : Matrix ι ι ℂ) - A
  have hB : B.IsHermitian := by
    exact (isHermitian_one.smul (show IsSelfAdjoint (d : ℂ) by simp [IsSelfAdjoint])).sub ha
  have hb : B *ᵥ f = t := by simp only [B, t, sub_mulVec, smul_mulVec, one_mulVec]
  have hft : star t ⬝ᵥ t = star f ⬝ᵥ t := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.star_apply]
    rcases ht i with h | h <;> simp [h]
  have hq : (B * B - B) *ᵥ f = 0 := by
    apply ((gap_psd A ha hs d).dotProduct_mulVec_zero_iff f).mp
    change star f ⬝ᵥ (B * B - B) *ᵥ f = 0
    rw [sub_mulVec, ← mulVec_mulVec, hb, dotProduct_sub, dotProduct_mulVec,
      ← hB.eq, ← star_mulVec, hb, hft, sub_self]
  rw [sub_mulVec, ← mulVec_mulVec, hb, sub_eq_zero] at hq
  simpa only [B, sub_mulVec, smul_mulVec, one_mulVec] using hq
end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-2305.00279.R1.H2.R1.H2.lean (via LTS Wiki)
-- Credit: @pankajarm
theorem lift : ∀ (n : ℕ) (G : Graph n), ∃ d : ℕ, ∀ (f : Fin n → ℂ) (v : Fin n)
    (p : Equiv.Perm (Fin n)),
    (d : ℂ) * f (p.symm v) - (cayleyMatrix G *ᵥ (fun q => f (q.symm v))) p =
      ∑ j : Fin n, if G.Adj (p.symm v) j then f (p.symm v) - f j else 0 := by
  intro n G
  let S := Finset.univ.filter (fun s : Equiv.Perm (Fin n) =>
    ∃ u w, G.Adj u w ∧ s = Equiv.swap u w)
  refine ⟨S.card, ?_⟩
  intro f v p
  let i := p.symm v
  have act : (cayleyMatrix G *ᵥ (fun q => f (q.symm v))) p =
      ∑ s ∈ S, f (s.symm i) := by
    rw [Matrix.mulVec, dotProduct, ← (Equiv.mulLeft p).sum_comp]
    case hs => exact fun _ _ => Finset.mem_univ _
    unfold S
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro s _
    change (if ∃ u w, G.Adj u w ∧ p * s = p * Equiv.swap u w then (1:ℂ) else 0)
      * f (s.symm i) = _
    simp only [mul_right_inj, ite_mul, one_mul, zero_mul]
  have moves (s : Equiv.Perm (Fin n)) (hs : s ∈ S) (hne : s.symm i ≠ i) :
      G.Adj i (s.symm i) ∧ Equiv.swap i (s.symm i) = s := by
    obtain ⟨u, w, huv, rfl⟩ := (Finset.mem_filter.mp hs).2
    change Equiv.swap u w i ≠ i at hne
    change G.Adj i (Equiv.swap u w i) ∧ Equiv.swap i (Equiv.swap u w i) = Equiv.swap u w
    by_cases hu : i = u
    · rw [hu, Equiv.swap_apply_left]
      exact ⟨huv, rfl⟩
    by_cases hw : i = w
    · rw [hw, Equiv.swap_apply_right]
      exact ⟨huv.symm, Equiv.swap_comm _ _⟩
    exact (hne (Equiv.swap_apply_of_ne_of_ne hu hw)).elim
  rw [act]
  have hconst : (S.card : ℂ) * f i = ∑ _s ∈ S, f i := by
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [hconst, ← Finset.sum_sub_distrib, ← Finset.sum_filter]
  rw [← Finset.sum_filter_of_ne (p := fun s : Equiv.Perm (Fin n) => s.symm i ≠ i)
    (fun s _ h he => h (by rw [he, sub_self]))]
  refine Finset.sum_bij' (fun s _ => s.symm i) (fun j _ => Equiv.swap i j) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    have h := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (moves s h.1 h.2).1⟩
  · intro j hj
    have h : G.Adj i j := (Finset.mem_filter.mp hj).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, j, h, rfl⟩, ?_⟩
    change Equiv.swap i j i ≠ i
    rw [Equiv.swap_apply_left]
    exact h.ne.symm
  · intro s hs
    have h := Finset.mem_filter.mp hs
    exact (moves s h.1 h.2).2
  · intro j _
    exact Equiv.swap_apply_left i j
  · intro _ _
    rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-2305.00279.R1.H2.R1.H3.lean (via LTS Wiki)
-- Credit: @pankajarm
theorem cut_dominates : ∀ (n : ℕ) (G : Graph n),
    let L := fun (f : Fin n → ℂ) (i : Fin n) =>
      ∑ j : Fin n, if G.Adj i j then f i - f j else 0
    (∀ f : Fin n → ℂ, (∀ i, L f i = 0 ∨ L f i = f i) → L (L f) = L f) →
    ∀ (v : Fin n) (S : Finset (Fin n)), v ∉ S →
      (∀ i ∈ S, ∀ j, G.Adj i j → j = v ∨ j ∈ S) →
      (∃ i ∈ S, G.Adj v i) → (∃ j ∉ S, G.Adj v j) →
      ∀ i j, G.Adj v i → G.Adj i j → j ≠ v → G.Adj v j := by
  intro n G L hL v S hv hcut hA hB i j hvi hij hj
  let A := Finset.univ.filter (fun u => G.Adj v u ∧ u ∈ S)
  let B := Finset.univ.filter (fun u => G.Adj v u ∧ u ∉ S)
  have hapos : 0 < A.card := by
    obtain ⟨u, hu, he⟩ := hA
    exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, hu⟩⟩
  have hbpos : 0 < B.card := by
    obtain ⟨u, hu, he⟩ := hB
    exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, hu⟩⟩
  let f : Fin n → ℂ := fun u =>
    if u ∈ S then (B.card : ℂ) else if u = v then 0 else -(A.card : ℂ)
  have hfv : f v = 0 := by simp [f, hv]
  have hsame (u w : Fin n) (hu : u ≠ v) (hw : w ≠ v) (e : G.Adj u w) :
      f u = f w := by
    have hs : u ∈ S ↔ w ∈ S :=
      ⟨fun h => (hcut u h w e).resolve_left hw,
       fun h => (hcut w h u e.symm).resolve_left hu⟩
    simp only [f, hs, if_neg hu, if_neg hw]
  have hzero : L f v = 0 := by
    have hsplit (u : Fin n) :
        (if G.Adj v u then f v - f u else 0) =
          (if G.Adj v u ∧ u ∈ S then -(B.card : ℂ) else 0) +
          (if G.Adj v u ∧ u ∉ S then (A.card : ℂ) else 0) := by
      by_cases hu : G.Adj v u
      · have huv := hu.ne.symm
        by_cases hs : u ∈ S <;> simp [hu, hfv, f, hs, huv]
      · simp [hu]
    unfold L
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    change (A.card : ℂ) * -(B.card : ℂ) + (B.card : ℂ) * (A.card : ℂ) = 0
    ring
  have hLf (u : Fin n) : L f u = if G.Adj v u then f u else 0 := by
    by_cases he : u = v
    · subst u
      simp [hzero]
    unfold L
    rw [Finset.sum_eq_single v]
    · rw [hfv, sub_zero, G.adj_comm]
    · intro w _ hw
      split_ifs with e
      · exact sub_eq_zero.mpr (hsame u w he hw e)
      · rfl
    · simp
  have hfix := hL f (fun u => by rw [hLf]; split_ifs <;> simp)
  by_contra hmiss
  have hfj : f j ≠ 0 := by
    have ha : (A.card : ℂ) ≠ 0 := by exact_mod_cast hapos.ne'
    have hb : (B.card : ℂ) ≠ 0 := by exact_mod_cast hbpos.ne'
    by_cases hs : j ∈ S <;> simp [f, hs, hj, ha, hb]
  let C := Finset.univ.filter (fun u => G.Adj j u ∧ G.Adj v u)
  have hcpos : 0 < C.card := Finset.card_pos.mpr
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij.symm, hvi⟩⟩
  have hLj : L f j = 0 := by rw [hLf, if_neg hmiss]
  have heval : L (L f) j = (C.card : ℂ) * (-f j) := by
    have heach (u : Fin n) :
        (if G.Adj j u then L f j - L f u else 0) =
          if G.Adj j u ∧ G.Adj v u then -f j else 0 := by
      rw [hLj, hLf]
      by_cases e : G.Adj j u
      · by_cases h : G.Adj v u
        · simp [e, h, hsame j u hj h.ne.symm e]
        · simp [e, h]
      · simp [e]
    change (∑ u : Fin n, if G.Adj j u then L f j - L f u else 0) = _
    simp_rw [heach]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hfix, hLj] at heval
  exact mul_ne_zero (by exact_mod_cast hcpos.ne') (neg_ne_zero.mpr hfj) heval.symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-2305.00279.R1.H2.R1.lean (via LTS Wiki)
-- Credit: @pankajarm
theorem herm {n : ℕ} (G : Graph n) : (cayleyMatrix G).IsHermitian := by
  have rev (p q : Equiv.Perm (Fin n)) :
      (∃ u v, G.Adj u v ∧ q = p * Equiv.swap u v) →
        ∃ u v, G.Adj u v ∧ p = q * Equiv.swap u v := by
    rintro ⟨u, v, huv, rfl⟩
    exact ⟨u, v, huv, by rw [mul_assoc, Equiv.swap_mul_self, mul_one]⟩
  unfold Matrix.IsHermitian
  ext p q
  have e := Iff.intro (rev q p) (rev p q)
  simp [Matrix.conjTranspose_apply, cayleyMatrix, e]


theorem laplacian_rigid {n : ℕ} (G : Graph n) (hi : IntegralCayley G) :
    let L := fun (f : Fin n → ℂ) (i : Fin n) =>
      ∑ j : Fin n, if G.Adj i j then f i - f j else 0
    ∀ f : Fin n → ℂ, (∀ i, L f i = 0 ∨ L f i = f i) → L (L f) = L f := by
  intro L f hf
  obtain ⟨d, hd⟩ := lift n G
  funext v
  let F := fun (g : Fin n → ℂ) (p : Equiv.Perm (Fin n)) => g (p.symm v)
  let B := fun (g : Equiv.Perm (Fin n) → ℂ) => (d : ℂ) • g - cayleyMatrix G *ᵥ g
  have intertwine (g : Fin n → ℂ) : B (F g) = F (L g) := funext (hd g v)
  have z := rigidity _ (cayleyMatrix G) (herm G) hi d (F f)
  change (∀ p, B (F f) p = 0 ∨ B (F f) p = F f p) → B (B (F f)) = B (F f) at z
  rw [intertwine, intertwine] at z
  exact congrFun (z fun p => hf (p.symm v)) 1

end CutVertex

theorem conn_of_cuts {V : Type*} [Nonempty V] (G : SimpleGraph V)
    (h : ∀ C : Set V, C.Nonempty → (∃ y, y ∉ C) → ∃ u ∈ C, ∃ v, v ∉ C ∧ G.Adj u v) :
    G.Connected := by
  refine ⟨fun x y => ?_⟩
  by_contra hxy
  obtain ⟨u, hu, v, hv, huv⟩ := h {z | G.Reachable x z} ⟨x, SimpleGraph.Reachable.refl x⟩ ⟨y, hxy⟩
  exact hv (SimpleGraph.Reachable.trans hu huv.reachable)

theorem cuts_of_conn {V : Type*} {G : SimpleGraph V} (hG : G.Connected) (C : Set V)
    {x y : V} (hx : x ∈ C) (hy : y ∉ C) : ∃ u ∈ C, ∃ v, v ∉ C ∧ G.Adj u v := by
  obtain ⟨p⟩ := hG.preconnected x y
  obtain ⟨d, -, h1, h2⟩ := p.exists_boundary_dart C hx hy
  exact ⟨d.fst, h1, d.snd, h2, d.adj⟩

/-- A connected and co-connected integral graph has no cut vertex. -/
theorem two_conn {n : ℕ} (hn : 2 ≤ n) (G : Graph n) (c1 : G.Connected) (c2 : Gᶜ.Connected)
    (hi : IntegralCayley G) (v : Fin n) : (G.induce {v}ᶜ).Connected := by
  have hother : ∃ w : Fin n, w ≠ v := by
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
    exact exists_ne v
  obtain ⟨w0, hw0⟩ := hother
  have : Nonempty ({v}ᶜ : Set (Fin n)) := ⟨⟨w0, hw0⟩⟩
  apply conn_of_cuts
  rintro C ⟨⟨x, hxv⟩, hx⟩ ⟨⟨y, hyv⟩, hy⟩
  by_contra hno
  push Not at hno
  have hxv' : x ≠ v := hxv
  have hyv' : y ≠ v := hyv
  let S : Finset (Fin n) := Finset.univ.filter fun z => ∃ h : z ∈ ({v}ᶜ : Set (Fin n)), ⟨z, h⟩ ∈ C
  have hS : ∀ z, z ∈ S ↔ ∃ h : z ∈ ({v}ᶜ : Set (Fin n)), (⟨z, h⟩ : ({v}ᶜ : Set (Fin n))) ∈ C := by
    intro z; simp [S]
  have hvS : v ∉ S := fun h => ((hS v).1 h).1 rfl
  have hcut : ∀ i ∈ S, ∀ j, G.Adj i j → j = v ∨ j ∈ S := by
    intro i hi j hij
    by_contra hcon
    push Not at hcon
    obtain ⟨h, hC⟩ := (hS i).1 hi
    exact hno ⟨i, h⟩ hC ⟨j, hcon.1⟩ (fun g => hcon.2 ((hS j).2 ⟨_, g⟩)) hij
  have hxS : x ∈ S := (hS x).2 ⟨hxv, hx⟩
  have hyS : y ∉ S := fun h => hy ((hS y).1 h).2
  have hA : ∃ i ∈ S, G.Adj v i := by
    obtain ⟨u, hu, w, hw, huw⟩ := cuts_of_conn c1 (S : Set (Fin n)) hxS hyS
    rcases hcut u hu w huw with rfl | h
    · exact ⟨u, hu, huw.symm⟩
    · exact absurd h hw
  have hB : ∃ j ∉ S, G.Adj v j := by
    obtain ⟨u, hu, w, hw, huw⟩ := cuts_of_conn c1 {z | z ≠ v ∧ z ∉ S} (x := y) (y := x)
      ⟨hyv', hyS⟩ (fun h => h.2 hxS)
    by_cases hwv : w = v
    · subst hwv; exact ⟨u, hu.2, huw.symm⟩
    · have hwS : w ∈ S := by
        by_contra h; exact hw ⟨hwv, h⟩
      rcases hcut w hwS u huw.symm with h | h
      · exact absurd h hu.1
      · exact absurd h hu.2
  have dom := cut_dominates n G (laplacian_rigid G hi) v S hvS hcut hA hB
  have all : ∀ z, z ≠ v → G.Adj v z := by
    intro z hz
    by_contra hvz
    obtain ⟨u, hu, w, hw, huw⟩ := cuts_of_conn c1 {z | z = v ∨ G.Adj v z} (x := v) (y := z)
      (Or.inl rfl) (fun h => h.elim hz hvz)
    rcases hu with rfl | hu
    · exact hw (Or.inr huw)
    · exact hw (Or.inr (dom u w hu huw fun h => hw (Or.inl h)))
  obtain ⟨u, hu, w, hw, huw⟩ := cuts_of_conn c2 {v} (x := v) (y := w0) rfl hw0
  have hu' : u = v := hu
  subst hu'
  exact ((SimpleGraph.compl_adj _ _ _).1 huw).2 (all w hw)

theorem lin_add {n : ℕ} (G G1 G2 : Graph n) (h : ∀ u v, G.Adj u v ↔ G1.Adj u v ∨ G2.Adj u v)
    (hd : ∀ u v, G1.Adj u v → ¬ G2.Adj u v) :
    Matrix.toLin' (cayleyMatrix G) =
      Matrix.toLin' (cayleyMatrix G1) + Matrix.toLin' (cayleyMatrix G2) := by
  rw [lin_eq G, lin_eq G1, lin_eq G2, ← Finset.sum_union]
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨u, v, e, rfl⟩
      rcases (h u v).1 e with e | e
      · exact Or.inl ⟨u, v, e, rfl⟩
      · exact Or.inr ⟨u, v, e, rfl⟩
    · rintro (⟨u, v, e, rfl⟩ | ⟨u, v, e, rfl⟩)
      · exact ⟨u, v, (h u v).2 (Or.inl e), rfl⟩
      · exact ⟨u, v, (h u v).2 (Or.inr e), rfl⟩
  · rw [Finset.disjoint_left]
    intro s hs ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ht
    obtain ⟨u, v, e, rfl⟩ := hs
    obtain ⟨a, b, e', he⟩ := ht
    rcases swap_pair e.ne he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hd _ _ e e'
    · exact hd _ _ e e'.symm

theorem top_comm {n : ℕ} (T : Graph n) (hT : ∀ u v, T.Adj u v ↔ u ≠ v) (s : Equiv.Perm (Fin n)) :
    Commute (Matrix.toLin' (cayleyMatrix T))
      (LinearMap.funLeft ℂ ℂ (fun p : Equiv.Perm (Fin n) => p * s)) := by
  rw [lin_eq]
  change _ * _ = _ * _
  rw [Finset.sum_mul, Finset.mul_sum]
  have conj : ∀ (g : Equiv.Perm (Fin n)) (x y : Fin n), g * Equiv.swap x y * g⁻¹ =
      Equiv.swap (g x) (g y) := fun g x y => (Equiv.swap_apply_apply g x y).symm
  have maps : ∀ g : Equiv.Perm (Fin n), ∀ t ∈ Finset.univ.filter (fun s : Equiv.Perm (Fin n) =>
      ∃ u v, T.Adj u v ∧ s = Equiv.swap u v),
      g * t * g⁻¹ ∈ Finset.univ.filter (fun s : Equiv.Perm (Fin n) =>
          ∃ u v, T.Adj u v ∧ s = Equiv.swap u v) := by
    intro g t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    obtain ⟨u, v, h, rfl⟩ := ht
    refine ⟨g u, g v, ?_, conj g u v⟩
    rw [hT] at h ⊢
    exact fun e => h (g.injective e)
  refine Finset.sum_bij' (fun t _ => s⁻¹ * t * s) (fun t _ => s * t * s⁻¹)
    (fun t ht => by simpa using maps s⁻¹ t ht) (maps s) ?_ ?_ ?_
  · intro t _; simp [mul_assoc]
  · intro t _; simp [mul_assoc]
  · intro t _
    apply LinearMap.ext
    intro f
    funext p
    simp [LinearMap.funLeft_apply, mul_assoc]

theorem top_int {n : ℕ} (T : Graph n) (hT : ∀ u v, T.Adj u v ↔ u ≠ v) : ∀ r, End.HasEigenvalue (Matrix.toLin' (cayleyMatrix T)) r →
    ∃ k : ℤ, r = k := by
  have key := module_key (Finset.univ.filter (fun s : Equiv.Perm (Fin n) =>
        ∃ u v, T.Adj u v ∧ s = Equiv.swap u v))
    (fun s => LinearMap.funLeft ℂ ℂ (fun p : Equiv.Perm (Fin n) => p * s))
    (-Matrix.toLin' (cayleyMatrix T)) ?_ (fun s _ => (top_comm T hT s).neg_left) ?_ ?_
  · rw [← lin_eq T] at key
    exact key.2
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    obtain ⟨u, v, -, rfl⟩ := hs
    apply LinearMap.ext
    intro f
    funext p
    simp [LinearMap.funLeft_apply, mul_assoc]
  · intro r hr
    obtain ⟨x, hx⟩ := hr.exists_hasEigenvector
    have h1 := hx.apply_eq_smul
    rw [LinearMap.neg_apply] at h1
    have := eig_integral T (-r) (End.hasEigenvalue_of_hasEigenvector (x := x)
      ⟨End.mem_eigenspace_iff.mpr (by rw [neg_smul, ← h1, neg_neg]), hx.2⟩)
    simpa using this.neg
  · intro r hr
    rw [← lin_eq T, add_neg_cancel] at hr
    obtain ⟨x, hx⟩ := hr.exists_hasEigenvector
    have h1 := hx.apply_eq_smul
    rw [LinearMap.zero_apply] at h1
    rcases smul_eq_zero.1 h1.symm with h | h
    · exact ⟨0, by simpa using h⟩
    · exact absurd h hx.2

/-- The complement of an integral graph is integral. -/
theorem compl_int {n : ℕ} (G : Graph n) (hG : IntegralCayley G) : IntegralCayley Gᶜ := by
  rw [integral_iff] at hG ⊢
  have hsum := lin_add (⊤ : Graph n) G Gᶜ
    (fun u v => by
      rw [SimpleGraph.top_adj, SimpleGraph.compl_adj]
      constructor
      · intro h; by_cases e : G.Adj u v
        · exact Or.inl e
        · exact Or.inr ⟨h, e⟩
      · rintro (h | h)
        · exact h.ne
        · exact h.1)
    (fun u v h h' => ((SimpleGraph.compl_adj _ _ _).1 h').2 h)
  intro r hr
  have hT : Commute (Matrix.toLin' (cayleyMatrix (⊤ : Graph n)))
      (Matrix.toLin' (cayleyMatrix G)) := by
    rw [lin_eq G]
    exact Commute.sum_right _ _ _ fun s _ => top_comm ⊤ (fun u v => SimpleGraph.top_adj u v) s
  have hc : Commute (Matrix.toLin' (cayleyMatrix G)) (Matrix.toLin' (cayleyMatrix Gᶜ)) := by
    rw [eq_sub_of_add_eq' hsum.symm]
    exact hT.symm.sub_right (Commute.refl _)
  let E := End.eigenspace (Matrix.toLin' (cayleyMatrix Gᶜ)) r
  have : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr hr
  have maps : ∀ x ∈ E, Matrix.toLin' (cayleyMatrix G) x ∈ E := by
    intro x hx
    have hx' := End.mem_eigenspace_iff.mp hx
    apply End.mem_eigenspace_iff.mpr
    have := LinearMap.congr_fun hc.eq x
    simp only [Module.End.mul_apply] at this
    rw [← this, hx', map_smul]
  obtain ⟨z, hz⟩ := End.exists_eigenvalue ((Matrix.toLin' (cayleyMatrix G)).restrict maps)
  obtain ⟨x, hx⟩ := hz.exists_hasEigenvector
  have hx0 : (x : Equiv.Perm (Fin n) → ℂ) ≠ 0 := fun h => hx.2 (Subtype.ext h)
  have e1 : Matrix.toLin' (cayleyMatrix G) (x : Equiv.Perm (Fin n) → ℂ) = z • x.1 :=
    congrArg Subtype.val hx.apply_eq_smul
  have e2 : Matrix.toLin' (cayleyMatrix Gᶜ) (x : Equiv.Perm (Fin n) → ℂ) = r • x.1 :=
    End.mem_eigenspace_iff.mp x.2
  obtain ⟨k, hk⟩ := hG z (End.hasEigenvalue_of_hasEigenvector
    (x := x.1) ⟨End.mem_eigenspace_iff.mpr e1, hx0⟩)
  obtain ⟨l, hl⟩ := top_int ⊤ (fun u v => SimpleGraph.top_adj u v) (z + r) (End.hasEigenvalue_of_hasEigenvector (x := x.1)
    ⟨End.mem_eigenspace_iff.mpr (by rw [hsum, LinearMap.add_apply, e1, e2, add_smul]), hx0⟩)
  exact ⟨l - k, by push_cast; rw [← hl, ← hk]; ring⟩

/-- The core: a connected and co-connected integral graph contradicts `H1` and `H2`. -/
theorem no_core (h1 : H1) (h2 : H2) {n : ℕ} (S : Finset (Fin n)) (hS : 2 ≤ S.card) :
    ∀ (N : ℕ) (G : Graph n),
      (Finset.univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2).card = N →
      (∀ u v, G.Adj u v → u ∈ S) →
      (∀ A ⊆ S, A.Nonempty → (S \ A).Nonempty → ∃ u ∈ A, ∃ v ∈ S \ A, G.Adj u v) →
      (∀ A ⊆ S, A.Nonempty → (S \ A).Nonempty → ∃ u ∈ A, ∃ v ∈ S \ A, ¬ G.Adj u v) →
      ¬ IntegralCayley G := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro G hN hsup hcon hco hG
  by_cases hM : ∃ M ⊆ S, M ≠ S ∧ (∀ a ∈ M, ∀ b ∈ M, ∀ w, w ∉ M → (G.Adj a w ↔ G.Adj b w)) ∧
      ∃ a ∈ M, ∃ b ∈ M, G.Adj a b
  · obtain ⟨M, hMS, hne, hmod, a, ha, b, hb, hab⟩ := hM
    let GM : Graph n :=
      { Adj := fun u v => G.Adj u v ∧ u ∈ M ∧ v ∈ M
        symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
        loopless := ⟨fun _ h => h.1.ne rfl⟩ }
    let GR : Graph n :=
      { Adj := fun u v => G.Adj u v ∧ ¬ (u ∈ M ∧ v ∈ M)
        symm := ⟨fun _ _ h => ⟨h.1.symm, fun g => h.2 ⟨g.2, g.1⟩⟩⟩
        loopless := ⟨fun _ h => h.1.ne rfl⟩ }
    have hR := (module_int G GM GR (M : Set (Fin n)) hmod (fun _ _ => Iff.rfl)
      (fun _ _ => Iff.rfl) hG).2
    have hout : (S \ M).Nonempty :=
      Finset.sdiff_nonempty.2 fun h => hne (Finset.Subset.antisymm hMS h)
    obtain ⟨c, hc, w, hw, hcw⟩ := hcon M hMS ⟨a, ha⟩ hout
    have hwS := (Finset.mem_sdiff.1 hw).1
    have hwM := (Finset.mem_sdiff.1 hw).2
    refine ih _ ?_ GR rfl (fun u v h => hsup u v h.1) ?_ ?_ hR
    · rw [← hN]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨(a, b), by simpa using hab, by simp [GR, ha, hb]⟩
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp.1
    · intro A hA hA1 hA2
      obtain ⟨u, hu, v, hv, huv⟩ := hcon A hA hA1 hA2
      by_cases hh : u ∈ M ∧ v ∈ M
      · by_cases hwA : w ∈ A
        · exact ⟨w, hwA, v, hv, ((hmod c hc v hh.2 w hwM).1 hcw).symm, fun g => hwM g.1⟩
        · exact ⟨u, hu, w, Finset.mem_sdiff.2 ⟨hwS, hwA⟩, (hmod c hc u hh.1 w hwM).1 hcw,
            fun g => hwM g.2⟩
      · exact ⟨u, hu, v, hv, huv, hh⟩
    · intro A hA hA1 hA2
      obtain ⟨u, hu, v, hv, huv⟩ := hco A hA hA1 hA2
      exact ⟨u, hu, v, hv, fun h => huv h.1⟩
  · let φ : Fin S.card ↪ Fin n := (S.orderEmbOfFin rfl).toEmbedding
    have hφ : ∀ x, x ∈ Set.range φ ↔ x ∈ S := by
      intro x
      change x ∈ Set.range (S.orderEmbOfFin rfl) ↔ _
      rw [Finset.range_orderEmbOfFin]; rfl
    let G' : Graph S.card := G.comap φ
    have hG' : IntegralCayley G' :=
      transfer φ G G' (fun _ _ => Iff.rfl) (fun u v h => (hφ u).2 (hsup u v h)) hG
    have pull : ∀ C : Set (Fin S.card), C.Nonempty → (∃ y, y ∉ C) →
        ∃ A ⊆ S, A.Nonempty ∧ (S \ A).Nonempty ∧ ∀ c, φ c ∈ A ↔ c ∈ C := by
      rintro C ⟨x, hx⟩ ⟨y, hy⟩
      have hmem : ∀ c, φ c ∈ (Finset.univ.filter (· ∈ C)).map φ ↔ c ∈ C := by
        intro c; simp
      refine ⟨(Finset.univ.filter (· ∈ C)).map φ, ?_, ⟨φ x, (hmem x).2 hx⟩,
        ⟨φ y, Finset.mem_sdiff.2 ⟨(hφ _).1 ⟨y, rfl⟩, fun h => hy ((hmem y).1 h)⟩⟩, hmem⟩
      intro z hz
      obtain ⟨c, -, rfl⟩ := Finset.mem_map.1 hz
      exact (hφ _).1 ⟨c, rfl⟩
    have c1 : G'.Connected := by
      have : Nonempty (Fin S.card) := ⟨⟨0, by omega⟩⟩
      apply conn_of_cuts G'
      intro C hC hC'
      obtain ⟨A, hA, a1, a2, hAC⟩ := pull C hC hC'
      obtain ⟨u, hu, v, hv, huv⟩ := hcon A hA a1 a2
      obtain ⟨x, rfl⟩ := (hφ u).2 (hA hu)
      obtain ⟨y, rfl⟩ := (hφ v).2 (Finset.mem_sdiff.1 hv).1
      exact ⟨x, (hAC x).1 hu, y, fun h => (Finset.mem_sdiff.1 hv).2 ((hAC y).2 h), huv⟩
    have c2 : G'ᶜ.Connected := by
      have : Nonempty (Fin S.card) := ⟨⟨0, by omega⟩⟩
      apply conn_of_cuts G'ᶜ
      intro C hC hC'
      obtain ⟨A, hA, a1, a2, hAC⟩ := pull C hC hC'
      obtain ⟨u, hu, v, hv, huv⟩ := hco A hA a1 a2
      obtain ⟨x, rfl⟩ := (hφ u).2 (hA hu)
      obtain ⟨y, rfl⟩ := (hφ v).2 (Finset.mem_sdiff.1 hv).1
      have hy : y ∉ C := fun h => (Finset.mem_sdiff.1 hv).2 ((hAC y).2 h)
      refine ⟨x, (hAC x).1 hu, y, hy, ?_⟩
      rw [SimpleGraph.compl_adj]
      exact ⟨fun h => hy (h ▸ (hAC x).1 hu), huv⟩
    have ind : ∀ M : Set (Fin S.card),
        (∀ a ∈ M, ∀ b ∈ M, ∀ w, w ∉ M → (G'.Adj a w ↔ G'.Adj b w)) → M ≠ Set.univ →
        ∀ a ∈ M, ∀ b ∈ M, ¬ G'.Adj a b := by
      intro M hmod hne a ha b hb hab
      have hy : ∃ y, y ∉ M := by
        by_contra h
        push Not at h
        exact hne (Set.eq_univ_of_forall h)
      obtain ⟨A, hA, a1, a2, hAC⟩ := pull M ⟨a, ha⟩ hy
      apply hM
      refine ⟨A, hA, ?_, ?_, φ a, (hAC a).2 ha, φ b, (hAC b).2 hb, hab⟩
      · rintro rfl
        simp at a2
      · intro u hu v hv w hw
        obtain ⟨x, rfl⟩ := (hφ u).2 (hA hu)
        obtain ⟨y, rfl⟩ := (hφ v).2 (hA hv)
        by_cases hwS : w ∈ S
        · obtain ⟨z, rfl⟩ := (hφ w).2 hwS
          exact hmod x ((hAC x).1 hu) y ((hAC y).1 hv) z fun h => hw ((hAC z).2 h)
        · exact ⟨fun h => absurd (hsup _ _ h.symm) hwS, fun h => absurd (hsup _ _ h.symm) hwS⟩
    have k1 := two_conn hS G' c1 c2 hG'
    have k2 := two_conn hS G'ᶜ c2 (by rw [compl_compl]; exact c1) (compl_int G' hG')
    by_cases tw : ∃ u v, u ≠ v ∧ ∀ w, G'.Adj u w ↔ G'.Adj v w
    · exact h2 S.card hS G' c1 c2 k1 k2 ind tw hG'
    · apply h1 S.card hS G' c1 c2 k1 k2 _ hG'
      intro M hmod
      by_contra hcontra
      push Not at hcontra
      obtain ⟨hM1, hM2⟩ := hcontra
      obtain ⟨u, hu, v, hv, huv⟩ := hM1
      refine tw ⟨u, v, huv, fun w => ?_⟩
      by_cases hw : w ∈ M
      · exact ⟨fun h => absurd h (ind M hmod hM2 u hu w hw),
          fun h => absurd h (ind M hmod hM2 v hv w hw)⟩
      · exact hmod u hu v hv w hw

theorem necessity (h1 : H1) (h2 : H2) {n : ℕ} :
    ∀ (k : ℕ) (G : Graph n) (S : Finset (Fin n)), S.card = k →
      (∀ u v, G.Adj u v → u ∈ S) → IntegralCayley G →
      ∃ d, GeneralizedAtMost d (S : Set (Fin n)) G := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro G S hk hsup hG
  -- a module of `G` strictly inside `S` has the generalized structure
  have sub : ∀ A : Finset (Fin n), A.card < k →
      (∀ a ∈ A, ∀ b ∈ A, ∀ w, w ∉ A → (G.Adj a w ↔ G.Adj b w)) →
      ∃ d, GeneralizedAtMost d (A : Set (Fin n)) G := by
    intro A hA hmod
    let GM : Graph n :=
      { Adj := fun u v => G.Adj u v ∧ u ∈ A ∧ v ∈ A
        symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
        loopless := ⟨fun _ h => h.1.ne rfl⟩ }
    let GR : Graph n :=
      { Adj := fun u v => G.Adj u v ∧ ¬ (u ∈ A ∧ v ∈ A)
        symm := ⟨fun _ _ h => ⟨h.1.symm, fun g => h.2 ⟨g.2, g.1⟩⟩⟩
        loopless := ⟨fun _ h => h.1.ne rfl⟩ }
    have hR := (module_int G GM GR (A : Set (Fin n)) hmod (fun _ _ => Iff.rfl)
      (fun _ _ => Iff.rfl) hG).1
    obtain ⟨d, hd⟩ := ih _ hA GM A rfl (fun u v h => h.2.1) hR
    exact ⟨d, gen_congr d _ GM G (fun u hu v hv => ⟨fun h => h.1, fun h => ⟨h, hu, hv⟩⟩) hd⟩
  have split : ∀ A ⊆ S, A.Nonempty → (S \ A).Nonempty →
      (∀ a ∈ A, ∀ b ∈ A, ∀ w, w ∉ A → (G.Adj a w ↔ G.Adj b w)) →
      (∀ a ∈ S \ A, ∀ b ∈ S \ A, ∀ w, w ∉ S \ A → (G.Adj a w ↔ G.Adj b w)) →
      ∃ d, GeneralizedAtMost d (A : Set (Fin n)) G ∧
        GeneralizedAtMost d ((S \ A : Finset (Fin n)) : Set (Fin n)) G := by
    intro A hA a1 a2 m1 m2
    have e := Finset.card_sdiff_add_card_eq_card hA
    have p1 := a1.card_pos
    have p2 := a2.card_pos
    obtain ⟨d, hd⟩ := sub A (by omega) m1
    obtain ⟨d', hd'⟩ := sub (S \ A) (by omega) m2
    exact ⟨max d d', gen_mono (le_max_left _ _) hd, gen_mono (le_max_right _ _) hd'⟩
  have cov : ∀ A ⊆ S, ∀ x, x ∈ (S : Set (Fin n)) ↔
      x ∈ (A : Set (Fin n)) ∨ x ∈ ((S \ A : Finset (Fin n)) : Set (Fin n)) := by
    intro A hA x
    simp only [Finset.mem_coe, Finset.mem_sdiff]
    constructor
    · intro h; by_cases hx : x ∈ A
      · exact Or.inl hx
      · exact Or.inr ⟨h, hx⟩
    · rintro (h | h)
      · exact hA h
      · exact h.1
  have dis : ∀ A : Finset (Fin n), ∀ x, x ∈ (A : Set (Fin n)) →
      x ∉ ((S \ A : Finset (Fin n)) : Set (Fin n)) := by
    intro A x hx h
    exact (Finset.mem_sdiff.1 (Finset.mem_coe.1 h)).2 hx
  by_cases hcard : S.card < 2
  · refine ⟨0, gen_empty 0 _ G fun u hu v hv h => h.ne ?_⟩
    exact Finset.card_le_one.1 (by omega) u hu v hv
  by_cases hcon : ∀ A ⊆ S, A.Nonempty → (S \ A).Nonempty → ∃ u ∈ A, ∃ v ∈ S \ A, G.Adj u v
  swap
  · push Not at hcon
    obtain ⟨A, hA, a1, a2, hn⟩ := hcon
    obtain ⟨d, d1, d2⟩ := split A hA a1 a2
      (fun a ha b hb w hw => by
        by_cases hwS : w ∈ S
        · have := Finset.mem_sdiff.2 ⟨hwS, hw⟩
          simp [hn a ha w this, hn b hb w this]
        · exact ⟨fun h => absurd (hsup _ _ h.symm) hwS, fun h => absurd (hsup _ _ h.symm) hwS⟩)
      (fun a ha b hb w hw => by
        by_cases hwS : w ∈ S
        · have hwA : w ∈ A := by
            by_contra h; exact hw (Finset.mem_sdiff.2 ⟨hwS, h⟩)
          exact ⟨fun h => absurd h.symm (hn w hwA a ha), fun h => absurd h.symm (hn w hwA b hb)⟩
        · exact ⟨fun h => absurd (hsup _ _ h.symm) hwS, fun h => absurd (hsup _ _ h.symm) hwS⟩)
    exact ⟨d + 1, gen_union _ _ _ G (cov A hA) (dis A) hn d1 d2⟩
  by_cases hco : ∀ A ⊆ S, A.Nonempty → (S \ A).Nonempty → ∃ u ∈ A, ∃ v ∈ S \ A, ¬ G.Adj u v
  swap
  · push Not at hco
    obtain ⟨A, hA, a1, a2, hn⟩ := hco
    obtain ⟨d, d1, d2⟩ := split A hA a1 a2
      (fun a ha b hb w hw => by
        by_cases hwS : w ∈ S
        · have := Finset.mem_sdiff.2 ⟨hwS, hw⟩
          exact ⟨fun _ => hn b hb w this, fun _ => hn a ha w this⟩
        · exact ⟨fun h => absurd (hsup _ _ h.symm) hwS, fun h => absurd (hsup _ _ h.symm) hwS⟩)
      (fun a ha b hb w hw => by
        by_cases hwS : w ∈ S
        · have hwA : w ∈ A := by
            by_contra h; exact hw (Finset.mem_sdiff.2 ⟨hwS, h⟩)
          exact ⟨fun _ => (hn w hwA b hb).symm, fun _ => (hn w hwA a ha).symm⟩
        · exact ⟨fun h => absurd (hsup _ _ h.symm) hwS, fun h => absurd (hsup _ _ h.symm) hwS⟩)
    exact ⟨d + 1, gen_join _ _ _ G (cov A hA) (dis A) a1 a2 hn d1 d2⟩
  exact absurd hG (no_core h1 h2 S (by omega) _ G rfl hsup hcon hco)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2305_00279.main := by
  intro h1 h2 h3 n hn G
  refine ⟨fun hG => ?_, h3 n hn G⟩
  have := necessity h1 h2 _ G Finset.univ rfl (fun _ _ _ => Finset.mem_univ _) hG
  rwa [Finset.coe_univ] at this

end OMA.R_arxiv_2305_00279_R2
