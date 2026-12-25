import OMAStatements.S_arxiv_2301_09804

-- Reduction arxiv-2301.09804.R1 of Asymptotic properties of tensor powers in symmetric tensor categories
-- Credit: @SirMacke
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
/-!
The route is that of Section 3 of arXiv:2301.09804 (Proposition 3.1 and Theorem 3.2 imply Theorem 1.1).
Write `K` for a bound on `delta W` over the indecomposable direct summands `W` of the tensor powers
of `V` whose dimension is prime to `p`.
* `H1` (known): `delta V` is at least `1` and `d_n(V)` is at most `delta(V)^n`.
* `H2` (known, Proposition 3.1): `delta(V)^n` is at most `K * d_n(V)`.
* `H3` (known, Theorem 3.2): for `p = 2, 3` one may take `K = exp (A * delta V)`.
* `H4` (open): the same bound for `p` at least `5`. The paper has only a quadratic exponent there, and
  derives the linear one from its Conjecture 1.3.
`main` proves that these give `c(V)` positive and the linear bound on `log (c(V)⁻¹)`.
-/

namespace OMA.R_arxiv_2301_09804_R1

open Filter OMA.S_arxiv_2301_09804

def H1 : Prop :=
  ∀ p : ℕ, p.Prime →
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p] (G : Type) [Group G]
      (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (ρ : Representation k G V), 1 ≤ d ρ p 1 →
        1 ≤ delta ρ p ∧ ∀ n : ℕ, (d ρ p n : ℝ) ≤ delta ρ p ^ n

def H2 : Prop :=
  ∀ p : ℕ, p.Prime →
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p] (G : Type) [Group G]
      (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (ρ : Representation k G V), 1 ≤ d ρ p 1 → ∀ K : ℝ,
        (∀ (n : ℕ) (W W' : Submodule k (PiTensorProduct k (fun _ : Fin n => V)))
          (σ : Representation k G W),
          IsIndecSub ρ n W → IsInvSub ρ n W' → IsCompl W W' → ¬ p ∣ Module.finrank k W →
          (∀ (g : G) (w : W), ((σ g w : W) : PiTensorProduct k (fun _ : Fin n => V)) =
            tpowAct ρ n g w) →
          delta σ p ≤ K) →
        ∀ n : ℕ, delta ρ p ^ n ≤ K * (d ρ p n : ℝ)

def H3 : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ 3 → ∃ A : ℝ,
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p] (G : Type) [Group G]
      (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (ρ : Representation k G V), 1 ≤ d ρ p 1 →
        ∀ (n : ℕ) (W W' : Submodule k (PiTensorProduct k (fun _ : Fin n => V)))
          (σ : Representation k G W),
          IsIndecSub ρ n W → IsInvSub ρ n W' → IsCompl W W' → ¬ p ∣ Module.finrank k W →
          (∀ (g : G) (w : W), ((σ g w : W) : PiTensorProduct k (fun _ : Fin n => V)) =
            tpowAct ρ n g w) →
          delta σ p ≤ Real.exp (A * delta ρ p)

def H4 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∃ A : ℝ,
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p] (G : Type) [Group G]
      (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (ρ : Representation k G V), 1 ≤ d ρ p 1 →
        ∀ (n : ℕ) (W W' : Submodule k (PiTensorProduct k (fun _ : Fin n => V)))
          (σ : Representation k G W),
          IsIndecSub ρ n W → IsInvSub ρ n W' → IsCompl W W' → ¬ p ∣ Module.finrank k W →
          (∀ (g : G) (w : W), ((σ g w : W) : PiTensorProduct k (fun _ : Fin n => V)) =
            tpowAct ρ n g w) →
          delta σ p ≤ Real.exp (A * delta ρ p)

/-- A real sequence between `exp (-L) * D ^ n` and `D ^ n` has normalized liminf at least
`exp (-L)`, so the logarithm of the inverse is at most `L`. -/
lemma liminf_bound (u : ℕ → ℝ) (D L : ℝ) (hD : 1 ≤ D) (hle : ∀ n, u n ≤ D ^ n)
    (hge : ∀ n, D ^ n ≤ Real.exp L * u n) :
    0 < liminf (fun n => u n / D ^ n) atTop ∧
      Real.log ((liminf (fun n => u n / D ^ n) atTop)⁻¹) ≤ L := by
  have hpos : ∀ n : ℕ, 0 < D ^ n := fun n => pow_pos (lt_of_lt_of_le one_pos hD) n
  have hlow : ∀ n, Real.exp (-L) ≤ u n / D ^ n := by
    intro n
    rw [le_div_iff₀ (hpos n), Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos L)]
    exact hge n
  have hup : ∀ n, u n / D ^ n ≤ 1 := fun n => (div_le_one (hpos n)).mpr (hle n)
  have hcob : IsCoboundedUnder (· ≥ ·) atTop (fun n => u n / D ^ n) :=
    isCoboundedUnder_ge_of_le (x := 1) atTop hup
  have hlim : Real.exp (-L) ≤ liminf (fun n => u n / D ^ n) atTop :=
    le_liminf_of_le hcob (Eventually.of_forall hlow)
  have hlimpos := lt_of_lt_of_le (Real.exp_pos (-L)) hlim
  refine ⟨hlimpos, ?_⟩
  rw [Real.log_inv]
  have := (Real.le_log_iff_exp_le hlimpos).mpr hlim
  linarith

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2301_09804.main := by
  intro h1 h2 h3 h4 p hp
  by_cases h : p ≤ 3
  · obtain ⟨A, hA⟩ := h3 p hp h
    refine ⟨A, ?_⟩
    intro k _ _ _ G _ V _ _ _ ρ hd
    obtain ⟨hD, hle⟩ := h1 p hp k G V ρ hd
    exact liminf_bound (fun n => (d ρ p n : ℝ)) _ _ hD hle
      (h2 p hp k G V ρ hd _ (hA k G V ρ hd))
  · have h5 : 5 ≤ p := by
      rcases Nat.lt_or_ge p 5 with hlt | hge
      · have h4' : p = 4 := by omega
        subst h4'
        exact absurd hp (by norm_num)
      · exact hge
    obtain ⟨A, hA⟩ := h4 p hp h5
    refine ⟨A, ?_⟩
    intro k _ _ _ G _ V _ _ _ ρ hd
    obtain ⟨hD, hle⟩ := h1 p hp k G V ρ hd
    exact liminf_bound (fun n => (d ρ p n : ℝ)) _ _ hD hle
      (h2 p hp k G V ρ hd _ (hA k G V ρ hd))

end OMA.R_arxiv_2301_09804_R1
