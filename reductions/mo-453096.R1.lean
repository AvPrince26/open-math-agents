import OMAStatements.S_mo_453096
import Mathlib

-- Reduction mo-453096.R1 of What is the latest progress on the Andrews-Curtis Conjecture?
-- Credit: @SirMacke
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of MathOverflow 453096 (the Andrews–Curtis conjecture) to ranks 2 and ≥ 3

Ranks 0 and 1 are proved here. In rank 1 the free group is infinite cyclic, so a normal
generator of it is the generator or its inverse, and at most one inversion move reaches the
standard presentation. `H1` is the rank-2 case, where the classical potential counterexamples
(Akbulut–Kirby, Miller–Schupp) live; `H2` is the case of rank at least 3. Both are open.
-/

namespace OMA.R_mo_453096_R1

open OMA.S_mo_453096

/-- The case of rank 2: here live the classical potential counterexamples
(Akbulut–Kirby, Miller–Schupp). -/
def H1 : Prop :=
  ∀ r : Relators 2, Subgroup.normalClosure (Set.range r) = ⊤ →
    Relation.ReflTransGen Move r (FreeGroup.of : Relators 2)

/-- The case of rank at least 3. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ r : Relators n, Subgroup.normalClosure (Set.range r) = ⊤ →
    Relation.ReflTransGen Move r (FreeGroup.of : Relators n)

/-- Rank 0: there are no relators. -/
lemma rank_zero (r : Relators 0) :
    Relation.ReflTransGen Move r (FreeGroup.of : Relators 0) := by
  have : r = FreeGroup.of := funext fun i => i.elim0
  subst this
  exact Relation.ReflTransGen.refl

/-- The free group of rank one is commutative. -/
lemma free_one_comm (a b : FreeGroup (Fin 1)) : a * b = b * a := by
  apply (FreeGroup.mulEquivIntOfUnique (α := Fin 1)).injective
  rw [map_mul, map_mul, mul_comm]

/-- In rank one, a normal generator of the free group is a generator or its inverse. -/
lemma rank_one_gen (g : FreeGroup (Fin 1))
    (h : Subgroup.normalClosure ({g} : Set (FreeGroup (Fin 1))) = ⊤) :
    g = FreeGroup.of 0 ∨ g = (FreeGroup.of 0)⁻¹ := by
  have hN : (Subgroup.zpowers g).Normal :=
    ⟨fun x hx k => by rwa [free_one_comm k x, mul_assoc, mul_inv_cancel, mul_one]⟩
  have hle : Subgroup.normalClosure ({g} : Set (FreeGroup (Fin 1))) ≤ Subgroup.zpowers g :=
    Subgroup.normalClosure_le_normal (by simp)
  have hmem : FreeGroup.of (0 : Fin 1) ∈ Subgroup.zpowers g := hle (h ▸ Subgroup.mem_top _)
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
  set e := FreeGroup.mulEquivIntOfUnique (α := Fin 1)
  have h1 : (e (FreeGroup.of 0)) = Multiplicative.ofAdd 1 := by
    simp [e, FreeGroup.mulEquivIntOfUnique, FreeGroup.equivIntOfUnique]
  have hk' : k * Multiplicative.toAdd (e g) = 1 := by
    have := congrArg (fun x => Multiplicative.toAdd (e x)) hk
    simp only [map_zpow, toAdd_zpow, h1, toAdd_ofAdd, smul_eq_mul] at this
    exact this
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hk' with ⟨-, h2⟩ | ⟨-, h2⟩
  · left
    apply e.injective
    rw [h1]
    exact h2
  · right
    apply e.injective
    rw [map_inv, h1]
    exact h2

/-- Rank 1: the conjecture holds. -/
lemma rank_one (r : Relators 1) (h : Subgroup.normalClosure (Set.range r) = ⊤) :
    Relation.ReflTransGen Move r (FreeGroup.of : Relators 1) := by
  have hr : Set.range r = {r 0} := by
    ext x
    simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨i, hi⟩ => by rw [← hi, Subsingleton.elim i 0], fun hx => ⟨0, hx.symm⟩⟩
  rw [hr] at h
  rcases rank_one_gen (r 0) h with h0 | h0
  · have : r = FreeGroup.of := funext fun i => by rw [Subsingleton.elim i 0, h0]
    subst this
    exact Relation.ReflTransGen.refl
  · apply Relation.ReflTransGen.single
    have : FreeGroup.of = Function.update r 0 (r 0)⁻¹ := funext fun i => by
      rw [Subsingleton.elim i 0, Function.update_self, h0, inv_inv]
    rw [this]
    exact Move.invert 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_453096.main := by
  intro h1 h2 n r hr
  match n, r, hr with
  | 0, r, _ => exact rank_zero r
  | 1, r, hr => exact rank_one r hr
  | 2, r, hr => exact h1 r hr
  | n + 3, r, hr => exact h2 (n + 3) (by omega) r hr

end OMA.R_mo_453096_R1
