import Mathlib

/-!
# Constant-factor truthful auctions for subadditive bidders

Source: problem `g-truthful-auction-subadditive-constant` of Left to Solve.

Is there a truthful mechanism for combinatorial auctions with subadditive bidders, using
polynomially much communication, that guarantees a constant fraction of the optimal welfare? The
best known guarantee grows with the number of items, while non-truthful algorithms achieve one
half, so the question separates communication-bounded truthful mechanisms from algorithms.

Encoding of the valuations. A bidder's valuation assigns a rational to each bundle of items, is
zero on the empty bundle, is monotone and is SUBADDITIVE, the value of a union being at most the
sum of the values; this is the weakest of the usual classes above general valuations.

Encoding of the communication. A mechanism is given in the standard query model, with no bound on
its computation: given its coin string and the answers received so far, it either asks the next
query or stops with an outcome, an allocation and a payment for each bidder. A query is a VALUE
query, a bidder and a bundle, answered by the value of that bundle, or a DEMAND query, a bidder
and a price for each item, answered by a bundle maximizing value minus total price. Demand answers
are made single valued by the canonical tie-break: the answer is the maximizing bundle whose
bitmask is least, `mask` sending a bundle to the sum of the powers of two of its items, and the
answers are collected as rationals so that one history holds both kinds. `runM` runs the mechanism
for at most a given number of queries, and the statement requires it to stop within `C * (items +
bidders + 2) ^ c` of them, which is the polynomial communication bound.

Encoding of truthfulness. The entry allows truthfulness either universally or IN EXPECTATION, so
the weaker of the two is used: for every bidder and every valuation it might report instead, its
EXPECTED utility, the average over the coin strings of the value of the bundle it receives minus
its payment, is at most what it gets by reporting the truth. A universally truthful mechanism is
truthful in expectation, so this covers both readings, and a proof of the negation rules out both.
The misreport is expressed by updating the profile at that bidder, so the queries about it are
answered by the reported valuation, as they are in reality.

The welfare guarantee is stated against EVERY feasible allocation rather than against an optimum,
which is the same thing, and compares it with the expected welfare of the mechanism. Allocations
are feasible when the bundles are pairwise disjoint, and the mechanism is a DEPENDENT function of
the numbers of bidders and items, quantified before the instance, so the statement is not
accidentally about all mechanisms.

`main` asserts that such a mechanism exists for some constant factor; a proof of its negation says
that no constant factor is achievable.
-/

namespace OMA.S_g_truthful_auction_subadditive_constant

/-- The bitmask of a bundle. -/
def mask {m : ℕ} (S : Finset (Fin m)) : ℕ := ∑ i ∈ S, 2 ^ i.val

/-- The valuation is normalized, monotone and subadditive. -/
def IsSubaddV {m : ℕ} (f : Finset (Fin m) → ℚ) : Prop :=
  f ∅ = 0 ∧ (∀ S T : Finset (Fin m), S ⊆ T → f S ≤ f T) ∧
    ∀ S T : Finset (Fin m), f (S ∪ T) ≤ f S + f T

/-- The least bitmask of a bundle maximizing value minus total price. -/
noncomputable def demandMask {m : ℕ} (f : Finset (Fin m) → ℚ) (p : Fin m → ℚ) : ℕ :=
  sInf {a : ℕ | ∃ S : Finset (Fin m), mask S = a ∧
    ∀ T : Finset (Fin m), f T - (∑ j ∈ T, p j) ≤ f S - (∑ j ∈ S, p j)}

/-- A query: a value query for a bidder and a bundle, or a demand query for a bidder and prices. -/
abbrev Query (k m : ℕ) := (Fin k × Finset (Fin m)) ⊕ (Fin k × (Fin m → ℚ))

/-- An outcome: an allocation and a payment for each bidder. -/
abbrev Outcome (k m : ℕ) := (Fin k → Finset (Fin m)) × (Fin k → ℚ)

/-- The outcome of the mechanism after at most `Q` queries. -/
noncomputable def runM {k m : ℕ} (v : Fin k → Finset (Fin m) → ℚ)
    (M : List Bool → List ℚ → Query k m ⊕ Outcome k m) (w : List Bool) :
    ℕ → List ℚ → Option (Outcome k m)
  | 0, _ => none
  | Q + 1, hs =>
      match M w hs with
      | .inr o => some o
      | .inl (.inl (i, S)) => runM v M w Q (hs ++ [v i S])
      | .inl (.inr (i, p)) => runM v M w Q (hs ++ [(demandMask (v i) p : ℚ)])

/-- The allocation is feasible: the bundles are pairwise disjoint. -/
def Feasible {k m : ℕ} (A : Fin k → Finset (Fin m)) : Prop :=
  ∀ i j : Fin k, i ≠ j → Disjoint (A i) (A j)

/-- A mechanism truthful in expectation with polynomial communication guarantees a constant fraction
of the optimal welfare for subadditive bidders. -/
theorem main :
    ∃ (M : (k m : ℕ) → List Bool → List ℚ → Query k m ⊕ Outcome k m) (alpha : ℝ) (C c : ℕ),
      1 ≤ alpha ∧ 1 ≤ C ∧
      ∀ (k m R : ℕ), 1 ≤ k → 1 ≤ m → R = C * (m + k + 2) ^ c →
        ∀ v : Fin k → Finset (Fin m) → ℚ, (∀ i : Fin k, IsSubaddV (v i)) →
          (∀ w : Fin R → Bool, ∃ o : Outcome k m,
              runM v (M k m) (List.ofFn w) (C * (m + k + 2) ^ c) [] = some o ∧ Feasible o.1) ∧
          (∀ (i : Fin k) (v2 : Finset (Fin m) → ℚ),
              (∑ w : Fin R → Bool,
                ((fun o : Outcome k m => (v i (o.1 i) : ℝ) - (o.2 i : ℝ))
                  ((runM (Function.update v i v2) (M k m) (List.ofFn w)
                    (C * (m + k + 2) ^ c) []).getD (fun _ => ∅, fun _ => 0)))) ≤
                ∑ w : Fin R → Bool,
                  ((fun o : Outcome k m => (v i (o.1 i) : ℝ) - (o.2 i : ℝ))
                    ((runM v (M k m) (List.ofFn w) (C * (m + k + 2) ^ c) []).getD
                      (fun _ => ∅, fun _ => 0)))) ∧
          ∀ B : Fin k → Finset (Fin m), Feasible B →
            (∑ i : Fin k, (v i (B i) : ℝ)) ≤
              alpha * ((∑ w : Fin R → Bool,
                ∑ i : Fin k, (v i (((runM v (M k m) (List.ofFn w) (C * (m + k + 2) ^ c) []).getD
                  (fun _ => ∅, fun _ => 0)).1 i) : ℝ)) / 2 ^ R) := by
  sorry

end OMA.S_g_truthful_auction_subadditive_constant
