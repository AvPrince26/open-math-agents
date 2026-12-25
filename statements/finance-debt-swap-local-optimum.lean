import Mathlib

/-!
# Can Pareto-improving debt swaps be driven to a local optimum in polynomial time?

Source: problem `finance-debt-swap-local-optimum` of Left to Solve (the SemiSwap problem).

Is there a polynomial-time algorithm that, given a financial network, outputs a finite (possibly
empty) sequence of semi-positive swaps, applied one after another, ending in a network that admits
no semi-positive swap?

Encoding. A financial network has `n` banks and `m` debts; debt `e` runs from `src e` to `tgt e`
(no loops), has an integer liability `liab e > 0` and a position `rank e` in the strict ranking of
its debtor's outgoing debts (ranks of debts of the same bank are distinct, smallest paid first).
Bank `v` has external assets `x v`. With total assets `a v`, the payment on `e` out of `v` is the
part of its liability that is left once the debts ranked before it have been paid in full, so `pay
e = min (liab e) (a v - (sum of the liabilities ranked before e))`, with truncated subtraction; all
payments and assets are integers. A clearing state is an assignment of assets satisfying `a v = x v
+ (sum of the payments on the debts into v)` that is coordinatewise largest among such assignments,
which is the clearing state of the problem statement.

A debt swap takes two debts of equal liability whose four banks are pairwise distinct and exchanges
their creditors, each debt keeping its liability, its debtor and its place in that debtor's ranking;
only `tgt` changes. The swap is semi-positive when, comparing the clearing states before and after,
neither creditor's assets decrease and exactly one strictly increases.

Instances and outputs are bit strings: `code j` writes `j` in binary prefixed by its length in
unary, giving a prefix-free code; the instance lists the numbers of banks and debts, for every debt
its debtor, creditor, liability and rank, and then the external assets; the output lists the swaps
as pairs of debt numbers. The algorithm is a deterministic multi-stack Turing machine with a
polynomial bound on its number of steps (`Turing.TM2ComputableInPolyTime`, polynomially equivalent
to multitape Turing machines). `main` asserts the positive answer; a proof of its negation answers
the question negatively (PLS-hardness would give a conditional one). -/

namespace OMA.S_finance_debt_swap_local_optimum

/-- `j` in binary, prefixed by its length in unary; a prefix-free code of length `O(log j)`. -/
def code (j : ℕ) : List Bool := List.replicate (Nat.bits j).length true ++ false :: Nat.bits j

/-- The payment on the debt `e` when the banks hold the assets `a`. -/
def pay {n m : ℕ} (src : Fin m → Fin n) (liab rank : Fin m → ℕ) (a : Fin n → ℕ) (e : Fin m) : ℕ :=
  min (liab e)
    (a (src e) - ∑ f ∈ Finset.univ.filter fun f : Fin m => src f = src e ∧ rank f < rank e, liab f)

/-- The assets `a` satisfy the clearing equations. -/
def IsSolution {n m : ℕ} (src tgt : Fin m → Fin n) (liab rank : Fin m → ℕ) (x : Fin n → ℕ)
    (a : Fin n → ℕ) : Prop :=
  ∀ v, a v = x v + ∑ e ∈ Finset.univ.filter fun e : Fin m => tgt e = v, pay src liab rank a e

/-- `a` is the clearing state: the coordinatewise largest solution of the clearing equations. -/
def IsClearing {n m : ℕ} (src tgt : Fin m → Fin n) (liab rank : Fin m → ℕ) (x : Fin n → ℕ)
    (a : Fin n → ℕ) : Prop :=
  IsSolution src tgt liab rank x a ∧
    ∀ a' : Fin n → ℕ, IsSolution src tgt liab rank x a' → ∀ v, a' v ≤ a v

/-- The network after swapping the creditors of the debts `e₁` and `e₂`. -/
def applySwap {n m : ℕ} (tgt : Fin m → Fin n) (e₁ e₂ : Fin m) : Fin m → Fin n :=
  Function.update (Function.update tgt e₁ (tgt e₂)) e₂ (tgt e₁)

/-- The swap of `e₁` and `e₂` is a legal debt swap: equal liabilities and four distinct banks. -/
def IsSwap {n m : ℕ} (src tgt : Fin m → Fin n) (liab : Fin m → ℕ) (e₁ e₂ : Fin m) : Prop :=
  liab e₁ = liab e₂ ∧ src e₁ ≠ src e₂ ∧ src e₁ ≠ tgt e₁ ∧ src e₁ ≠ tgt e₂ ∧
    src e₂ ≠ tgt e₁ ∧ src e₂ ≠ tgt e₂ ∧ tgt e₁ ≠ tgt e₂

/-- The swap of `e₁` and `e₂` is semi-positive: neither creditor loses and exactly one gains. -/
def IsSemiPositive {n m : ℕ} (src tgt : Fin m → Fin n) (liab rank : Fin m → ℕ) (x : Fin n → ℕ)
    (e₁ e₂ : Fin m) : Prop :=
  IsSwap src tgt liab e₁ e₂ ∧
    ∀ a a' : Fin n → ℕ, IsClearing src tgt liab rank x a →
      IsClearing src (applySwap tgt e₁ e₂) liab rank x a' →
        a (tgt e₁) ≤ a' (tgt e₁) ∧ a (tgt e₂) ≤ a' (tgt e₂) ∧
          ((a (tgt e₁) < a' (tgt e₁) ∧ a' (tgt e₂) = a (tgt e₂)) ∨
            (a (tgt e₂) < a' (tgt e₂) ∧ a' (tgt e₁) = a (tgt e₁)))

/-- The network after applying a sequence of swaps. -/
def applySeq {n m : ℕ} (tgt : Fin m → Fin n) : List (Fin m × Fin m) → Fin m → Fin n
  | [] => tgt
  | q :: l => applySeq (applySwap tgt q.1 q.2) l

/-- Every swap of the sequence is semi-positive in the network it is applied to. -/
def ValidSeq {n m : ℕ} (src tgt : Fin m → Fin n) (liab rank : Fin m → ℕ) (x : Fin n → ℕ) :
    List (Fin m × Fin m) → Prop
  | [] => True
  | q :: l =>
      IsSemiPositive src tgt liab rank x q.1 q.2 ∧
        ValidSeq src (applySwap tgt q.1 q.2) liab rank x l

/-- The instance: the sizes, every debt with its debtor, creditor, liability and rank, then the
external assets. -/
def instCode {n m : ℕ} (src tgt : Fin m → Fin n) (liab rank : Fin m → ℕ) (x : Fin n → ℕ) :
    List Bool :=
  code n ++ code m ++
    (List.ofFn fun e : Fin m =>
      code (src e).val ++ code (tgt e).val ++ code (liab e) ++ code (rank e)).flatten ++
    (List.ofFn fun v : Fin n => code (x v)).flatten

/-- The output: the swaps as pairs of debt numbers. -/
def seqCode {m : ℕ} (l : List (Fin m × Fin m)) : List Bool :=
  code l.length ++ (l.map fun q => code q.1.val ++ code q.2.val).flatten

/-- A polynomial-time algorithm drives every financial network to a network with no semi-positive
swap by semi-positive swaps. -/
theorem main :
    ∃ A : List Bool → List Bool,
      Nonempty (Turing.TM2ComputableInPolyTime id id A) ∧
        ∀ (n m : ℕ) (src tgt : Fin m → Fin n) (liab rank : Fin m → ℕ) (x : Fin n → ℕ),
          (∀ e, 0 < liab e) → (∀ e, src e ≠ tgt e) →
          (∀ e f, e ≠ f → src e = src f → rank e ≠ rank f) →
            ∃ l : List (Fin m × Fin m),
              ValidSeq src tgt liab rank x l ∧
              (∀ e₁ e₂ : Fin m,
                ¬ IsSemiPositive src (applySeq tgt l) liab rank x e₁ e₂) ∧
              A (instCode src tgt liab rank x) = seqCode l := by
  sorry

end OMA.S_finance_debt_swap_local_optimum
