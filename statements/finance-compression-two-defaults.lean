import Mathlib

/-!
# Can portfolio compression leaving at most two defaulting banks be decided in polynomial time?

Source: problem `finance-compression-two-defaults` of Left to Solve.

Is there a polynomial-time algorithm that, given a market, decides whether some compression `C`
makes the market with liabilities `L - C` have a clearing vector with at most two defaulting banks?

Encoding. A market has `n` banks, liabilities `L i j ≥ 0` with `L i i = 0`, endowments `e i ≥ 0`,
default-cost factors `α i`, `β i` in `[0, 1]`, and for every bank an ordered partition of its
creditors into priority groups, written as a group number `grp i j` (the creditors `j` with
`L i j > 0` of a bank `i` are paid group by group, in increasing group number). All data of the
instance are rational.

A matrix `p` with `0 ≤ p i j ≤ L i j` is a clearing vector when every bank is either solvent ---
its endowment plus what it receives covers all its liabilities, and it pays them in full --- or
defaulting: it then distributes `α i * e i + β i * (what it receives)` by priority, paying the
groups it can afford in full, splitting what is left over the next group in proportion to the
liabilities, and paying later groups nothing. The conditions are written exactly that way: for a
defaulting bank and a creditor `j` of group `g`, let `before` be the total liability of the groups
before `g`; the payment is the full liability when `before + (the liability of group g)` is within
the available amount, a share proportional to `L i j` of what is left when only `before` is within
it, and zero otherwise.

A compression is a real matrix `C` with `0 ≤ C i j ≤ L i j` and equal row and column sums at every
bank; it yields the market with liabilities `L - C`, the same endowments and factors, and the same
priority order among the remaining creditors. Since the liabilities after a compression are real,
the clearing vectors are real matrices.

The instance is a bit string: `code j` writes `j` in binary prefixed by its length in unary, an
integer is a sign bit and that code, a rational is its numerator and denominator, and the instance
lists the number of banks, the liability matrix, the group numbers, the endowments and the two
factors. The algorithm is a deterministic multi-stack Turing machine with a polynomial bound on its
number of steps (`Turing.TM2ComputableInPolyTime`, polynomially equivalent to multitape Turing
machines). `main` asserts the positive answer; a proof of its negation answers the question
negatively (NP-hardness would give one under `P ≠ NP`).
-/

namespace OMA.S_finance_compression_two_defaults

/-- `j` in binary, prefixed by its length in unary; a prefix-free code of length `O(log j)`. -/
def code (j : ℕ) : List Bool := List.replicate (Nat.bits j).length true ++ false :: Nat.bits j

/-- An integer: a sign bit and the code of its absolute value. -/
def intCode (z : ℤ) : List Bool := decide (z < 0) :: code z.natAbs

/-- A rational: its numerator and its denominator. -/
def ratCode (q : ℚ) : List Bool := intCode q.num ++ code q.den

/-- The total amount bank `i` owes. -/
def owed {n : ℕ} (L : Fin n → Fin n → ℝ) (i : Fin n) : ℝ := ∑ j, L i j

/-- The total amount bank `i` receives under the payments `p`. -/
def received {n : ℕ} (p : Fin n → Fin n → ℝ) (i : Fin n) : ℝ := ∑ j, p j i

/-- The total liability of bank `i` towards the creditors in the groups before `g`. -/
def beforeSum {n : ℕ} (L : Fin n → Fin n → ℝ) (grp : Fin n → Fin n → ℕ) (i : Fin n) (g : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter fun j : Fin n => grp i j < g, L i j

/-- The total liability of bank `i` towards the creditors in group `g`. -/
def groupSum {n : ℕ} (L : Fin n → Fin n → ℝ) (grp : Fin n → Fin n → ℕ) (i : Fin n) (g : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter fun j : Fin n => grp i j = g, L i j

/-- `p` is a clearing vector of the market with liabilities `L`. -/
def IsClearing {n : ℕ} (L : Fin n → Fin n → ℝ) (grp : Fin n → Fin n → ℕ) (e a b : Fin n → ℝ)
    (p : Fin n → Fin n → ℝ) : Prop :=
  (∀ i j, 0 ≤ p i j ∧ p i j ≤ L i j) ∧
    ∀ i : Fin n,
      (owed L i ≤ e i + received p i ∧ ∀ j, p i j = L i j) ∨
        (e i + received p i < owed L i ∧
          ∀ j : Fin n,
            p i j =
              (if beforeSum L grp i (grp i j) + groupSum L grp i (grp i j)
                    ≤ a i * e i + b i * received p i then L i j
                else if beforeSum L grp i (grp i j) ≤ a i * e i + b i * received p i then
                  L i j / groupSum L grp i (grp i j) *
                    (a i * e i + b i * received p i - beforeSum L grp i (grp i j))
                else 0))

/-- Bank `i` defaults under the payments `p`. -/
def Defaults {n : ℕ} (L : Fin n → Fin n → ℝ) (e : Fin n → ℝ) (p : Fin n → Fin n → ℝ) (i : Fin n) :
    Prop :=
  e i + received p i < owed L i

/-- `C` is a compression of the liabilities `L`. -/
def IsCompression {n : ℕ} (L C : Fin n → Fin n → ℝ) : Prop :=
  (∀ i j, 0 ≤ C i j ∧ C i j ≤ L i j) ∧ ∀ i, (∑ j, C i j) = ∑ j, C j i

/-- Some compression leaves a clearing vector with at most two defaulting banks. -/
def GoodCompression {n : ℕ} (L : Fin n → Fin n → ℝ) (grp : Fin n → Fin n → ℕ)
    (e a b : Fin n → ℝ) : Prop :=
  ∃ C p : Fin n → Fin n → ℝ, IsCompression L C ∧
    IsClearing (fun i j => L i j - C i j) grp e a b p ∧
      {i : Fin n | Defaults (fun i j => L i j - C i j) e p i}.ncard ≤ 2

/-- The instance: the banks, the liabilities, the priority groups, the endowments and the factors.
-/ def instCode {n : ℕ} (L : Fin n → Fin n → ℚ) (grp : Fin n → Fin n → ℕ) (e a b : Fin n → ℚ) :
List Bool := code n ++ (List.ofFn fun i : Fin n => (List.ofFn fun j : Fin n => ratCode (L i
j)).flatten).flatten ++ (List.ofFn fun i : Fin n => (List.ofFn fun j : Fin n => code (grp i
j)).flatten).flatten ++ (List.ofFn fun i : Fin n => ratCode (e i) ++ ratCode (a i) ++ ratCode (b
i)).flatten

/-- A polynomial-time algorithm decides whether some compression leaves at most two defaults. -/
theorem main :
    ∃ A : List Bool → Bool,
      Nonempty (Turing.TM2ComputableInPolyTime id Computability.encodeBool A) ∧
        ∀ (n : ℕ) (L : Fin n → Fin n → ℚ) (grp : Fin n → Fin n → ℕ) (e a b : Fin n → ℚ),
          (∀ i j, 0 ≤ L i j) → (∀ i, L i i = 0) → (∀ i, 0 ≤ e i) →
          (∀ i, 0 ≤ a i ∧ a i ≤ 1) → (∀ i, 0 ≤ b i ∧ b i ≤ 1) →
            (A (instCode L grp e a b) = true ↔
              GoodCompression (fun i j => ((L i j : ℚ) : ℝ)) grp (fun i => ((e i : ℚ) : ℝ))
                (fun i => ((a i : ℚ) : ℝ)) fun i => ((b i : ℚ) : ℝ)) := by
  sorry

end OMA.S_finance_compression_two_defaults
